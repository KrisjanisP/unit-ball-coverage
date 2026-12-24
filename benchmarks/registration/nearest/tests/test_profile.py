#!/usr/bin/env python3
"""Contract-only tests for --profile: --self-test or --binary PATH, optionally --quick/--large."""

import argparse
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import subprocess
import sys
from time import monotonic

from oracle import (
    Candidate, Optimum, Point, compare, hits, meb_count, menu_winners,
    section_nearest, sign_one, union_labels,
)
from test_nearest import (
    OPTIONS, STAT_KEYS, Failure, case, controls as nearest_controls, exhaustive,
    expect, labels_ok, mode_batches, nonnegative_int, parse_centre, random_cases,
    reject_duplicate_keys, run,
)


@dataclass(frozen=True)
class Profile:
    seed_ids: tuple
    frontier: tuple  # Optimum objects, with all ties for each breakpoint.
    quotas: tuple    # One unpruned Candidate per at-least quota, or None.


def section_candidates(c):
    """Score the seed and every unique section minimizer on the entire input."""
    s = tuple(map(F, c.seed))
    r = F(c.radius)
    rows = tuple((label, tuple(map(F, p))) for label, p in c.rows)
    p = Point(s)
    yield Candidate((), p, hits(c, p), p.square_distance(s))
    for size in (1, 2, 3):
        for rows_ in combinations(rows, size):
            labels, sites = zip(*rows_)
            p = section_nearest(s, r, sites)
            if p is not None:
                yield Candidate(labels, p, hits(c, p), p.square_distance(s))


def check_quotas(c, records, quotas):
    """Find the first reported count >= q, including jump interiors and infeasibility."""
    expect(len(quotas) == len(c.rows) + 1, "oracle quota table size")
    i = 0
    for q, best in enumerate(quotas):
        while i < len(records) and records[i][0] < q:
            i += 1
        if best is None:
            expect(i == len(records), f"quota {q}: unexpected feasible breakpoint")
        else:
            expect(i < len(records), f"quota {q}: missing feasible breakpoint")
            count, dist = records[i]
            expect(count == len(best.ids), f"quota {q}: wrong hit count after distance tie")
            expect(compare(dist, best.distance) == 0, f"quota {q}: wrong squared distance")


def profile_oracle(c):
    candidates = section_candidates(c)
    seed = next(candidates)
    exact = {len(seed.ids): [seed]}
    quotas = [seed if q <= len(seed.ids) else None for q in range(len(c.rows) + 1)]
    for item in candidates:
        count = len(item.ids)
        tied = exact.get(count)
        relation = -1 if tied is None else compare(item.distance, tied[0].distance)
        if relation < 0:
            exact[count] = [item]
        elif relation == 0:
            tied.append(item)

        # Independent at-least calculation: optimize each quota over the full
        # candidate menu directly, without consulting the exact counts or skyline.
        for q in range(count + 1):
            previous = quotas[q]
            sign = -1 if previous is None else compare(item.distance, previous.distance)
            if sign < 0 or (sign == 0 and count > len(previous.ids)):
                quotas[q] = item

    # Scan exact-count minima from more to fewer hits. An equally close higher
    # count dominates; support order does not enter until both objectives tie.
    reverse = []
    for count in sorted(exact, reverse=True):
        winners = exact[count]
        dist = winners[0].distance
        if not reverse or compare(dist, reverse[-1].distance) < 0:
            reverse.append(Optimum(seed.ids, dist, tuple(winners)))
    frontier = tuple(reversed(reverse))
    expect(frontier[0].count == len(seed.ids) and
           compare(frontier[0].distance, seed.distance) == 0,
           f"{c.name}: oracle lost the seed")
    check_quotas(c, [(p.count, p.distance) for p in frontier], quotas)
    return Profile(seed.ids, frontier, tuple(quotas))


def axial_quota_check(c, profile):
    """Independent 1D oracle when sites and seed lie on one coordinate line.

    Orthogonal projection to the line can only gain hits and decrease the
    distance. On the line, feasible quota sets are unions of closed intervals;
    their nearest point is either the seed or an interval endpoint.
    """
    axis = next((i for i in range(3) if all(
        p[j] == c.seed[j] for _, p in c.rows for j in range(3) if i != j)), None)
    if axis is None:
        return False
    origin = c.seed[axis]
    intervals = [(p[axis] - c.radius, p[axis] + c.radius) for _, p in c.rows]
    points = {origin} | {x for interval in intervals for x in interval}
    pairs = [((x-origin)**2, -sum(lo <= x <= hi for lo, hi in intervals)) for x in points]
    for q, best in enumerate(profile.quotas):
        target = min((pair for pair in pairs if -pair[1] >= q), default=None)
        if target is None:
            expect(best is None, f"{c.name}: axial quota {q} should be infeasible")
        else:
            expect(best is not None and len(best.ids) == -target[1] and
                   compare(best.distance, (target[0], 0, F(0))) == 0,
                   f"{c.name}: axial quota {q} disagrees with interval endpoints")
    return True


def selected_rows(c, profile, flags):
    if "--union" in flags:
        return union_labels(c, len(profile.seed_ids))
    return tuple(label for label, _ in c.rows)


def verify(c, result, profile, flags=()):
    expect(type(result) is dict and set(result) == {
        "seed_count", "rows", "frontier", "stats", "wall_ns", "cpu_ns"}, "result schema")
    for key in ("seed_count", "rows", "wall_ns", "cpu_ns"):
        expect(nonnegative_int(result[key]), f"{key}: expected a nonnegative integer")
    stats = result["stats"]
    expect(type(stats) is dict and all(key in stats for key in STAT_KEYS) and
           all(nonnegative_int(v) for v in stats.values()), "stats schema")
    if "--no-normal" in flags:
        expect(stats["normal_rejected"] == 0, "normal gate used under --no-normal")

    expect(result["seed_count"] == len(profile.seed_ids), "wrong seed count")
    selected = selected_rows(c, profile, flags)
    expect(result["rows"] == len(selected),
           f"wrong rows: {result['rows']} versus {len(selected)}")
    points = result["frontier"]
    expect(type(points) is list and points, "missing canonical seed breakpoint")
    seed_wire = {"a": list(map(str, c.seed)), "b": ["0", "0", "0"], "d": "1", "q": "0"}
    sites = dict(c.rows)
    selected_set = set(selected)
    records = []
    witnesses = []
    for i, point in enumerate(points):
        expect(type(point) is dict and set(point) == {"count", "support", "centre"},
               f"breakpoint {i}: schema")
        count = point["count"]
        expect(nonnegative_int(count), f"breakpoint {i}: expected a nonnegative count")
        expect(labels_ok(point["support"]), f"breakpoint {i}: expected signed-int64 support")
        support = tuple(point["support"])
        if i == 0:
            expect(count == len(profile.seed_ids) and not support and point["centre"] == seed_wire,
                   "wrong canonical seed breakpoint")
        else:
            expect(support, f"breakpoint {i}: empty non-seed support")
        centre = parse_centre(point["centre"])
        actual = hits(c, centre)
        expect(count == len(actual),
               f"breakpoint {i}: wrong primary count {count}; witness hits {len(actual)}")
        dist = centre.square_distance(c.seed)
        if records:
            previous_count, previous_dist = records[-1]
            expect(previous_count < count and compare(previous_dist, dist) < 0,
                   f"breakpoint {i}: dominated or out of order (count and distance must increase)")
        records.append((count, dist))
        expect(len(support) <= 3 and len(set(support)) == len(support)
               and all(label in selected_set for label in support), "invalid support labels")
        expect(len({sites[label] for label in support}) == len(support), "coincident support sites")
        for label in support:
            a, b, q = centre.square_distance(sites[label])
            expect(sign_one(a - c.radius**2, b, q) == 0,
                   f"support label {label} is not exactly tight")
        witnesses.append((support, centre))

    expect(len(points) == len(profile.frontier),
           f"missing or extra breakpoint: got {len(points)}, expected {len(profile.frontier)}")
    for i, ((count, dist), (support, centre), level) in enumerate(
            zip(records, witnesses, profile.frontier, strict=True)):
        expect(count == level.count,
               f"breakpoint {i}: wrong primary count {count}; expected {level.count}")
        expect(compare(dist, level.distance) == 0, f"breakpoint {i}: wrong secondary squared distance")
        # Gate status is fixed by the CLI option, never inferred from counters.
        # Under --no-normal menu_winners returns the ungated winner in both slots.
        _, winner = menu_winners(c, level, flags, selected)
        expect(support == winner.support,
               f"breakpoint {i}: wrong support/tie order: {support} versus {winner.support}")
        expect(centre.same_as(winner.centre), f"breakpoint {i}: wrong centre for the reported support")
    check_quotas(c, records, profile.quotas)


def profile_controls():
    return [
        case("profile-staircase-with-losing-farthest", 1, (0, 0, 0),
             ((-40, 0, 0),)*5 + ((30, 0, 0),)*4 + ((0, 0, 0),) +
             ((-8, 0, 0),)*3 + ((4, 0, 0),)*2 + ((12, 0, 0),)*5 + ((80, 0, 0),)),
        case("profile-lower-count-at-exact-distance-tie", 1, (0, 0, 0),
             ((4, 0, 0),) + ((-4, 0, 0),)*3),
        case("profile-missed-before-covered-at-middle-level", 5, (1, 4, 0),
             ((4, 0, 0), (-4, 0, 0)) + ((0, 20, 0),)*3),
        case("profile-normal-gate-at-middle-level", 5, (0, 2, -12),
             ((-3, 0, 4), (3, 0, 4), (0, 3, 4), (0, -3, -4)) + ((100, 0, 0),)*5),
    ]


def expected_self_control(data):
    def level(name, expected_counts, distances=None):
        c, p = data[name]
        expect([opt.count for opt in p.frontier] == expected_counts, f"{name}: control counts")
        if distances is not None:
            expect(all(compare(opt.distance, (d, 0, F(0))) == 0
                       for d, opt in zip(distances, p.frontier, strict=True)),
                   f"{name}: control distances")
        return c, p

    level("empty", [0], [0])
    level("complete-seed-exact-boundary", [3], [0])
    level("optimal-seed-not-complete", [2], [0])
    level("pair-axis-tangent", [0, 1, 2], [0, 36, 144])
    c, p = level("profile-staircase-with-losing-farthest", [1, 2, 3, 5], [0, 9, 49, 121])
    selected = selected_rows(c, p, ("--union",))
    expect(selected == tuple(label for label, _ in c.rows[:-1]), "union control did not drop just outlier")
    expect([None if best is None else len(best.ids) for best in p.quotas[:7]] ==
           [1, 1, 2, 3, 5, 5, None], "staircase jump or infeasible quota not discriminating")
    far, farther = (Point((29, 0, 0)), Point((-39, 0, 0)))
    expect(len(hits(c, far)) == 4 and len(hits(c, farther)) == 5 and
           0 < compare(far.square_distance(c.seed), p.frontier[-1].distance) and
           0 < compare(farther.square_distance(c.seed), p.frontier[-1].distance),
           "losing farthest controls not discriminating")

    c, p = level("profile-lower-count-at-exact-distance-tie", [0, 3], [0, 9])
    low, high = (Point((3, 0, 0)), Point((-3, 0, 0)))
    expect(len(hits(c, low)) == 1 and len(hits(c, high)) == 3 and
           compare(low.square_distance(c.seed), high.square_distance(c.seed)) == 0,
           "count-at-distance-tie control not discriminating")
    expect(all(len(best.ids) == 3 for best in p.quotas[1:4]),
           "jump interiors did not prefer more hits at tied distance")
    c, p = level("profile-missed-before-covered-at-middle-level", [1, 2, 3])
    selected = selected_rows(c, p, ())
    _, pair = menu_winners(c, p.frontier[1], (), selected)
    expect(pair.support == (selected[1], selected[0]) and pair.centre.same_as(Point((0, 3, 0))),
           "missed-before-covered control not discriminating")

    for name in ("pair-axis-nontangent", "triple-equidistant-roots", "collinear-supports"):
        c, _ = data[name]
        subset = tuple(tuple(map(F, x)) for _, x in c.rows[:3])
        expect(section_nearest(tuple(map(F, c.seed)), F(c.radius), subset) is None,
               f"{name}: singular/ambiguous section control not discriminating")
    c, _ = data["coincident-sites-not-coincident-labels"]
    expect(c.rows[0][1] == c.rows[1][1] and
           section_nearest(tuple(map(F, c.seed)), F(c.radius),
                           [tuple(map(F, x)) for _, x in c.rows[:2]]) is None,
           "repeated support control not discriminating")
    c, p = data["exact-tie-first-not-smallest-label"]
    labels = selected_rows(c, p, ())
    _, winner = menu_winners(c, p.frontier[-1], (), labels)
    expect(len(p.frontier[-1].winners) >= 2 and winner.support == (labels[0],)
           and labels[0] > labels[1], "exact-distance tie-first control not discriminating")


def wire_centre(p):
    # sqrt(qn/qd) = sqrt(qn*qd)/qd; choose a common denominator for all coordinates.
    qn, qd = p.radicand.as_integer_ratio()
    b = tuple(F(x) / qd for x in p.direction)
    d = lcm(*(F(x).denominator for x in (*p.base, *b)))
    return dict(d=str(d), a=[str(int(x*d)) for x in p.base],
                b=[str(int(x*d)) for x in b], q=str(qn*qd))


def wire_point(count, support, centre):
    return dict(count=count, support=list(support), centre=wire_centre(centre))


def fixture_wire(c, profile, flags=()):
    """Produce positive JSON fixtures for harness self-tests, not expected CLI strings."""
    selected = selected_rows(c, profile, flags)
    frontier = []
    for level in profile.frontier:
        _, winner = menu_winners(c, level, flags, selected)
        frontier.append(wire_point(level.count, winner.support, winner.centre))
    # Intentionally always zero, even when the gate changes the expected tie.
    return dict(seed_count=len(profile.seed_ids), rows=len(selected), frontier=frontier,
                stats=dict.fromkeys(STAT_KEYS, 0), wall_ns=0, cpu_ns=0)


def decode(line):
    return json.loads(line, object_pairs_hook=reject_duplicate_keys)


def validator_negative_controls(data):
    checked = 0

    def reject(name, mutate, text, flags=()):
        nonlocal checked
        c, profile = data[name]
        good = fixture_wire(c, profile, flags)
        verify(c, good, profile, flags)
        invalid = deepcopy(good)
        mutate(invalid, c)
        try:
            verify(c, invalid, profile, flags)
        except Failure as e:
            expect(text in str(e), f"{name}: rejected via wrong check: {e}; wanted {text}")
            checked += 1
            return
        raise Failure(f"{name}: validator accepted invalid witness ({text})")

    staircase = "profile-staircase-with-losing-farthest"
    jump = "profile-lower-count-at-exact-distance-tie"
    reject("empty", lambda w, _: w.update(frontier=[]), "missing canonical seed")
    reject(staircase, lambda w, _: w["frontier"].pop(0), "wrong canonical seed")
    reject(staircase, lambda w, _: w["frontier"].pop(1), "missing or extra breakpoint")
    reject(staircase, lambda w, _: w["frontier"].pop(), "missing or extra breakpoint")
    reject("empty", lambda w, _: w.update(ids=[]), "result schema")
    reject("empty", lambda w, _: w["frontier"][0].update(ids=[]), "schema")
    reject("empty", lambda w, _: w["frontier"][0].update(count=False), "nonnegative count")
    reject("empty", lambda w, _: w.update(wall_ns=True), "nonnegative integer")
    reject("empty", lambda w, _: w["frontier"][0]["centre"].update(q="1"), "canonical seed")
    reject(staircase, lambda w, _: w.update(seed_count=0), "wrong seed count")
    reject(staircase, lambda w, c: w.update(rows=len(c.rows)), "wrong rows", ("--union",))
    reject(jump, lambda w, _: w["frontier"][1]["centre"].update(d="0"), "denominator")
    reject(jump, lambda w, _: w["frontier"][1]["centre"].update(q="-1"), "radicand")
    reject(jump, lambda w, _: w["frontier"][1].update(count=2), "wrong primary count")
    reject(jump, lambda w, c: w["frontier"].__setitem__(
        1, wire_point(1, (c.rows[0][0],), Point((3, 0, 0)))), "wrong primary count")
    reject(jump, lambda w, c: w["frontier"].__setitem__(
        1, wire_point(3, (c.rows[1][0],), Point((-5, 0, 0)))), "wrong secondary")
    reject(jump, lambda w, c: w["frontier"][1].update(support=[c.rows[2][0]]), "tie order")
    reject(jump, lambda w, _: w["frontier"][1].update(support=[]), "empty non-seed support")
    reject(jump, lambda w, _: w["frontier"][1].update(support=[True]), "signed-int64 support")
    reject(jump, lambda w, _: w["frontier"][1].update(support=[-1]), "invalid support labels")
    reject(jump, lambda w, c: w["frontier"][1].update(support=[c.rows[0][0]]), "not exactly tight")
    reject(jump, lambda w, c: w["frontier"][1].update(support=[c.rows[1][0], c.rows[2][0]]),
           "coincident support sites")

    def insert_lower_count(w, c):
        w["frontier"].insert(1, wire_point(1, (c.rows[0][0],), Point((3, 0, 0))))

    def extra_in_monotone_list(w, c):
        insert_lower_count(w, c)
        w["frontier"][2] = wire_point(3, (c.rows[1][0],), Point((-5, 0, 0)))

    reject(jump, insert_lower_count, "dominated or out of order")
    reject(jump, extra_in_monotone_list, "missing or extra breakpoint")
    reject(jump, lambda w, _: w["stats"].update(normal_rejected=1),
           "normal gate used", ("--no-normal",))
    reject("profile-missed-before-covered-at-middle-level",
           lambda w, _: w["frontier"][1]["support"].reverse(), "tie order")

    for name, position in (("incidental-triple-normal-gate", -1),
                           ("profile-normal-gate-at-middle-level", -2)):
        c, p = data[name]
        gates_on = fixture_wire(c, p)
        gates_off = fixture_wire(c, p, ("--no-normal",))
        differing = [i for i, (a, b) in enumerate(
            zip(gates_on["frontier"], gates_off["frontier"], strict=True))
            if a["support"] != b["support"]]
        expect(differing == [len(p.frontier) + position],
               f"{name}: normal gate control did not change the intended tie")
        reject(name, lambda w, _: w.update(frontier=gates_off["frontier"]), "tie order")
        reject(name, lambda w, _: w.update(frontier=gates_on["frontier"]),
               "tie order", ("--no-normal",))
        gates_on["stats"]["normal_rejected"] = 1
        verify(c, gates_on, p)

    try:
        decode('{"frontier":[{"count":0,"count":1}]}')
    except Failure as e:
        expect("duplicate JSON key" in str(e), "unexpected JSON parser failure")
        checked += 1
    else:
        raise Failure("accepted duplicate JSON key in breakpoint")
    return checked


def verify_batch(binary, flags, cases, profiles, indices):
    proc = run(binary, ("--profile", *flags), "".join(cases[i].wire() for i in indices))
    expect(proc.returncode == 0,
           f"{flags}: process exited {proc.returncode}, stderr={proc.stderr[-1500:]!r}")
    lines = proc.stdout.splitlines()
    expect(len(lines) == len(indices),
           f"{flags}: output has {len(lines)} lines, expected {len(indices)}")
    for i, line in zip(indices, lines, strict=True):
        try:
            verify(cases[i], decode(line), profiles[i], flags)
        except (Failure, ArithmeticError, ValueError) as e:
            raise Failure(f"{cases[i].name} {flags}:\n{cases[i].wire()}"
                          f"{line[:2400]}\n{e}") from e


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--self-test", action="store_true")
    action.add_argument("--binary", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick", action="store_const", const="quick", dest="mode")
    mode.add_argument("--large", action="store_const", const="large", dest="mode")
    parser.set_defaults(mode="default")
    args = parser.parse_args()
    start = monotonic()
    fixed = profile_controls() + nearest_controls()
    cases = fixed + list(exhaustive(args.mode)) + list(random_cases(args.mode))
    profiles = []
    axial, meb = 0, 0
    for c in cases:
        profile = profile_oracle(c)
        profiles.append(profile)
        axial += axial_quota_check(c, profile)
        if len(c.rows) <= 10:
            critical_count = meb_count(c)
            expect(profile.frontier[-1].count == critical_count,
                   f"{c.name}: profile count disagrees with MEB count")
            meb += 1
    data = {c.name: (c, p) for c, p in zip(cases, profiles, strict=True)}
    expect(len(data) == len(cases), "duplicate test case names")
    expected_self_control(data)
    rejected = validator_negative_controls(data)

    total = 0
    for flags, indices in mode_batches(len(cases), len(fixed), args.mode):
        for i in indices:
            c, p = cases[i], profiles[i]
            try:
                w = fixture_wire(c, p, flags)
                verify(c, decode(json.dumps(w, separators=(",", ":"))), p, flags)
            except (Failure, ArithmeticError, ValueError) as e:
                raise Failure(f"{c.name} {flags} self-test:\n{c.wire()}{e}") from e
        total += len(indices)
    print(f"{len(cases)} oracle cases; {sum(len(p.frontier) for p in profiles)} breakpoints; "
          f"{sum(len(p.quotas) for p in profiles)} quotas; {axial} axial and {meb} MEB cross-checks; "
          f"{total} fixture profiles across 16 switch modes; {rejected} malformed witnesses rejected "
          f"({monotonic()-start:.2f}s)", flush=True)

    if args.binary is not None:
        binary = str(args.binary.resolve())
        for flags, indices in mode_batches(len(cases), len(fixed), args.mode):
            verify_batch(binary, flags, cases, profiles, indices)
        for flags in ((), OPTIONS):
            proc = run(binary, ("--profile", *flags), "")
            expect(proc.returncode == 0 and proc.stdout == "",
                   f"{flags}: expected no output from an empty input stream")
        print(f"{total} external profiles across 16 switch modes; empty streams accepted "
              f"({monotonic()-start:.2f}s total)")


if __name__ == "__main__":
    try:
        main()
    except (Failure, ArithmeticError, ValueError, OSError, subprocess.SubprocessError) as e:
        print(f"FAIL: {e}", file=sys.stderr)
        sys.exit(1)
