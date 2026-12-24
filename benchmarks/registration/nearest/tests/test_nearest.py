#!/usr/bin/env python3
"""Contract-only tests: python3 -B test_nearest.py --self-test | --binary PATH."""

import argparse
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import lcm
import os
from pathlib import Path
import random
import re
import subprocess
import sys
from time import monotonic

from oracle import (
    Case, Point, compare, hits, meb_count, menu_winners, nearest_oracle,
    section_nearest, sign_one, union_labels,
)


OPTIONS = ("--no-normal", "--no-filter", "--no-miss", "--union")
STAT_KEYS = ("anchors", "pairs", "triples", "normal_rejected", "scored", "updates")
I64_MIN, I64_MAX = -2**63, 2**63 - 1
DECIMAL = re.compile(r"-?[0-9]+\Z")


class Failure(Exception):
    pass


def expect(condition, message):
    # Do not use assert: the same validations must execute with python -O.
    if not condition:
        raise Failure(message)


def labels_ok(value):
    return type(value) is list and all(
        type(i) is int and I64_MIN <= i <= I64_MAX for i in value)


def nonnegative_int(value):
    return type(value) is int and value >= 0


def parse_int(value, name):
    expect(type(value) is str and DECIMAL.fullmatch(value),
           f"{name}: expected a decimal integer string")
    return int(value)


def parse_centre(value):
    expect(type(value) is dict and set(value) == {"a", "b", "q", "d"},
           "centre schema")
    d, q = parse_int(value["d"], "d"), parse_int(value["q"], "q")
    expect(d > 0 and q >= 0, "centre denominator or radicand sign")

    def vector(key):
        x = value[key]
        expect(type(x) is list and len(x) == 3, f"centre {key} shape")
        return tuple(F(parse_int(n, key), d) for n in x)

    return Point(vector("a"), vector("b"), F(q))


def verify(case, result, optimum, flags=()):
    expect(type(result) is dict and set(result) == {
        "count", "ids", "seed_count", "rows", "support", "centre", "stats",
        "wall_ns", "cpu_ns"}, "result schema")
    for key in ("count", "seed_count", "rows", "wall_ns", "cpu_ns"):
        expect(nonnegative_int(result[key]), f"{key}: expected a nonnegative integer")
    for key in ("ids", "support"):
        expect(labels_ok(result[key]), f"{key}: expected signed-int64 labels")
    stats = result["stats"]
    expect(type(stats) is dict and all(key in stats for key in STAT_KEYS) and
           all(nonnegative_int(v) for v in stats.values()), "stats schema")
    if "--no-normal" in flags:
        expect(stats["normal_rejected"] == 0, "normal gate used under --no-normal")

    expect(result["seed_count"] == len(optimum.seed_ids), "wrong seed count")
    selected = (union_labels(case, len(optimum.seed_ids)) if "--union" in flags
                else tuple(label for label, _ in case.rows))
    expect(result["rows"] == len(selected),
           f"wrong rows: {result['rows']} versus {len(selected)}")
    if len(optimum.seed_ids) == len(case.rows):
        # A complete seed permits row selection/reporting, but not a search walk.
        expect(not any(stats[key] for key in ("anchors", "pairs", "triples")),
               "searched after seed already covered all labels")
    centre = parse_centre(result["centre"])
    actual_ids = hits(case, centre)
    expect(actual_ids == tuple(result["ids"]),
           f"wrong hit list (closed membership/input order): {result['ids']} "
           f"versus {actual_ids}")
    expect(result["count"] == len(actual_ids) == optimum.count,
           f"wrong primary count: {result['count']}; witness hits {len(actual_ids)}; "
           f"expected {optimum.count}")
    expect(compare(centre.square_distance(case.seed), optimum.distance) == 0,
           "wrong secondary squared distance")

    support = tuple(result["support"])
    site_for = dict(case.rows)
    expect(0 <= len(support) <= 3 and len(set(support)) == len(support)
           and all(label in selected for label in support), "invalid support labels")
    if support:
        expect(len({site_for[label] for label in support}) == len(support),
               "coincident support sites")
        for label in support:
            a, b, q = centre.square_distance(site_for[label])
            expect(sign_one(a - case.radius**2, b, q) == 0,
                   f"support label {label} is not exactly tight")
    else:
        seed_repr = {"a": list(map(str, case.seed)), "b": ["0", "0", "0"],
                     "d": "1", "q": "0"}
        expect(result["centre"] == seed_repr, "noncanonical empty-support seed")

    first, normal_first = menu_winners(case, optimum, flags, selected)
    # The normal gate is optional in the contract. A rejection counter tells
    # us if it was active; all other listed prunes must preserve the first tie.
    winner = normal_first if stats["normal_rejected"] else first
    expect(support == winner.support,
           f"wrong support/tie order: {support} versus {winner.support}")
    expect(centre.same_as(winner.centre), "wrong centre for the reported support")


def case(name, r, seed, points, labels=None):
    if labels is None:
        labels = tuple(1003 - 71*i if i % 2 == 0 else -1001 + 43*i
                       for i in range(len(points)))
    return Case(name, r, seed, tuple(zip(labels, points, strict=True)))


def translated(c, name, scale, shift):
    def move(p):
        return tuple(scale*x + a for x, a in zip(p, shift))
    return Case(name, c.radius*scale, move(c.seed),
                tuple((label, move(p)) for label, p in c.rows))


def on_axis(c, axis):
    def change(p):
        return tuple(p[(i-axis) % 3] for i in range(3))
    return Case(f"{c.name}-axis{axis}", c.radius, change(c.seed),
                tuple((label, change(p)) for label, p in c.rows))


def permute(c, name, positions):
    return Case(name, c.radius, c.seed, tuple(c.rows[i] for i in positions))


def controls():
    empty = case("empty", 1, (4, -7, 9), ())
    seed = case("complete-seed-exact-boundary", 5, (-1, 0, 0),
                ((2, 4, 0), (2, 4, 0), (-6, 0, 0)), (I64_MIN, 0, I64_MAX))
    seed_partial = case("optimal-seed-not-complete", 1, (0, 0, 0),
                        ((0, 0, 0), (1, 0, 0), (10, 0, 0), (10, 0, 0)))
    # Score-equal neighborhoods with strictly improving distance.
    ties = case("count-equal-closer-later", 1, (0, 0, 0),
                ((9, 0, 0), (9, 0, 0), (-4, 0, 0), (-4, 0, 0)))
    same = case("exact-tie-first-not-smallest-label", 2, (0, 0, 0),
                ((5, -2, 3), (-5, 2, -3)), (99, -99))
    duplicate = case("coincident-sites-not-coincident-labels", 2, (0, 0, 0),
                     ((-6, -2, 1),)*4 + ((3, 0, 0),)*3 + ((2, 7, 0),))
    pair = case("pair-irrational", 3, (0, 5, 1), ((-2, 0, 0), (2, 0, 0)))
    pair_axis = case("pair-axis-nontangent", 3, (10, 0, 0),
                     ((-2, 0, 0), (2, 0, 0)))
    pair_tangent = case("pair-axis-tangent", 3, (12, 0, 0),
                        ((-3, 0, 0), (3, 0, 0)))
    pair_tangent_off = case("pair-off-axis-tangent", 3, (0, 12, 0),
                            ((-3, 0, 0), (3, 0, 0)))
    tri_sites = ((-2, 0, 0), (2, 0, 0), (0, 3, 0))
    tri_up = case("triple-positive-root", 3, (0, 1, 10), tri_sites)
    tri_down = case("triple-negative-root", 3, (0, 1, -10), tri_sites)
    tri_tie = case("triple-equidistant-roots", 3, (5, 5, 0), tri_sites)
    # The third site always hits the first pair section but is tight at x=0.
    # The fourth label forces x=0 via tangency. At x=0 the earlier, incidental
    # triple (indices 0,1,2) must win, including when its pair mark is absent.
    tight_sites = ((-3, 4, 0), (3, 4, 0), (0, 5, 0), (0, -5, 0))
    always = case("always-hit-but-tight-generator", 5, (0, 4, 6), tight_sites)
    always_axis = case("axis-tied-pair-keep-triples", 5, (12, 4, 0), tight_sites)
    # This first triple reaches the optimum but cannot project onto its lens;
    # the p3/p4 tangent pair forces x=0. The optional gate changes first support.
    normal = case("incidental-triple-normal-gate", 5, (0, 2, -12),
                  ((-3, 0, 4), (3, 0, 4), (0, 3, 4), (0, -3, -4)))
    collinear = case("collinear-supports", 5, (-15, 8, 0),
                     ((-6, 0, 0), (-4, 0, 0), (0, 0, 0), (4, 0, 0), (6, 0, 0)))
    tetra = case("four-site-meb-support", 2, (4, 5, 6),
                 ((1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1)))
    union_edge = case("union-inclusive-4r", 1, (0, 0, 0),
                      ((0, 0, 0), (9, 0, 0), (4, 0, 0)))
    union_resume = case("union-resume-strictly-after-2r", 1, (0, 0, 0),
                        ((6, 0, 0), (0, 0, 0), (2, 0, 0)))
    union_overlap = case("union-overlap-deduplicated", 2, (-4, 0, 0),
                         ((9, 0, 0), (0, 0, 0), (4, 0, 0), (5, 0, 0),
                          (12, 0, 0), (14, 0, 0), (30, 0, 0)))
    giant = 10**180 + 37
    # Both singletons have positive distance to s, but the improvement from
    # the first to the second is only O(1/giant^2) and the two radicals differ.
    near = case("cross-radical-tiny-distance-advantage", giant, (0, 0, 0),
                ((giant, 2, 0), (-giant, 1, 0)))
    boundary = case("extreme-closed-in-out", giant, (0, -1, -2),
                    ((-giant, 0, 0), (giant, 0, 0), (-giant, 0, 0),
                     (0, giant, 0), (1, giant, 0), (giant, 0, 0),
                     (0, giant-1, 1), (0, -giant, 0)))
    almost_pair = case("pair-just-over-2r", giant, (0, 0, 0),
                       ((0, 0, 0), (2*giant, 1, 0)))
    almost_pair_in = case("pair-just-under-2r", giant, (0, -3*giant, 1),
                          ((0, 0, 0), (2*giant-1, 1, 0)))
    close_crossing = case("irrational-centre-near-coverage-threshold", giant, (0, giant, 1),
                          ((-giant+1, 0, 0), (giant-1, 0, 0), (-giant+1, 0, 0),
                           (giant-1, 0, 0), (0, -giant+1, 0), (0, -giant-1, 0)))
    close_radical = case("irrational-boundary-tiny-in-and-out", giant, (0, 3*giant, 0),
                         ((-1, 0, 0), (1, 0, 0), (0, 0, 1), (0, 2*giant, 0), (0, 0, 0)))
    cases = [empty, seed, seed_partial, ties, same, duplicate, pair, pair_axis,
             pair_tangent, pair_tangent_off, tri_up, tri_down, tri_tie, always,
             always_axis, normal, collinear, tetra, union_overlap, near, boundary,
             almost_pair, almost_pair_in, close_crossing, close_radical]
    for c in (union_edge, union_resume):
        cases.extend(on_axis(c, axis) for axis in range(3))
    cases.extend([
        permute(same, "exact-tie-reverse-order", (1, 0)),
        translated(tri_down, "extreme-translation-small-radius", 1,
                   (-(10**220), 10**210, -(2**75))),
        translated(tri_up, "extreme-translation-and-scale", 10**200 + 1,
                   (-(10**215), 2**81, 10**220)),
        translated(always, "scaled-always-tight", 2**80 + 17,
                   (-(2**130), 2**90, 10**100)),
        translated(near, "translated-tiny-distance-advantage", 1,
                   (10**250, -(10**260), 2**150)),
    ])
    cases.extend(permute(always_axis, f"always-tight-permute-{i}", order)
                 for i, order in enumerate(((3, 2, 1, 0), (1, 0, 3, 2), (2, 0, 1, 3))))
    return cases


def exhaustive(mode):
    sites = ((-2, 0, 0), (0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 0, -2), (1, -1, 1))
    seeds = ((0, 0, 0), (3, -1, 2), (-2, 1, -1))
    if mode == "quick":
        sites, seeds = sites[:4], seeds[:2]
    for i, mask in enumerate(product((0, 1), repeat=len(sites))):
        points = tuple(p for p, use in zip(sites, mask) if use)
        for j, s in enumerate(seeds):
            for r in (1, 2):
                yield case(f"subsets-{i}-{j}-{r}", r, s, points)
    multiplicities = (0, 1) if mode == "quick" else (0, 1, 2)
    for i, copies in enumerate(product(multiplicities, repeat=4)):
        points = tuple(p for p, count in zip(sites, copies) for _ in range(count))
        yield case(f"multisets-{i}", 2, (2, -1, 0), points)


def random_cases(mode):
    rng = random.Random(0x5EEDCAFE)
    repeats = {"quick": 25, "default": 140, "large": 330}[mode]
    sphere5 = ((0, 0, 5), (0, 0, -5), (3, 4, 0), (-3, 4, 0),
               (-3, -4, 0), (3, -4, 0), (0, 3, 4), (0, -3, 4),
               (0, -3, -4), (0, 3, -4), (4, 0, 3), (-4, 0, 3))
    for i in range(repeats):
        style = i % 6
        n = rng.randrange(1, 10 if mode == "quick" else 13)
        r = 5 if style == 4 else rng.randrange(1, 8)
        width = (2*r + 1) if style == 0 else (r + 1)
        s = tuple(rng.randint(-2*r-1, 2*r+1) for _ in range(3))
        pts = []
        for _ in range(n):
            if pts and rng.randrange(6) == 0:
                pt = rng.choice(pts)
            elif style == 4:
                pt = rng.choice(sphere5)
            else:
                x, y, z = (rng.randint(-width, width) for _ in range(3))
                if style == 1:  # multi-cluster, higher incidence of union pruning
                    x += rng.choice((-4*r, 0, 4*r))
                if style == 2:
                    z = 0
                if style == 3:
                    y = z = x // 2
                if style == 5:
                    x, y, z = -abs(x), -abs(y), -abs(z)
                pt = x, y, z
            pts.append(pt)
        labels = rng.sample(range(-1000, 1000), n)
        c = case(f"random-{i}-{style}", r, s, pts, labels)
        yield c
        if i % 9 == 0:
            order = list(range(n))
            rng.shuffle(order)
            yield permute(c, f"{c.name}-permuted", order)
        if i % 19 == 0:
            yield translated(c, f"{c.name}-scaled", 2**90 + 123,
                             (-2**160, -10**40, 10**35))
    if mode == "large":
        for i in range(4):
            r = 12 + i
            n = 18 + 3*i
            points = [tuple(rng.randint(-r, r) for _ in range(3)) for _ in range(n)]
            yield case(f"larger-random-{i}", r, (r+2, -r, 1), points)


def expected_self_control(cases, results):
    by_name = {c.name: (c, best) for c, best in zip(cases, results)}

    def ordering(name, flags=()):
        c, best = by_name[name]
        return menu_winners(c, best, flags, tuple(label for label, _ in c.rows))

    def first(name, indices):
        c, _ = by_name[name]
        win, _ = ordering(name)
        expect(win.support == tuple(c.rows[i][0] for i in indices),
               f"control {name} has unexpected first witness: {win.support}")
        return win

    first("empty", ())
    first("complete-seed-exact-boundary", ())
    first("optimal-seed-not-complete", ())
    first("count-equal-closer-later", (2,))
    first("cross-radical-tiny-distance-advantage", (1,))
    first("translated-tiny-distance-advantage", (1,))
    first("exact-tie-first-not-smallest-label", (0,))
    first("exact-tie-reverse-order", (0,))
    first("pair-irrational", (0, 1))
    first("pair-axis-tangent", (0,))
    first("pair-off-axis-tangent", (0, 1))
    first("always-hit-but-tight-generator", (0, 1, 2))
    first("axis-tied-pair-keep-triples", (0, 1, 2))
    for name, sign in (("triple-positive-root", 1), ("triple-negative-root", -1)):
        win = first(name, (0, 1, 2))
        expect(sign_one(win.centre.base[2], win.centre.direction[2], win.centre.radicand)
               == sign, f"{name}: control has wrong root side")
    first_normal = first("incidental-triple-normal-gate", (0, 1, 2))
    _, gate_winner = ordering("incidental-triple-normal-gate")
    expect(first_normal.support != gate_winner.support, "normal control not discriminating")

    c, _ = by_name["axis-tied-pair-keep-triples"]
    pts = [tuple(map(F, p)) for _, p in c.rows]
    expect(section_nearest(tuple(map(F, c.seed)), F(c.radius), pts[:2]) is None,
           "axis-tie control not discriminating")
    c, _ = by_name["triple-equidistant-roots"]
    pts = [tuple(map(F, p)) for _, p in c.rows]
    expect(section_nearest(tuple(map(F, c.seed)), F(c.radius), pts) is None,
           "equidistant-root control not discriminating")

    for name in ("union-inclusive-4r", "union-resume-strictly-after-2r"):
        for axis in range(3):
            c, best = by_name[f"{name}-axis{axis}"]
            expect(len(union_labels(c, len(best.seed_ids))) == 2,
                   f"union control {c.name} not discriminating")
    c, best = by_name["extreme-closed-in-out"]
    wins = best.winners[0]
    expect(wins.centre.same_as(Point((0, 0, 0))) and
           wins.ids == tuple(label for i, (label, _) in enumerate(c.rows) if i != 4),
           "extreme closed boundary control not discriminating")
    name = "irrational-boundary-tiny-in-and-out"
    win = first(name, (0, 1))
    c, _ = by_name[name]
    r2 = c.radius**2
    expected = Point((0, 0, 0), (0, 1, 0), F(r2 - 1))
    expect(win.centre.same_as(expected), "irrational threshold control picked wrong centre")
    for i, sign in ((2, 0), (3, 1), (4, -1)):
        a, b, q = win.centre.square_distance(c.rows[i][1])
        expect(sign_one(a - r2, b, q) == sign,
               "irrational threshold control not discriminating")
    for name, count in (("pair-just-over-2r", 1), ("pair-just-under-2r", 2),
                        ("four-site-meb-support", 4), ("pair-axis-tangent", 2)):
        expect(by_name[name][1].count == count, f"wrong control count for {name}")


def fixture_wire(case_, optimum, flags=(), normal=False):
    """Make a witness only for negative controls of the test harness itself."""
    selected = (union_labels(case_, len(optimum.seed_ids)) if "--union" in flags
                else tuple(label for label, _ in case_.rows))
    first = menu_winners(case_, optimum, flags, selected)[int(normal)]
    p = first.centre
    qn, qd = p.radicand.as_integer_ratio()
    b = tuple(v / qd for v in p.direction)
    d = lcm(*(F(v).denominator for v in (*p.base, *b)))
    stats = {key: 0 for key in STAT_KEYS}
    stats["normal_rejected"] = int(normal)
    return dict(count=optimum.count, ids=list(first.ids), seed_count=len(optimum.seed_ids),
                rows=len(selected), support=list(first.support), stats=stats,
                wall_ns=0, cpu_ns=0,
                centre=dict(a=[str(int(v*d)) for v in p.base],
                            b=[str(int(v*d)) for v in b], d=str(d), q=str(qn*qd)))


def validator_negative_controls(cases, results):
    by_name = {c.name: (c, best) for c, best in zip(cases, results)}

    def reject(name, mutate, text, flags=()):
        c, best = by_name[name]
        good = fixture_wire(c, best, flags)
        verify(c, good, best, flags)
        invalid = deepcopy(good)
        mutate(invalid, c)
        try:
            verify(c, invalid, best, flags)
        except Failure as e:
            expect(text in str(e), f"validator rejected via wrong check: {e}; wanted {text}")
            return
        raise Failure(f"validator accepted invalid witness: {name}, {text}")

    reject("complete-seed-exact-boundary", lambda w, _: w["ids"].pop(), "hit list")
    reject("complete-seed-exact-boundary", lambda w, _: w["ids"].reverse(), "hit list")
    reject("empty", lambda w, _: w.update(count=True), "nonnegative integer")
    reject("empty", lambda w, _: w["centre"].update(d="0"), "denominator")
    reject("pair-irrational", lambda w, _: w["centre"].update(q="-1"), "radicand")
    reject("pair-irrational", lambda w, _: w.update(rows=0), "wrong rows", ("--union",))
    reject("pair-irrational", lambda w, _: w.update(seed_count=1), "wrong seed count")
    reject("pair-irrational", lambda w, _: w.update(count=1), "wrong primary count")
    reject("pair-irrational", lambda w, _: w["support"].reverse(), "tie order")
    reject("pair-irrational", lambda w, _: w["stats"].update(normal_rejected=1),
           "normal gate used", ("--no-normal",))
    reject("triple-positive-root",
           lambda w, _: w["centre"]["b"].__setitem__(2, str(-int(w["centre"]["b"][2]))),
           "wrong secondary squared distance")
    reject("axis-tied-pair-keep-triples",
           lambda w, c: w.update(support=[c.rows[2][0], c.rows[3][0]]), "tie order")

    def older_tie(w, c):
        w.update(support=[c.rows[0][0]], ids=[c.rows[0][0], c.rows[1][0]],
                 centre={"a": ["8", "0", "0"], "b": ["0", "0", "0"], "d": "1", "q": "0"})
    reject("count-equal-closer-later", older_tie, "wrong secondary squared distance")

    c, best = by_name["incidental-triple-normal-gate"]
    verify(c, fixture_wire(c, best, normal=True), best)
    # Exercise exact equality between different encodings, including one above
    # and one below the same huge irrational cancellation.
    expect(compare((0, 3, F(2)), (0, 1, F(18))) == 0, "equivalent radicals")
    expect(compare((F(1), -1, F(1)), (0, 9, F(0))) == 0, "rational and zero radicals")
    huge = 10**250
    expect(compare((huge, 1, F(3)), (0, 1, F(huge*huge + 1))) == 1,
           "distinct cross-radical interval")
    expect(compare((0, -1, F(huge*huge + 1)), (-huge, 0, F(0))) == -1,
           "single-radical near cancellation")


def reject_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        expect(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def run(binary, flags, wire):
    env = dict(os.environ, LC_ALL="C")
    return subprocess.run([binary, *flags], input=wire, capture_output=True,
                          text=True, timeout=120, env=env)


def verify_batch(binary, flags, cases, optima, indices):
    proc = run(binary, flags, "".join(cases[i].wire() for i in indices))
    expect(proc.returncode == 0,
           f"{flags}: process exited {proc.returncode}, stderr={proc.stderr[-1500:]!r}")
    lines = proc.stdout.splitlines()
    expect(len(lines) == len(indices),
           f"{flags}: output has {len(lines)} lines, expected {len(indices)}")
    for i, line in zip(indices, lines):
        try:
            result = json.loads(line, object_pairs_hook=reject_duplicate_keys)
            verify(cases[i], result, optima[i], flags)
        except (Failure, ArithmeticError, ValueError) as e:
            raise Failure(f"{cases[i].name} {flags}:\n{cases[i].wire()}"
                          f"{line[:2400]}\n{e}") from e


def verify_invalid(binary):
    invalid = {
        "partial-header": "1 5 0 0\n",
        "partial-row": "1 5 0 0 0\n1 2 3\n",
        "missing-row": "2 5 0 0 0\n1 2 3 4\n",
        "zero-radius": "0 0 0 0 0\n",
        "negative-radius": "1 -5 0 0 0\n1 2 3 4\n",
        "negative-n": "-1 5 0 0 0\n",
        "overflow-n": "2147483648 5 0 0 0\n",
        "label-overflow": f"1 5 0 0 0\n{I64_MAX+1} 2 3 4\n",
        "label-underflow": f"1 5 0 0 0\n{I64_MIN-1} 2 3 4\n",
        "repeated-label": "2 6 0 0 0\n9 2 3 4\n9 1 4 5\n",
        "repeated-label-distinct-spelling": "2 6 0 0 0\n9 2 3 4\n09 1 4 5\n",
        "noninteger-coordinate": "1 5 0 0 0\n1 2e9 3 4\n",
        "noninteger-radius": "0 1.5 0 0 0\n",
        "out-of-range-n-with-leading-digits": f"{10**80} 5 0 0 0\n",
    }
    for name, wire in invalid.items():
        proc = run(binary, (), wire)
        expect(proc.returncode > 0 and not proc.stdout.strip(),
               f"invalid {name}: exit {proc.returncode}, stdout={proc.stdout[:400]!r}")
    for flags in ((), OPTIONS):
        proc = run(binary, flags, "")
        expect(proc.returncode == 0 and not proc.stdout.strip(),
               f"empty stream in mode {flags} was not accepted")


def mode_batches(size, control_size, mode):
    """Default on everything; single switches also full; all modes on controls."""
    for k in range(len(OPTIONS)+1):
        for flags in combinations(OPTIONS, k):
            if k <= 1 or mode == "large":
                indices = range(size)
            else:
                stride = 11 if mode == "quick" else 9
                indices = tuple(range(control_size)) + tuple(range(control_size, size, stride))
            yield flags, indices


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
    fixed = controls()
    cases = fixed + list(exhaustive(args.mode)) + list(random_cases(args.mode))
    optima = []
    cross_checks = 0
    for c in cases:
        best = nearest_oracle(c)
        optima.append(best)
        if len(c.rows) <= 10 or len(optima) <= len(fixed):
            second = meb_count(c)
            expect(best.count == second,
                   f"{c.name}: section count {best.count} != MEB count {second}\n{c.wire()}")
            cross_checks += 1
    expected_self_control(cases, optima)
    validator_negative_controls(cases, optima)
    # Independently exercise menu survivability and the optional normal gate
    # before any executable is needed, including on all union-reduced inputs.
    for i, (c, opt) in enumerate(zip(cases, optima)):
        for flags in ((), ("--union",), ("--union", "--no-miss", "--no-normal")):
            selected = (union_labels(c, len(opt.seed_ids)) if "--union" in flags
                        else tuple(label for label, _ in c.rows))
            menu_winners(c, opt, flags, selected)
            if i < len(fixed) or i % 11 == 0:
                w = fixture_wire(c, opt, flags)
                verify(c, json.loads(json.dumps(w), object_pairs_hook=reject_duplicate_keys),
                       opt, flags)
    print(f"{len(cases)} oracle cases; {cross_checks} independent MEB counts; "
          f"hand-checked controls and invalid-witness checks passed ({monotonic()-start:.2f}s)",
          flush=True)
    if args.binary is not None:
        binary = str(args.binary.resolve())
        total = 0
        for flags, indices in mode_batches(len(cases), len(fixed), args.mode):
            verify_batch(binary, flags, cases, optima, indices)
            total += len(indices)
        verify_invalid(binary)
        print(f"{total} external witnesses across 16 option modes; malformed/empty input "
              f"checks passed ({monotonic()-start:.2f}s total)")


if __name__ == "__main__":
    try:
        main()
    except (Failure, ArithmeticError, ValueError, OSError, subprocess.SubprocessError) as e:
        print(f"FAIL: {e}", file=sys.stderr)
        sys.exit(1)
