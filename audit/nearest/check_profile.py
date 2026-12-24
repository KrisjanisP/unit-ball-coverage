#!/usr/bin/env python3
"""Verify an entire count versus reference-distance frontier exactly.

Each breakpoint attains its count. A single closed-box proof bounds every
quota over real centres, independently of the producer's search. Timings,
row selection and traversal counters are schema-checked, not certified.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from check_nearest import (COUNTERS, Centre, Limits, certify_projection, distinct_object,
                           gap2, is_int, load_cases, point_gap2, reject_nonfinite, require,
                           seed_hits, sign)


PROFILE_LIMITS = Limits(max_depth=256, max_boxes=2_000_000, max_ball_tests=250_000_000)
RESULT_FIELDS = set("seed_count rows frontier stats wall_ns cpu_ns".split())


@dataclass(frozen=True)
class Distance2:
    """Squared distance (a + b sqrt(q)) / d in scaled input units."""

    a: int
    b: int
    q: int
    d: int

    def compare(self, other):
        # Compare A + B sqrt(q) to C sqrt(p) after clearing positive
        # denominators. Only square terms of like sign, reversing for negatives.
        a = self.a*other.d - other.a*self.d
        b, c = self.b*other.d, other.b*self.d
        left, right = sign(a, b, self.q), sign(0, c, other.q)
        if left != right:
            return 1 if left > right else -1
        if not left:
            return 0
        return left * sign(a*a + b*b*self.q - c*c*other.q, 2*a*b, self.q)

    def above(self, gap, depth=0):
        """Strict comparison with gap / 2**(2*depth), including closed ties."""
        shift = 2*depth
        return sign((self.a << shift) - self.d*gap, self.b << shift, self.q) > 0

    def metres6(self, scale):
        """Bracket the rounded micrometre count by half-unit signs, ties to even."""
        a, b, d = self.a*4*10**12, self.b*4*10**12, self.d*scale**2

        def rounds_above(n):
            side = sign(a - d*(2*n+1)**2, b, self.q)
            return side > 0 or (side == 0 and n % 2 == 1)

        lo, hi = 0, 1
        while rounds_above(hi):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if rounds_above(mid):
                lo = mid + 1
            else:
                hi = mid
        return f"{lo // 10**6}.{lo % 10**6:06d}"

    def expression(self):
        return dict(a=str(self.a), b=str(self.b), q=str(self.q), d=str(self.d))


def _witness(case, row, first, at_seed, positions):
    require(type(row) is dict and row.keys() == {"count", "support", "centre"},
            "wrong breakpoint fields")
    require(is_int(row["count"], 0, case.optimum), "invalid count")
    original = Centre.parse(row["centre"])
    x = original.rationalize()
    limit = (x.d * case.radius)**2
    count = overlap = 0
    tight = set()
    for label, p in zip(case.labels, case.points, strict=True):
        a, b = x.distance2_numerator(p)
        side = sign(a-limit, b, x.q)
        if side <= 0:
            count += 1
            overlap += label in at_seed
            if side == 0:
                tight.add(label)
    require(count == row["count"], "count disagrees with exact hits")
    labels = row["support"]
    require(type(labels) is list and len(labels) <= 3
            and all(type(i) is int and i in tight for i in labels)
            and len(set(labels)) == len(labels), "invalid, repeated or non-tight support")
    support = tuple(positions[i] for i in labels)
    if first:
        require(not labels and original == Centre(case.seed, (0, 0, 0), 0, 1)
                and count == len(at_seed), "first breakpoint must be the seed with empty support")
    else:
        rank = [(i in at_seed, positions[i]) for i in labels]
        require(rank and not rank[0][0] and rank == sorted(rank), "invalid support generator order")
        certify_projection(x, case.seed, tuple(case.points[i] for i in support))
    cost = Distance2(*x.distance2_numerator(case.seed), x.q, x.d**2)
    report = dict(count=count, seed_intersection=overlap, support=labels,
                  scaled_distance2=cost.expression(), distance_m=cost.metres6(case.scale))
    return cost, support, report


def _certify_boxes(case, targets, limits):
    """Prove count <= M and cost >= targets[count].cost everywhere.

    Clamping to the extrema of all votes AND the seed preserves hits and
    cannot increase cost. Closed children cover the root; a ball is removed
    only when disjoint, retaining every possible hit label, even at equality.

    For u remaining labels, a centre has h <= u hits. If u > M, neither
    distance nor projection can close this box. Otherwise monotonicity gives
    d[h] <= d[u]. If the box gap only covers d[u-1], the sole outstanding
    possibility is h = u: then *every* remaining label is hit, so having
    the certified projection support for d[u] among them suffices.

    This bounded search need not finish a proof, e.g. near tied witnesses
    with different supports or jumps in count. Exhaustion is never success.
    """
    seed, points, optimum = case.seed, case.points, case.optimum
    r2 = case.radius**2
    axes = tuple(zip(seed, *points, strict=True))
    stack = [(tuple(map(min, axes)), tuple(map(max, axes)), 0, range(len(points)))]
    boxes = deepest = tests = distance = projection = 0
    while stack:
        lo, hi, k, previous = stack.pop()
        boxes += 1
        deepest = max(deepest, k)
        tests += len(previous)
        require(boxes <= limits.max_boxes and k <= limits.max_depth
                and tests <= limits.max_ball_tests,
                f"box certificate exhausted budget: boxes={boxes}, depth={deepest}, tests={tests}")
        radius2 = r2 << (2*k)
        members = tuple(i for i in previous if gap2(points[i], lo, hi, k) <= radius2)
        u = len(members)
        if u <= optimum:
            gap = gap2(seed, lo, hi, k)
            cost, support = targets[u]
            if not cost.above(gap, k):
                distance += 1
                continue
            if (u and not targets[u-1][0].above(gap, k)
                    and all(i in members for i in support)):
                projection += 1
                continue

        # A midpoint can refute the profile, never prove the box.
        mid = tuple(a+b for a, b in zip(lo, hi, strict=True))
        mid_gap = point_gap2(seed, mid, k+1)
        if u > optimum or targets[u][0].above(mid_gap, k+1):
            tests += u
            require(tests <= limits.max_ball_tests, f"witness tests exhausted budget: {tests}")
            hits = sum(point_gap2(points[i], mid, k+1) <= 4*radius2 for i in members)
            require(hits <= optimum, f"box witness beats primary count: {hits} > {optimum}")
            require(not targets[hits][0].above(mid_gap, k+1),
                    f"box witness improves quota {hits}")

        widths = tuple(b-a for a, b in zip(lo, hi, strict=True))
        axis = max(range(3), key=widths.__getitem__)
        require(widths[axis] > 0, "unresolved point box")
        low2, high2 = tuple(2*a for a in lo), tuple(2*b for b in hi)
        cut = mid[axis]
        left_hi = high2[:axis] + (cut,) + high2[axis+1:]
        right_lo = low2[:axis] + (cut,) + low2[axis+1:]
        left, right = (low2, left_hi, k+1, members), (right_lo, high2, k+1, members)
        stack.extend((right, left) if (seed[axis] << (k+1)) <= cut else (left, right))
    return dict(boxes=boxes, max_depth=deepest, ball_tests=tests,
                by_distance=distance, by_projection=projection)


def verify_result(case, result, *, limits=PROFILE_LIMITS):
    n = len(case.points)
    require(len(case.labels) == n == len(set(case.labels))
            and all(is_int(i, -(1 << 63), (1 << 63)-1) for i in case.labels),
            "case: invalid labels")
    require(is_int(case.radius, 1) and is_int(case.scale, 1)
            and is_int(case.optimum, int(n > 0), n), "case: invalid radius, scale or optimum")
    require(all(len(p) == 3 and all(type(x) is int for x in p)
                for p in (case.seed, *case.points)), "case: invalid scaled point")
    require(type(result) is dict and result.keys() == RESULT_FIELDS, "result: wrong fields")
    at_seed = set(seed_hits(case))
    require(is_int(result["seed_count"], 0, case.optimum) and result["seed_count"] == len(at_seed),
            "result.seed_count disagrees with exact hits or exceeds optimum")
    require(is_int(result["rows"], 0, n), "result.rows: invalid count")
    require(all(is_int(result[key], 0) for key in ("wall_ns", "cpu_ns")), "result: invalid time")
    stats = result["stats"]
    require(type(stats) is dict and stats.keys() == COUNTERS
            and all(is_int(v, 0) for v in stats.values()), "result.stats: invalid counters")
    rows = result["frontier"]
    require(type(rows) is list and 1 <= len(rows) <= case.optimum-len(at_seed)+1,
            "invalid frontier length")
    positions = {label: i for i, label in enumerate(case.labels)}
    targets, frontier = [], []
    for j, row in enumerate(rows):
        try:
            cost, support, report = _witness(case, row, j == 0, at_seed, positions)
            count = report["count"]
            require(count >= len(targets), "counts must strictly increase")
            require(not targets or cost.compare(targets[-1][0]) > 0,
                    "squared distances must strictly increase")
            # First attaining breakpoint for every quota, including 0.
            targets.extend([(cost, support)] * (count+1-len(targets)))
            frontier.append(report)
        except ValueError as exc:
            raise ValueError(f"frontier[{j}]: {exc}") from exc
    require(len(targets) == case.optimum+1, f"final count is not known optimum {case.optimum}")
    proof = _certify_boxes(case, targets, limits)

    def within(multiple):
        bound = (multiple*case.radius)**2
        return max(i for i, (cost, _) in enumerate(targets) if not cost.above(bound))

    return dict(n=n, seed_count=len(at_seed), count=case.optimum, scale=str(case.scale),
                r=str(Fraction(case.radius, case.scale)), within_1r=within(1), within_2r=within(2),
                frontier=frontier, certificate=proof)


def reject_float(token):
    raise ValueError(f"expected integer, got {token}")


def read_profiles(lines, cases):
    results = {}
    for lineno, line in enumerate(lines, 1):
        try:
            row = json.loads(line, object_pairs_hook=distinct_object,
                             parse_float=reject_float, parse_constant=reject_nonfinite)
            require(type(row) is dict and row.keys() == {"id", "result"}, "wrong row fields")
            name = row["id"]
            require(type(name) is str and name in cases and name not in results,
                    "unexpected or duplicate case ID")
            results[name] = row["result"]
        except ValueError as exc:
            raise ValueError(f"JSONL line {lineno}: {exc}") from exc
    require(results.keys() == cases.keys(), f"missing results: {sorted(cases.keys()-results.keys())}")
    return results


def verify_file(input_dir, profile_path, root, *, limits=PROFILE_LIMITS):
    cases = load_cases(input_dir, root)
    with Path(profile_path).open(encoding="utf-8") as file:
        results = read_profiles(file, cases)
    checked = {}
    for name, case in cases.items():
        try:
            checked[name] = verify_result(case, results[name], limits=limits)
        except ValueError as exc:
            raise ValueError(f"{name}: {exc}") from exc
    return dict(status="verified", cases=checked)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    parser.add_argument("profile_jsonl", type=Path, metavar="PROFILE_JSONL")
    parser.add_argument("--root", required=True, type=Path, help="max-cover-sphere project root")
    args = parser.parse_args(argv)
    try:
        report = verify_file(args.input_dir, args.profile_jsonl, args.root)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"profile certificate failed: {exc}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
