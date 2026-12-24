#!/usr/bin/env python3
"""Verify an attaining centre, primary maximum, and secondary minimum exactly.

The checker does not enumerate menu points or replay timing/search counters.
It certifies objective values, not the producer's traversal among exact ties.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import re
import runpy


# Primary depths from the earlier registration audit (depth.json). Each is
# independently bounded from above here, not trusted as a search certificate.
DEPTHS = dict(zip(("studyroom", "hotel", "loop-closure", "gazebo", "forest",
                   "low-overlap", "resso"), (157, 36, 53, 203, 108, 22, 36),
                  strict=True))
PIN_FILE_SHA256 = "ea08ef55056b04302c7f2165761ab7c0cd5dd6d7f1f3463e8d4b1c504631bc96"
RESULT_FIELDS = set("count ids seed_count rows support centre stats wall_ns cpu_ns".split())
COUNTERS = set("anchors pairs triples normal_rejected scored updates".split())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def is_int(n, lo, hi=None):
    return type(n) is int and n >= lo and (hi is None or n <= hi)


def decimal(s):
    require(type(s) is str and re.fullmatch(r"0|-?[1-9][0-9]*", s),
            "centre coordinates and scalars must be decimal integer strings")
    return int(s)


def sign(a, b, q):
    """Sign of a + b sqrt(q) for q >= 0, with no numerical approximation."""
    sa, sb = (a > 0) - (a < 0), (b > 0) - (b < 0)
    if not q or not sb:
        return sa
    if not sa or sa == sb:
        return sb
    u, v = a*a, q*b*b
    return sa * ((u > v) - (u < v))


def plus(u, v):
    return u[0]+v[0], u[1]+v[1]


def times(u, v, q):
    a, b = u
    c, d = v
    return a*c + q*b*d, a*d + b*c


def minus(u):
    return -u[0], -u[1]


def dot(u, v, q):
    total = (0, 0)
    for a, b in zip(u, v, strict=True):
        total = plus(total, times(a, b, q))
    return total


def det(rows, q):
    if len(rows) == 1:
        return rows[0][0]
    total = (0, 0)
    for j, entry in enumerate(rows[0]):
        minor = [row[:j] + row[j+1:] for row in rows[1:]]
        term = times(entry, det(minor, q), q)
        total = plus(total, minus(term) if j % 2 else term)
    return total


@dataclass(frozen=True)
class Centre:
    a: tuple
    b: tuple
    q: int
    d: int

    @classmethod
    def parse(cls, row):
        require(type(row) is dict and row.keys() == {"a", "b", "q", "d"},
                "centre: wrong fields")
        for key in ("a", "b"):
            require(type(row[key]) is list and len(row[key]) == 3,
                    f"centre.{key}: expected a triple")
        result = cls(tuple(map(decimal, row["a"])), tuple(map(decimal, row["b"])),
                     decimal(row["q"]), decimal(row["d"]))
        require(result.q >= 0 and result.d > 0, "centre: bad radicand or denominator")
        return result

    def rationalize(self):
        k = isqrt(self.q)
        if k*k != self.q:
            return self
        return Centre(tuple(a + b*k for a, b in zip(self.a, self.b, strict=True)),
                      (0, 0, 0), 0, self.d)

    def normal(self, p):
        return tuple((a - self.d*t, b) for a, b, t in zip(self.a, self.b, p, strict=True))

    def distance2_numerator(self, p):
        u = self.normal(p)
        return dot(u, u, self.q)


def certify_projection(centre, seed, sites):
    """Cramer's rule over Q(sqrt(q)), with a full-vector residual check.

    We use normals scaled by the same positive d as the target s-x.
    For a feasible y, (x-p_i)·(y-x) <= -||y-x||²/2. A nonnegative
    combination giving s-x implies that y cannot be closer to s than x.
    A singular Gram matrix is not a certificate, even at a tangency.
    """
    q = centre.q
    normals = tuple(centre.normal(p) for p in sites)
    target = tuple(map(minus, centre.normal(seed)))
    gram = [[dot(u, v, q) for v in normals] for u in normals]
    rhs = [dot(u, target, q) for u in normals]
    den = det(gram, q)
    require(sign(*den, q) > 0, "support projection: dependent normals (unsupported)")
    nums = []
    for j in range(len(normals)):
        num = det([row[:j] + [v] + row[j+1:] for row, v in zip(gram, rhs, strict=True)], q)
        require(sign(*num, q) >= 0, "support projection: negative multiplier")
        nums.append(num)
    for column, t in zip(zip(*normals, strict=True), target, strict=True):
        residual = plus(dot(tuple(nums), column, q), minus(times(den, t, q)))
        require(sign(*residual, q) == 0, "support projection: nonzero normal residual")


@dataclass(frozen=True)
class Case:
    labels: tuple
    points: tuple
    radius: int
    seed: tuple
    optimum: int
    scale: int = 1


def seed_hits(case):
    r2 = case.radius**2
    s = case.seed
    return [label for label, p in zip(case.labels, case.points, strict=True)
            if sum((a-b)**2 for a, b in zip(p, s, strict=True)) <= r2]


@dataclass(frozen=True)
class Limits:
    max_boxes: int = 1_000_001
    max_depth: int = 256
    max_ball_tests: int = 75_000_000


def gap2(p, lo, hi, depth):
    """Squared distance to a dyadic box, multiplied by 2**(2*depth)."""
    x, y, z = (p[0] << depth), (p[1] << depth), (p[2] << depth)
    u = max(lo[0]-x, 0, x-hi[0])
    v = max(lo[1]-y, 0, y-hi[1])
    w = max(lo[2]-z, 0, z-hi[2])
    return u*u + v*v + w*w


def point_gap2(p, w, depth):
    a, b, c = ((p[0] << depth)-w[0], (p[1] << depth)-w[1], (p[2] << depth)-w[2])
    return a*a + b*b + c*c


def _certify_boxes(case, centre, support, limits):
    """Prove both bounds, given that the support projection was checked.

    Coordinate-wise clamping to the extrema of votes AND seed preserves
    every hit and cannot increase seed distance. The root thus suffices.
    The stack covers this root by two *closed* dyadic children per split;
    ball tests discard only disjoint balls and carry all label multiplicity.
    A box with more than OPT candidates needs a primary proof regardless of
    its distance. At exactly OPT, any maximizer hits EVERY candidate; if
    these include the certified support, projection gives the lower bound.

    This is a bounded proof search, not a decision procedure for degenerate
    cases or tied nearest centres with disjoint supports. A cap is failure.
    """
    opt, s = case.optimum, case.seed
    a, b = centre.distance2_numerator(s)
    d2, q, r2 = centre.d**2, centre.q, case.radius**2

    def strictly_closer(squared_gap, depth):
        k = 2*depth
        return sign(d2*squared_gap - (a << k), -(b << k), q) < 0

    axes = tuple(zip(s, *case.points, strict=True))
    lo, hi = tuple(map(min, axes)), tuple(map(max, axes))
    stack = [(lo, hi, 0, range(len(case.points)))]
    boxes = deepest = tests = below = distance = projection = 0
    while stack:
        lo, hi, k, previous = stack.pop()
        boxes += 1
        deepest = max(deepest, k)
        tests += len(previous)
        require(boxes <= limits.max_boxes and k <= limits.max_depth
                and tests <= limits.max_ball_tests,
                f"box certificate exhausted budget: boxes={boxes}, depth={deepest}, tests={tests}")
        twice = 2*k
        rlimit = r2 << twice
        members = tuple(i for i in previous if gap2(case.points[i], lo, hi, k) <= rlimit)
        upper = len(members)
        if upper < opt:
            below += 1
            continue
        closer = strictly_closer(gap2(s, lo, hi, k), k)
        if upper == opt:
            if not closer:
                distance += 1
                continue
            if all(i in members for i in support):
                projection += 1
                continue

        # A seed clamp may approach the edge of a counterexample region
        # forever from outside. Also test the box midpoint to probe its inside.
        w = tuple(max(u, min(v, t << k)) for u, v, t in zip(lo, hi, s, strict=True))
        mid = tuple(u+v for u, v in zip(lo, hi, strict=True))
        probes = [(w, k, closer)]
        if mid != tuple(2*t for t in w):
            probes.append((mid, k+1, strictly_closer(point_gap2(s, mid, k+1), k+1)))
        for point, level, better in probes:
            if upper == opt and not better:
                continue
            tests += upper
            require(tests <= limits.max_ball_tests, f"witness tests exhausted budget: {tests}")
            limit = r2 << (2*level)
            witness = sum(point_gap2(case.points[i], point, level) <= limit for i in members)
            require(witness <= opt, f"box witness beats primary count: {witness} > {opt}")
            require(not (better and witness == opt), "box witness attains OPT closer to seed")

        widths = tuple(v-u for u, v in zip(lo, hi, strict=True))
        axis = max(range(3), key=widths.__getitem__)
        require(widths[axis] > 0, "unresolved point box")
        midpoint = mid[axis]  # numerator at child denominator
        low2, high2 = tuple(2*u for u in lo), tuple(2*v for v in hi)
        left_hi = high2[:axis] + (midpoint,) + high2[axis+1:]
        right_lo = low2[:axis] + (midpoint,) + low2[axis+1:]
        # Visit the seed-side child first without changing the box coverage.
        left, right = (low2, left_hi, k+1, members), (right_lo, high2, k+1, members)
        stack.extend((right, left) if (s[axis] << (k+1)) <= midpoint else (left, right))
    return dict(boxes=boxes, max_depth=deepest, ball_tests=tests, below_optimum=below,
                by_distance=distance, by_projection=projection)


def verify_result(case, result, *, limits=Limits()):
    """Fail closed on an invalid result or incomplete bounded certificate."""
    n = len(case.points)
    require(len(case.labels) == n == len(set(case.labels))
            and all(is_int(i, -(1 << 63), (1 << 63)-1) for i in case.labels),
            "case: invalid labels")
    require(is_int(case.radius, 1) and is_int(case.optimum, int(n > 0), n)
            and is_int(case.scale, 1), "case: invalid radius, scale, or optimum")
    require(all(len(p) == 3 and all(type(x) is int for x in p)
                for p in (case.seed, *case.points)), "case: invalid scaled point")
    require(type(result) is dict and result.keys() == RESULT_FIELDS, "result: wrong fields")
    for key in ("count", "seed_count", "rows"):
        require(is_int(result[key], 0, n), f"result.{key}: invalid count")
    for key in ("wall_ns", "cpu_ns"):
        require(is_int(result[key], 0), f"result.{key}: invalid time")
    stats = result["stats"]
    require(type(stats) is dict and COUNTERS <= stats.keys()
            and all(is_int(v, 0) for v in stats.values()), "result.stats: invalid counters")
    original = Centre.parse(result["centre"])
    x = original.rationalize()
    limit = (x.d * case.radius)**2
    positions = {label: i for i, label in enumerate(case.labels)}
    hits, tight = [], set()
    for label, p in zip(case.labels, case.points, strict=True):
        a, b = x.distance2_numerator(p)
        side = sign(a-limit, b, x.q)
        if side <= 0:
            hits.append(label)
            if side == 0:
                tight.add(label)
    ids = result["ids"]
    require(type(ids) is list and all(type(i) is int for i in ids) and ids == hits,
            "result.ids: not the exact original-order hits")
    require(result["count"] == len(hits), "result.count disagrees with exact hits")
    require(len(hits) == case.optimum, f"result.count is not known optimum {case.optimum}")

    at_seed = seed_hits(case)
    require(result["seed_count"] == len(at_seed), "result.seed_count disagrees with exact hits")
    require(len(at_seed) <= case.optimum, "seed beats claimed primary optimum")
    labels = result["support"]
    require(type(labels) is list and len(labels) <= 3 and all(type(i) is int for i in labels)
            and len(set(labels)) == len(labels) and all(i in tight for i in labels),
            "result.support: invalid, repeated, or non-tight label")
    a, b = x.distance2_numerator(case.seed)
    if len(at_seed) == case.optimum:
        require(not labels and original == Centre(case.seed, (0, 0, 0), 0, 1),
                "optimal seed must win the count tie with empty support")
    else:
        require(labels and sign(a, b, x.q) > 0, "non-seed optimum requires nonempty support")
        at_seed = set(at_seed)
        rank = [(i in at_seed, positions[i]) for i in labels]
        require(not rank[0][0] and rank == sorted(rank), "result.support: invalid generator order")
    support = tuple(positions[i] for i in labels)
    if support:
        certify_projection(x, case.seed, tuple(case.points[i] for i in support))
    proof = _certify_boxes(case, x, support, limits)
    return dict(count=len(hits), seed_count=result["seed_count"], scale=str(case.scale),
                scaled_distance2=dict(a=str(a), b=str(b), q=str(x.q), d=str(x.d**2)),
                certificate=proof)


def load_cases(input_dir, root):
    """Read exactly the seven pinned exports using the old localization parser."""
    root = Path(root).resolve()
    helper = runpy.run_path(str(root / "audit/check_localization.py"))
    pin_path = root / "benchmarks/registration/inputs.sha256"
    require(sha256(pin_path.read_bytes()).hexdigest() == PIN_FILE_SHA256,
            "frozen pin file SHA-256 mismatch")
    raw, _ = helper["pinned_inputs"](Path(input_dir), pin_path)
    manifest = helper["decode"](raw["manifest.json"])
    require([row["id"] for row in manifest] == list(DEPTHS), "manifest case IDs/order")
    cases = {}
    for meta in manifest:
        name = meta["id"]
        labels, points, base, radius, seed, reference = helper["geometry"](
            helper["decode"](raw[f"{name}.json"]), meta)
        # Remove localization-only factor(s) before clearing the nominal
        # votes, seed and radius denominators. No search-grid bits are added.
        scale = lcm(radius.denominator, *(v.denominator for v in seed),
                    *(base // gcd(base, v) for p in points for v in p))
        integer = helper["integer"]
        points = tuple(tuple(integer(Fraction(v*scale, base)) for v in p) for p in points)
        case = Case(tuple(labels), points, integer(radius*scale),
                    tuple(integer(v*scale) for v in seed), DEPTHS[name], scale)
        require(sorted(seed_hits(case)) == reference, f"{name}: pinned seed labels mismatch")
        cases[name] = case
    return cases


def distinct_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON object key")
    return obj


def reject_nonfinite(s):
    raise ValueError(f"nonfinite JSON value: {s}")


def load_results(path, expected):
    results = {}
    with Path(path).open(encoding="utf-8") as file:
        for lineno, line in enumerate(file, 1):
            try:
                row = json.loads(line, object_pairs_hook=distinct_object,
                                 parse_float=Fraction, parse_constant=reject_nonfinite)
                require(type(row) is dict and {"id", "result"} <= row.keys(),
                        "expected object with id and result")
                name = row["id"]
                require(type(name) is str and name in expected and name not in results,
                        "unexpected or duplicate case ID")
                results[name] = row["result"]
            except ValueError as exc:
                raise ValueError(f"JSONL line {lineno}: {exc}") from exc
    require(results.keys() == expected.keys(), f"missing results: {expected.keys()-results.keys()}")
    return results


def verify_file(input_dir, results_path, root, *, limits=Limits()):
    cases = load_cases(input_dir, root)
    results = load_results(results_path, cases)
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
    parser.add_argument("results_jsonl", type=Path, metavar="RESULTS_JSONL")
    parser.add_argument("--root", required=True, type=Path, help="max-cover-sphere project root")
    args = parser.parse_args(argv)
    try:
        report = verify_file(args.input_dir, args.results_jsonl, args.root)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"nearest certificate failed: {exc}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
