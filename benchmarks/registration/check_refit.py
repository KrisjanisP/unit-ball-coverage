#!/usr/bin/env python3
"""Verify refits against the independently checked registration clique list.

Usage: python3 -B check_refit.py INPUT_DIR MEANS_JSON REFIT_JSON
The means report must have passed check_means.py; this check binds its bytes
but does not reprove clique enumeration. No solver code or trace is needed.
"""

import argparse
import json
import math
import re
import sys
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import verify


DELTA = Fraction(1, 100_000_000)
EXPECTED_MAXIMA = 42
BOX_LIMIT = 1_000_001
LEVEL_LIMIT = 256
ERRORS = (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError)


def object_row(value):
    verify.require(type(value) is dict, "expected a JSON object")
    return value


def check_case_order(rows, field):
    ids = tuple(object_row(row)["id"] for row in verify.array(rows))
    verify.require(ids == verify.CASES, f"{field}: case ids or order mismatch")


def canonical_fraction(value):
    verify.require(type(value) is str and
                   re.fullmatch(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?", value),
                   "witness coordinate must be a canonical Fraction string")
    number = Fraction(value)
    verify.require(str(number) == value, "witness coordinate must be a canonical Fraction string")
    return number


def rescale(instance, delta):
    scale = math.lcm(instance.scale, delta.denominator)
    factor = scale // instance.scale
    step = delta.numerator * (scale // delta.denominator)
    verify.require(instance.radius * factor >= step > 0, "invalid contracted radius")
    return replace(instance, scale=scale, radius=instance.radius * factor,
                   points=tuple((x * factor, y * factor, z * factor)
                                for x, y, z in instance.points)), step


def box_upper(points, low, high, radius_squared):
    """Keep labelled balls intersecting the closed box, and sum their weights."""
    ax, ay, az = low
    bx, by, bz = high
    kept = []
    upper = 0
    for ball in points:
        x, y, z, weight = ball
        dx = ax - x if x < ax else x - bx if x > bx else 0
        dy = ay - y if y < ay else y - by if y > by else 0
        dz = az - z if z < az else z - bz if z > bz else 0
        if dx*dx + dy*dy + dz*dz <= radius_squared:
            kept.append(ball)
            upper += weight
    return kept, upper


def certify_weighted_bound(instance, clique, bound):
    """Exhaustively certify the weighted upper bound with a fresh exact DFS."""
    # Clamping to the vote ranges improves distances to all votes at once.
    # Reserve one bit per possible halving so every split is exact.
    points = [(x << LEVEL_LIMIT, y << LEVEL_LIMIT, z << LEVEL_LIMIT)
              for x, y, z in instance.points]
    low = tuple(map(min, zip(*points)))
    high = tuple(map(max, zip(*points)))
    radius_squared = (instance.radius << LEVEL_LIMIT)**2
    heavy = len(points) + 2
    stack = [(low, high, 0,
              [(*p, heavy if i in clique else 1) for i, p in enumerate(points)])]
    boxes = 1
    leaves = deepest = terminal_bound = 0
    while stack:
        low, high, level, parent = stack.pop()
        deepest = max(deepest, level)
        candidates, upper = box_upper(parent, low, high, radius_squared)
        if upper <= bound:
            leaves += 1
            terminal_bound = max(terminal_bound, upper)
            continue
        verify.require(level < LEVEL_LIMIT and boxes + 2 <= BOX_LIMIT,
                       "weighted DFS limit reached with an unproved bound")
        axis = max(range(3), key=lambda j: high[j] - low[j])
        a, b = low[axis], high[axis]
        mid, rem = divmod(a + b, 2)
        verify.require(not rem and a < mid < b, "weighted DFS exhausted exact subdivision")
        left_high = high[:axis] + (mid,) + high[axis+1:]
        right_low = low[:axis] + (mid,) + low[axis+1:]
        # Both child boxes contain their entire common face. A parent
        # noncandidate cannot cover any point in either of its children.
        stack.append((right_low, high, level + 1, candidates))
        stack.append((low, left_high, level + 1, candidates))
        boxes += 2
    return {"boxes": boxes, "leaves": leaves, "max_level": deepest,
            "max_terminal_upper_bound": terminal_bound}


def check_witness(instance, step, clique, row):
    witness = verify.vector(row["witness"], 3, canonical_fraction)
    ids = verify.covered_ids(instance, witness)
    contracted = replace(instance, radius=instance.radius - step)
    verify.require(verify.covered_ids(contracted, witness) == ids,
                   "witness coverage differs at nominal and contracted radii")
    reported_ids = verify.label_list(row["covered_ids"], len(instance.points), "covered_ids")
    verify.require(reported_ids == ids,
                   "covered_ids: mismatch or not in label order")
    pair = (sum(i in clique for i in ids), len(ids))
    verify.match(row, "clique_count", pair[0])
    verify.match(row, "total_count", pair[1])
    return pair


def check_case(instance, delta, case, means, report):
    n = len(instance.points)
    size = means["clique_size"]
    verify.require(type(size) is int and 0 < size <= n, "invalid means clique_size")
    maxima = verify.array(means["maxima"])
    verify.require(maxima, "no means maxima")
    claimed = verify.array(report["maxima"])
    verify.require(len(claimed) == len(maxima), "maxima length mismatch")
    metadata = {
        "id": case,
        "n": n,
        "data_sha256": instance.sha256,
        "radius": str(Fraction(instance.radius, instance.scale)),
        "clique_size": size,
        "number_of_maxima": len(maxima),
    }
    for field, value in metadata.items():
        verify.match(means, field, value)
        verify.match(report, field, means[field])

    nominal, step = rescale(instance, delta)
    expanded = replace(nominal, radius=nominal.radius + step)
    counts = Counter()
    dfs = {"boxes": 0, "leaves": 0, "max_level": 0, "max_terminal_upper_bound": 0}
    previous = ()
    for index, (mean_row, row) in enumerate(zip(maxima, claimed)):
        try:
            ids = verify.label_list(object_row(mean_row)["ids"], n, "means ids")
            verify.require(len(ids) == size and ids == sorted(ids) and previous < tuple(ids),
                           "means clique size or order mismatch")
            previous = tuple(ids)
            verify.require(verify.label_list(object_row(row)["ids"], n, "refit ids") == ids,
                           "refit ids do not match means clique")
            clique = set(ids)
            pair = check_witness(nominal, step, clique, row)
            # Weight n+2 for a clique label, 1 otherwise: (n+1)*first +
            # second orders pairs lexicographically, since 0 <= second <= n.
            bound = (n + 1) * pair[0] + pair[1]
            # The contracted witness and expanded upper bound sandwich the
            # optimum at every radius in this interval, including nominal.
            stats = certify_weighted_bound(expanded, clique, bound)
            counts[pair] += 1
            for key, value in stats.items():
                if key in ("boxes", "leaves"):
                    dfs[key] += value
                else:
                    dfs[key] = max(dfs[key], value)
        except ERRORS as exc:
            raise ValueError(f"maxima[{index}]: {exc}") from exc

    # Min/max are all-proposal counts, not the lexicographic first component.
    return {
        **metadata,
        "histogram": [[a, b, frequency] for (a, b), frequency in sorted(counts.items())],
        "min_refit_count": min(b for a, b in counts),
        "max_refit_count": max(b for a, b in counts),
        "dfs": dfs,
    }


def check_refit(input_dir, means_path, report_path):
    manifest, manifest_sha = verify.load_json(input_dir / "manifest.json")
    means, means_sha = verify.load_json(means_path)
    report, report_sha = verify.load_json(report_path)
    object_row(means)
    object_row(report)
    for field, rows in (("manifest", manifest), ("means", means["cases"]),
                        ("refit", report["cases"])):
        check_case_order(rows, field)
    for supplied in (means, report):
        verify.match(supplied, "manifest_sha256", manifest_sha)
    verify.match(report, "means_report_sha256", means_sha)
    delta = verify.reported_number(report["delta"])
    verify.require(delta == DELTA == verify.reported_number(means["delta"]), "delta mismatch")
    # These are producer provenance claims, not inputs to the proof. Require
    # well-formed digests without opening or trusting either solver file.
    for field in ("script_sha256", "depth_script_sha256"):
        value = report[field]
        verify.require(type(value) is str and re.fullmatch(r"[a-f0-9]{64}", value),
                       f"{field}: expected a lowercase SHA-256 digest")
    total = sum(len(verify.array(row["maxima"])) for row in means["cases"])
    verify.require(total == EXPECTED_MAXIMA, "unexpected total number of means maxima")

    results = []
    for case, meta, mean_row, refit_row in zip(verify.CASES, manifest, means["cases"], report["cases"]):
        try:
            instance = verify.registration(input_dir / f"{case}.json", meta)
            results.append(check_case(instance, delta, case, mean_row, refit_row))
        except ERRORS as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {
        "script_sha256": verify.digest(Path(__file__).read_bytes()),
        "verify_script_sha256": verify.digest(Path(verify.__file__).read_bytes()),
        "means_report_sha256": means_sha,
        "report_sha256": report_sha,
        "manifest_sha256": manifest_sha,
        "status": "verified",
        "delta": str(delta),
        "cases": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("means_json", type=Path)
    parser.add_argument("refit_json", type=Path)
    args = parser.parse_args()
    try:
        result = check_refit(args.input_dir, args.means_json, args.refit_json)
    except ERRORS as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
