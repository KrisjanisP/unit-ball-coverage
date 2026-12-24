#!/usr/bin/env python3
"""Refit every listed labelled maximum clique, prioritizing its own votes.

Usage: python3 -B refit.py INPUT_DIR MEANS_JSON

These are finite checks, not a general decision procedure for tangency-only
optima. Samples are rational; the closed boxes bound all real translations.
The list of maximum cliques is input, not independently enumerated here.
"""

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import heapq
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import re

import depth


DELTA = Fraction(1, 100_000_000)
MAX_BOXES = 30_001
MAX_TREE_DEPTH = depth.MAX_TREE_DEPTH


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def score(ids, clique_ids):
    return sum(label in clique_ids for label in ids), len(ids)


def maximum_score(points, radius, clique_ids, seed2, *, max_boxes=MAX_BOXES,
                  max_tree_depth=MAX_TREE_DEPTH):
    """Return doubled centre, all covered labels, and upper-bound replay stats.

    All coordinates and the radius are in common integer units. The seed and
    sampled centres are represented doubled so box midpoints are exact.
    """
    points = tuple(points)
    clique_ids = tuple(clique_ids)
    require(all(len(row) == 4 and all(type(x) is int for x in row) for row in points)
            and len({row[0] for row in points}) == len(points)
            and type(radius) is int and radius >= 0
            and clique_ids and all(type(x) is int for x in clique_ids)
            and len(set(clique_ids)) == len(clique_ids)
            and set(clique_ids) <= {row[0] for row in points}
            and len(seed2) == 3 and all(type(x) is int for x in seed2)
            and type(max_boxes) is int and max_boxes >= 1
            and type(max_tree_depth) is int and max_tree_depth >= 0,
            "invalid scaled search input or limits")
    clique_ids = frozenset(clique_ids)
    members = [row for row in points if row[0] in clique_ids]
    best_centre2 = tuple(seed2)
    best_ids = depth.covered_ids(points, radius, best_centre2)
    best = score(best_ids, clique_ids)
    if best[0] == 0:
        best_centre2 = tuple(2*x for x in min(members)[1:])
        best_ids = depth.covered_ids(points, radius, best_centre2)
        best = score(best_ids, clique_ids)

    # Outside this box no clique member can match, hence no translation can
    # beat the positive primary incumbent. Inside, keep ALL candidate votes.
    lower = tuple(min(row[i] for row in members) - radius for i in (1, 2, 3))
    upper = tuple(max(row[i] for row in members) + radius for i in (1, 2, 3))
    radius_squared = radius * radius
    candidates = depth.box_candidates(points, radius_squared, lower, upper)
    root_bound = score([row[0] for row in candidates], clique_ids)
    stats = {
        "root_lower_scaled": list(map(str, lower)),
        "root_upper_scaled": list(map(str, upper)),
        "limits": {"max_boxes": max_boxes, "max_tree_depth": max_tree_depth},
        "initial_score": best,
        "root_upper_bound": root_bound,
        "boxes_generated": 1,
        "boxes_split": 0,
        "terminal_boxes": 0,
        "max_terminal_upper_bound": (0, 0),
        "max_tree_depth": 0,
        "max_frontier_size": 1,
        "midpoints_tested": 0,
        "witness_improvements": 0,
    }
    trace = hashlib.sha256()

    def record(action, index, bound):
        # The binary path index identifies the box (root 1, children 2*i, 2*i+1).
        trace.update(f"{action} {index} {bound[0]} {bound[1]} {best[0]} {best[1]}\n"
                     .encode("ascii"))

    def prune(index, bound):
        stats["terminal_boxes"] += 1
        stats["max_terminal_upper_bound"] = max(stats["max_terminal_upper_bound"], bound)
        record("terminal", index, bound)

    # Largest lexicographic bound first, then FIFO (left child inserted first).
    frontier = [(-root_bound[0], -root_bound[1], 1, 1, 0, lower, upper, candidates)]
    while frontier:
        neg_primary, neg_total, _, index, level, lo, hi, candidates = heapq.heappop(frontier)
        bound = (-neg_primary, -neg_total)
        if bound <= best:
            prune(index, bound)
            continue

        centre2 = tuple(a + b for a, b in zip(lo, hi))
        ids = depth.covered_ids(candidates, radius, centre2)
        sampled = score(ids, clique_ids)
        stats["midpoints_tested"] += 1
        if sampled > best:
            best_centre2, best_ids, best = centre2, ids, sampled
            stats["witness_improvements"] += 1
        if bound <= best:
            prune(index, bound)
            continue
        if level >= max_tree_depth or stats["boxes_generated"] + 2 > max_boxes:
            raise ArithmeticError(f"search limit reached with upper bound {bound} > witnessed {best}")

        # Longest axis, floor midpoint, both children closed. Counting the
        # intersecting balls bounds each coordinate of the score separately.
        children = depth.split_box(lo, hi)
        stats["boxes_split"] += 1
        stats["max_tree_depth"] = max(stats["max_tree_depth"], level + 1)
        record("split", index, bound)
        for side, (child_lo, child_hi) in enumerate(children):
            retained = depth.box_candidates(candidates, radius_squared, child_lo, child_hi)
            child_bound = score([row[0] for row in retained], clique_ids)
            child = 2*index + side
            stats["boxes_generated"] += 1
            if child_bound <= best:
                prune(child, child_bound)
            else:
                heapq.heappush(frontier, (-child_bound[0], -child_bound[1],
                                          stats["boxes_generated"], child, level + 1,
                                          child_lo, child_hi, retained))
        stats["max_frontier_size"] = max(stats["max_frontier_size"], len(frontier))

    if (stats["terminal_boxes"] != stats["boxes_split"] + 1
            or stats["boxes_generated"] != stats["terminal_boxes"] + stats["boxes_split"]
            or stats["max_terminal_upper_bound"] > best
            or best[0] <= 0
            or depth.covered_ids(points, radius, best_centre2) != best_ids):
        raise ArithmeticError("inconsistent completed refit search")
    stats["unsettled_boxes"] = 0
    stats["trace_sha256"] = trace.hexdigest()
    return best_centre2, best_ids, stats


def certify_refit(points, radius, step, clique_ids, seed2, **limits):
    """Require a contracted witness and a matching full expanded upper bound."""
    require(type(step) is int and 0 < step <= radius, "invalid radius margin")
    points, clique_ids = tuple(points), tuple(clique_ids)
    members = frozenset(clique_ids)
    centre2, ids, nominal = maximum_score(points, radius, clique_ids, seed2, **limits)
    best = score(ids, members)
    inner = depth.covered_ids(points, radius - step, centre2)
    contracted = None
    if inner != ids:
        # A first optimal nominal witness can be tight even when another
        # optimal witness has slack. Verify the optimum, not the tie-break.
        centre2, inner, contracted = maximum_score(
            points, radius - step, clique_ids, centre2, **limits
        )
    if score(inner, members) != best:
        raise ValueError("refit score drops at r - delta")
    ids = depth.covered_ids(points, radius, centre2)
    if ids != inner:
        raise ArithmeticError("contracted witness labels disagree at r")
    if depth.covered_ids(points, radius + step, centre2) != ids:
        raise ValueError("refit score increases at r + delta at the witness")
    _, outer, expanded = maximum_score(points, radius + step, clique_ids, centre2, **limits)
    if score(outer, members) != best:
        raise ValueError("refit score increases at r + delta")
    return centre2, ids, best, {"nominal": nominal, "contracted": contracted, "expanded": expanded}


def case_ids(rows, source):
    require(type(rows) is list and rows and all(type(row) is dict for row in rows),
            f"expected nonempty {source} case array")
    ids = [row["id"] for row in rows]
    require(all(type(case) is str and re.fullmatch(r"[a-z0-9][a-z0-9-]*", case)
                for case in ids) and len(ids) == len(set(ids)),
            f"expected distinct {source} case ids")
    return ids


def labelled_subset(ids, labels):
    return (type(ids) is list and all(type(label) is int for label in ids)
            and ids == sorted(set(ids)) and set(ids) <= labels)


def check_case(registration, row, **limits):
    base_scale, base_points, base_radius, _ = depth.scale_registration(registration)
    n = len(base_points)
    require(row["data_sha256"] == registration.sha256
            and type(row["n"]) is int and row["n"] == n
            and row["radius"] == str(registration.radius), "case metadata mismatch")
    size = row["clique_size"]
    require(type(size) is int and 1 <= size <= n, "invalid clique size")
    maxima = row["maxima"]
    require(type(maxima) is list and maxima and
            type(row["number_of_maxima"]) is int and row["number_of_maxima"] == len(maxima),
            "maximum-clique list/count mismatch")
    # Include the clique size for exact mean seeds and the delta denominator
    # for exact endpoints, even if neither divides the depth input scale.
    scale = lcm(base_scale, DELTA.denominator) * size
    factor = scale // base_scale
    points = tuple((label, x*factor, y*factor, z*factor) for label, x, y, z in base_points)
    radius = base_radius * factor
    step = DELTA.numerator * (scale // DELTA.denominator)
    require(radius >= step, "diagnostic tolerance is less than delta")
    point_by_id = {label: (x, y, z) for label, x, y, z in points}
    pairs_limit = (2 * radius)**2
    seeds = {}
    histogram = Counter()
    for entry in maxima:
        ids = entry["ids"]
        require(labelled_subset(ids, point_by_id.keys()) and len(ids) == size,
                "invalid clique labels")
        key = tuple(ids)
        require(key not in seeds, "duplicate labelled maximum clique")
        coords = [point_by_id[label] for label in ids]
        require(all(sum((x-y)**2 for x, y in zip(a, b)) <= pairs_limit
                    for a, b in combinations(coords, 2)), "listed labels are not a clique")
        mean = tuple(sum(axis) // size for axis in zip(*coords))
        require(entry["mean_translation"] == [str(Fraction(x, scale)) for x in mean],
                "reported mean does not match clique labels")
        seed2 = tuple(2*x for x in mean)
        hit = entry["covered_ids"]
        require(labelled_subset(hit, point_by_id.keys())
                and tuple(hit) == depth.covered_ids(points, radius, seed2),
                "invalid reported mean coverage labels")
        seeds[key] = seed2
        histogram[len(hit)] += 1

    reported_histogram = row["histogram"]
    require(type(row["min_mean_count"]) is int and row["min_mean_count"] == min(histogram)
            and type(row["max_mean_count"]) is int and row["max_mean_count"] == max(histogram)
            and type(reported_histogram) is list
            and all(type(pair) is list and all(type(v) is int for v in pair)
                    for pair in reported_histogram)
            and reported_histogram == [list(pair) for pair in sorted(histogram.items())],
            "invalid mean-coverage histogram or extrema")

    fitted = []
    for index, (ids, seed2) in enumerate(seeds.items(), 1):
        try:
            centre2, hit, (primary, total), stats = certify_refit(
                points, radius, step, ids, seed2, **limits
            )
        except (ValueError, ArithmeticError) as exc:
            raise ValueError(f"maximum {index}: {exc}") from exc
        fitted.append({
            "ids": list(ids),
            "witness": [str(Fraction(x, 2*scale)) for x in centre2],
            "covered_ids": list(hit),
            "clique_count": primary,
            "total_count": total,
            "search_stats": {"scale_denominator": str(scale), **stats},
        })
    return {
        **{key: row[key] for key in ("id", "n", "data_sha256", "radius",
                                    "clique_size", "number_of_maxima")},
        "maxima": fitted,
    }


def run(input_dir, means_json, **limits):
    manifest_raw = (input_dir / "manifest.json").read_bytes()
    means_raw = means_json.read_bytes()
    manifest, report = map(depth._decode, (manifest_raw, means_raw))
    manifest_ids = case_ids(manifest, "manifest")
    manifest_hash = sha256(manifest_raw)
    require(type(report) is dict and report["manifest_sha256"] == manifest_hash
            and report["delta"] == str(DELTA), "means report manifest hash or delta mismatch")
    for key in ("script_sha256", "clique_script_sha256", "clique_report_sha256"):
        require(type(report[key]) is str and re.fullmatch(r"[0-9a-f]{64}", report[key]),
                f"invalid means report {key}")
    rows = report["cases"]
    ids = case_ids(rows, "means report")
    require(set(ids) == set(manifest_ids), "means report cases do not match manifest")
    cases = []
    for case, row in zip(ids, rows):
        try:
            registration = depth.load_registration(input_dir / f"{case}.json")
            cases.append(check_case(registration, row, **limits))
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {
        "delta": str(DELTA),
        "manifest_sha256": manifest_hash,
        "script_sha256": sha256(Path(__file__).read_bytes()),
        "means_report_sha256": sha256(means_raw),
        "depth_script_sha256": sha256(Path(depth.__file__).read_bytes()),
        "cases": cases,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("means_json", type=Path)
    parser.add_argument("--max-boxes", type=int, default=MAX_BOXES)
    parser.add_argument("--max-tree-depth", type=int, default=MAX_TREE_DEPTH)
    args = parser.parse_args(argv)
    try:
        report = run(args.input_dir, args.means_json, max_boxes=args.max_boxes,
                     max_tree_depth=args.max_tree_depth)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
