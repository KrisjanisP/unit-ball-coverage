#!/usr/bin/env python3
"""Independently certify the seven fixed-pose registration benchmark cases.

Usage: python3 -B verify.py INPUT_DIR DEPTH_JSON CLIQUE_JSON
"""

import argparse
import hashlib
import json
import math
import sys
from collections import deque
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from itertools import combinations
from pathlib import Path


CASES = (
    "studyroom", "hotel", "loop-closure", "gazebo", "forest", "low-overlap", "resso"
)
BOX_LIMIT = 1_000_001
LEVEL_LIMIT = 256


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON object key")
        result[key] = value
    return result


def reject_constant(_):
    raise ValueError("nonfinite JSON number")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def load_json(path):
    raw = path.read_bytes()
    value = json.loads(raw, parse_float=Decimal, parse_constant=reject_constant,
                       object_pairs_hook=unique_object)
    return value, digest(raw)


def array(value):
    require(type(value) is list, "expected a JSON array")
    return value


def exact_number(value):
    require(type(value) in (int, Decimal), "expected an exact JSON number")
    return Fraction(value)


def reported_number(value):
    require(type(value) is str, "expected a rational string")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational string") from exc


def vector(value, length, parse=exact_number):
    require(len(array(value)) == length, f"expected a {length}-entry vector")
    return tuple(map(parse, value))


def label_list(value, n, field):
    require(all(type(i) is int and 0 <= i < n for i in array(value)),
            f"{field}: invalid proposal label")
    require(len(set(value)) == len(value), f"{field}: repeated proposal label")
    return value


def match(row, field, expected):
    require(type(row[field]) is type(expected) and row[field] == expected,
            f"{field}: mismatch")


@dataclass(frozen=True)
class Registration:
    points: tuple  # integer triples in units of 1/scale, indexed by proposal id
    scale: int
    radius: int
    supplied: tuple  # rational translation in original units
    reference_ids: tuple
    sha256: str


def registration(path, manifest_row):
    data, sha256 = load_json(path)
    references = [row for row in array(data["sets"]) if row["id"] == "reference"]
    require(len(references) == 1, "expected exactly one reference set")
    reference = references[0]
    pose = vector(reference["pose"], 16)
    require(pose[12:] == (0, 0, 0, 1), "expected an affine row-major reference pose")
    rows = (pose[0:4], pose[4:8], pose[8:12])
    supplied = tuple(row[3] for row in rows)

    radius = exact_number(data["evidence"]["diagnosticTolerance"])
    require(radius > 0, "diagnosticTolerance must be positive")
    require(exact_number(manifest_row["epsilon"]) == 2 * radius,
            "manifest epsilon must be twice diagnosticTolerance")
    require(exact_number(manifest_row["voxelSize"]) == radius,
            "manifest voxelSize must equal diagnosticTolerance")

    proposals = array(data["proposals"])
    require(proposals, "no proposals")
    votes = []
    scale = radius.denominator
    for index, row in enumerate(proposals):
        require(type(row["id"]) is int and row["id"] == index,
                f"proposal id does not match index {index}")
        source = vector(row["source"], 3)
        target = vector(row["target"], 3)
        vote = tuple(t - sum(a * x for a, x in zip(pose_row[:3], source))
                     for t, pose_row in zip(target, rows))
        votes.append(vote)
        scale = math.lcm(scale, *(x.denominator for x in vote))

    def integer(value):
        return value.numerator * (scale // value.denominator)

    points = tuple(tuple(map(integer, vote)) for vote in votes)
    ids = label_list(reference["indices"], len(points), "reference indices")
    return Registration(points, scale, integer(radius), supplied, tuple(sorted(ids)), sha256)


def covered_ids(instance, centre):
    """Compare squared distances after clearing the centre's denominators."""
    scaled = tuple(x * instance.scale for x in centre)
    k = math.lcm(*(x.denominator for x in scaled))
    a, b, c = (x.numerator * (k // x.denominator) for x in scaled)
    limit = (k * instance.radius) ** 2
    return [i for i, (x, y, z) in enumerate(instance.points)
            if (k*x-a)**2 + (k*y-b)**2 + (k*z-c)**2 <= limit]


def box_candidates(points, low, high, limit):
    """Exact squared distance to a closed interval box is the sum of gaps²."""
    a, b, c = low
    d, e, f = high
    kept = []
    for point in points:
        x, y, z = point
        dx = a-x if x < a else x-d if x > d else 0
        dy = b-y if y < b else y-e if y > e else 0
        dz = c-z if z < c else z-f if z > f else 0
        if dx*dx + dy*dy + dz*dz <= limit:
            kept.append(point)
    return kept


def certify_depth_bound(instance, bound):
    """Build a fresh exhaustive DFS cover; no solver trace is needed."""
    # Clamping any real centre to the coordinate ranges cannot increase its
    # distance to any vote. Give each initial coordinate LEVEL_LIMIT extra
    # bits, so every midpoint down to that depth can be represented exactly.
    points = [tuple(x << LEVEL_LIMIT for x in p) for p in instance.points]
    low = tuple(map(min, zip(*points)))
    high = tuple(map(max, zip(*points)))
    limit = (instance.radius << LEVEL_LIMIT) ** 2
    stack = [(low, high, 0, points)]
    boxes = 1
    leaves = deepest = terminal_bound = 0
    while stack:
        low, high, level, parent_candidates = stack.pop()
        deepest = max(deepest, level)
        # A vote excluded at the parent cannot intersect a child.
        candidates = box_candidates(parent_candidates, low, high, limit)
        if len(candidates) <= bound:
            leaves += 1
            terminal_bound = max(terminal_bound, len(candidates))
            continue
        require(level < LEVEL_LIMIT and boxes + 2 <= BOX_LIMIT,
                "depth DFS limit reached with an unproved bound")
        axis = max(range(3), key=lambda j: high[j] - low[j])
        a, b = low[axis], high[axis]
        mid, rem = divmod(a + b, 2)
        require(not rem and a < mid < b, "depth DFS exhausted exact subdivision")
        left_high = high[:axis] + (mid,) + high[axis+1:]
        right_low = low[:axis] + (mid,) + low[axis+1:]
        # Both child boxes include the entire splitting plane. Process left first.
        stack.append((right_low, high, level + 1, candidates))
        stack.append((low, left_high, level + 1, candidates))
        boxes += 2
    return {"boxes": boxes, "leaves": leaves, "max_level": deepest,
            "max_terminal_upper_bound": terminal_bound}


def verify_depth(instance, report):
    supplied = covered_ids(instance, instance.supplied)
    require(tuple(supplied) == instance.reference_ids, "stored reference indices mismatch")
    require(vector(report["supplied_translation"], 3, reported_number) == instance.supplied,
            "supplied translation differs from reference pose")
    match(report, "supplied_count", len(supplied))
    match(report, "reference_ids_match", True)
    n = len(instance.points)
    require(label_list(report["supplied_covered_ids"], n, "supplied labels") == supplied,
            "supplied label list mismatch")

    centre = vector(report["witness_translation"], 3, reported_number)
    ids = covered_ids(instance, centre)
    require(ids and len(ids) >= len(supplied), "insufficient depth witness")
    require(label_list(report["witness_covered_ids"], n, "depth witness labels") == ids,
            "depth witness label list mismatch")
    match(report, "maximum_depth", len(ids))

    # Check the solver's headline bound claims. Do not rely on its trace,
    # subdivision scheme or replay statistics for the independent certificate.
    summary = report["upper_bound_replay"]
    match(summary, "initial_depth", len(supplied))
    match(summary, "unsettled_boxes", 0)
    match(summary, "max_terminal_upper_bound", len(ids))
    return certify_depth_bound(instance, len(ids))


def distance_graph(instance):
    """Sweep by y; an edge cannot skip a gap in y greater than the diameter."""
    points = instance.points
    graph = [set() for _ in points]
    order = sorted(range(len(points)), key=lambda i: (points[i][1], i))
    width = 2 * instance.radius
    limit = width * width
    first = 0
    for last, i in enumerate(order):
        x, y, z = points[i]
        while y - points[order[first]][1] > width:
            first += 1
        for before in range(first, last):
            j = order[before]
            u, v, w = points[j]
            dx, dz = x - u, z - w
            if abs(dx) <= width and abs(dz) <= width:
                dy = y - v
                if dx*dx + dy*dy + dz*dz <= limit:
                    graph[i].add(j)
                    graph[j].add(i)
    return graph


def check_peeling(graph, core, k):
    """Remove only vertices outside the claimed core of current degree < k."""
    active = set(range(len(graph)))
    degree = [len(neighbors) for neighbors in graph]
    queue = deque(i for i, d in enumerate(degree) if d < k and i not in core)
    while queue:
        i = queue.popleft()
        active.remove(i)
        for j in graph[i] & active:
            degree[j] -= 1
            if degree[j] == k - 1 and j not in core:
                queue.append(j)
    require(active == core, "could not peel all vertices outside the claimed core")


def verify_clique_bound(graph, size, evidence):
    require(type(evidence) is dict and set(evidence) == {"bound", "core_degree", "core_ids", "proof"},
            "invalid clique upper bound evidence fields")
    match(evidence, "bound", size)
    k = evidence["core_degree"]
    require(type(k) is int and 0 <= k <= size, "invalid core degree")
    core = set(label_list(evidence["core_ids"], len(graph), "core ids"))
    # A clique of more than size vertices cannot lose its first vertex in
    # these deletions: it still has at least size >= k active neighbors.
    check_peeling(graph, core, k)

    stack = [(core.copy(), 0, evidence["proof"])]
    nodes = branches = colors = 0
    while stack:
        remaining, selected, proof = stack.pop()
        nodes += 1
        require(selected <= size, "clique proof branch exceeds bound")
        if proof is None:
            require(selected + len(remaining) <= size, "invalid clique cardinality leaf")
            continue
        require(type(proof) is dict and set(proof) == {"branches", "colors"},
                "invalid clique proof node fields")
        for branch in array(proof["branches"]):
            require(len(array(branch)) == 2, "invalid clique proof branch")
            i, child = branch
            require(type(i) is int and i in remaining, "unavailable clique proof branch label")
            # Cliques containing i go to child; those without i remain here.
            remaining.remove(i)
            stack.append((remaining & graph[i], selected + 1, child))
            branches += 1

        classes = array(proof["colors"])
        for color in classes:
            require(len(array(color)) >= 2, "invalid nonsingleton clique color class")
            seen = set()
            for i in color:
                require(type(i) is int and i in remaining,
                        "unavailable or repeated clique color label")
                require(not (graph[i] & seen), "clique color class contains an edge")
                remaining.remove(i)
                seen.add(i)
        # Each absent label is a singleton, not an omitted branch.
        require(selected + len(classes) + len(remaining) <= size,
                "clique coloring does not prove the claimed bound")
        colors += len(classes)
    return {"core_size": len(core), "core_degree": k, "nodes": nodes,
            "branches": branches, "explicit_colors": colors}


def verify_clique(instance, report):
    graph = distance_graph(instance)
    match(report, "edges", sum(map(len, graph)) // 2)
    ids = label_list(report["ids"], len(graph), "clique witness labels")
    require(ids and all(j in graph[i] for i, j in combinations(ids, 2)),
            "empty clique witness or clique witness contains a nonedge")
    match(report, "clique_size", len(ids))
    divisor = instance.scale * len(ids)
    totals = map(sum, zip(*(instance.points[i] for i in ids)))
    centre = tuple(Fraction(t, divisor) for t in totals)
    require(vector(report["mean_translation"], 3, reported_number) == centre,
            "clique mean translation mismatch")
    match(report, "mean_count", len(covered_ids(instance, centre)))
    return verify_clique_bound(graph, len(ids), report["upper_bound_evidence"])


def verify(input_dir, depth_path, clique_path):
    manifest, manifest_sha = load_json(input_dir / "manifest.json")
    require(tuple(row["id"] for row in array(manifest)) == CASES,
            "manifest case ids or order mismatch")
    depth_report, depth_sha = load_json(depth_path)
    clique_rows, clique_sha = load_json(clique_path)
    depth_rows = depth_report["cases"]
    for rows in (depth_rows, clique_rows):
        require(tuple(row["id"] for row in array(rows)) == CASES,
                "report case ids or order do not match manifest")
    scripts = {name: digest(Path(__file__).with_name(name).read_bytes())
               for name in ("depth.py", "clique.py", "verify.py")}
    match(depth_report, "script_sha256", scripts["depth.py"])
    match(depth_report, "manifest_sha256", manifest_sha)

    results = []
    for case, meta, depth, clique in zip(CASES, manifest, depth_rows, clique_rows):
        try:
            instance = registration(input_dir / f"{case}.json", meta)
            radius = Fraction(instance.radius, instance.scale)
            for report in (depth, clique):
                match(report, "data_sha256", instance.sha256)
                match(report, "n", len(instance.points))
                require(reported_number(report["radius"]) == radius, "report radius mismatch")
            cover = verify_depth(instance, depth)
            proof = verify_clique(instance, clique)
            require(clique["mean_count"] <= depth["maximum_depth"] <= clique["clique_size"],
                    "depth and clique counts are inconsistent")
            results.append({
                "id": case,
                "data_sha256": instance.sha256,
                "n": len(instance.points),
                "supplied_count": depth["supplied_count"],
                "maximum_depth": depth["maximum_depth"],
                "depth_certificate": cover,
                "edges": clique["edges"],
                "clique_size": clique["clique_size"],
                "mean_count": clique["mean_count"],
                "clique_certificate": proof,
            })
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {
        "status": "verified",
        "manifest_sha256": manifest_sha,
        "script_sha256": scripts,
        "report_sha256": {"depth": depth_sha, "clique": clique_sha},
        "cases": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("depth_json", type=Path)
    parser.add_argument("clique_json", type=Path)
    args = parser.parse_args()
    try:
        result = verify(args.input_dir, args.depth_json, args.clique_json)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        print(f"verification failed: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
