#!/usr/bin/env python3
"""Reproduce the exact labelled triple and overlapping localization counts.

Usage: python3 -B localization.py INPUT_DIR results/depth.json

The reported depth witness is checked; the depth upper bound is not replayed.
"""

import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import lcm
from operator import itemgetter
from pathlib import Path
import json
import re

import depth


DELTA = Fraction(1, 10**8)


def digest(raw):
    return sha256(raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scale_with_delta(registration):
    scale, points, radius, supplied = depth.scale_registration(registration)
    denominator = lcm(scale, DELTA.denominator)
    factor = denominator // scale
    if factor != 1:
        points = tuple((label, x*factor, y*factor, z*factor) for label, x, y, z in points)
        radius *= factor
        supplied = tuple(x*factor for x in supplied)
    step = DELTA.numerator * (denominator // DELTA.denominator)
    return denominator, points, radius, supplied, step


def forward_graph(points, radius):
    """Expanded-radius graph in x-sweep order, with squared edge lengths."""
    ordered = sorted(points, key=itemgetter(1))
    diameter = 2 * radius
    limit = diameter**2
    graph = [{} for _ in ordered]
    for i, (_, x, y, z) in enumerate(ordered):
        for j in range(i + 1, len(ordered)):
            _, u, v, w = ordered[j]
            dx = u - x
            if dx > diameter:
                break
            dy, dz = v - y, w - z
            if abs(dy) <= diameter and abs(dz) <= diameter:
                squared = dx*dx + dy*dy + dz*dz
                if squared <= limit:
                    graph[i][j] = squared
    return graph


def min_radius2_terms(a, b, c):
    """Least enclosing radius squared as (numerator, denominator)."""
    a, b, c = sorted((a, b, c))
    if c >= a + b:
        # A longest side is a diameter (also covers all degenerate triples).
        return c, 4
    # Acute triangle: circumradius squared, with denominator 16 times area².
    return a*b*c, 4*a*b - (a + b - c)**2


def triple_counts(points, radius, step):
    require(radius >= step >= 0, "negative radius or radius step")
    small, nominal, large = ((radius + offset)**2 for offset in (-step, 0, step))
    edge_limit = 4 * nominal
    graph = forward_graph(points, radius + step)
    edges = triangles = qminus = qnominal = qplus = 0
    for adjacent in graph:
        for j, a in adjacent.items():
            edges += a <= edge_limit
            second = graph[j]
            for k in adjacent.keys() & second.keys():
                b, c = adjacent[k], second[k]
                triangles += max(a, b, c) <= edge_limit
                num, den = min_radius2_terms(a, b, c)
                qplus += num <= large*den
                qnominal += num <= nominal*den
                qminus += num <= small*den
    return dict(edges=edges, triangles=triangles, Q3_minus=qminus, Q3=qnominal, Q3_plus=qplus)


def window_tree(points, radius):
    """Canonical leaf label sets and the two minimum gaps in scaled units."""
    require(radius >= 0, "negative window radius")
    gaps = [None, None]

    def split(rows, axis):
        if axis == 4:
            return tuple(sorted(label for label, *_ in rows))
        ordered = sorted(rows, key=itemgetter(axis))
        values = [row[axis] for row in ordered]
        start, children = 0, []
        while start < len(values):
            anchor = values[start]
            ends = []
            for k, width in enumerate((2*radius, 4*radius)):
                threshold = anchor + width
                end = bisect_right(values, threshold, lo=start)
                # Both neighbors, when present, belong to the active suffix.
                gap = threshold - values[end - 1]
                if end < len(values):
                    gap = min(gap, values[end] - threshold)
                gaps[k] = gap if gaps[k] is None else min(gap, gaps[k])
                ends.append(end)
            children.append(split(ordered[start:ends[1]], axis + 1))
            start = ends[0]
        return tuple(children)

    tree = split(points, 1)
    return tree, tuple(gaps)


def leaf_counts(points, radius, scale, witness):
    tree, gaps = window_tree(points, radius)
    leaves = [leaf for x in tree for y in x for leaf in y]
    sizes = [len(leaf) for leaf in leaves]
    multiplicities = Counter(label for leaf in leaves for label in leaf)
    maximum = max(multiplicities.values(), default=0)
    require(multiplicities.keys() == {row[0] for row in points} and maximum <= 8,
            "inconsistent leaf label coverage or multiplicity")
    witness = set(witness)
    joint = sum(witness.issubset(leaf) for leaf in leaves)
    require(not witness or joint > 0, "reported joint witness is missing from the leaves")
    return {
        "leaves": len(leaves),
        "total_leaf_records": sum(sizes),
        "max_size": max(sizes, default=0),
        "H": sum(size**3 for size in sizes),
        "N_cubed": len(points)**3,
        "max_label_multiplicity": maximum,
        "leaves_containing_reported_joint_witness": joint,
        "min_threshold_gap": {key: None if gap is None else str(Fraction(gap, scale))
                              for key, gap in zip(("2r", "4r"), gaps)},
        "ordered_tree_sha256": digest(json.dumps(tree, separators=(",", ":")).encode("ascii")),
    }


def match(row, field, expected):
    actual = row[field]
    require(type(actual) is type(expected) and actual == expected
            and (type(actual) is not list
                 or all(type(a) is type(b) for a, b in zip(actual, expected))),
            f"{field}: depth report mismatch")


def case_counts(path, meta, row):
    registration = depth.load_registration(path)
    match(row, "data_sha256", registration.sha256)
    match(row, "n", len(registration.votes))
    match(row, "radius", str(registration.radius))
    require(depth._fraction(meta["voxelSize"]) == registration.radius
            and depth._fraction(meta["epsilon"]) == 2*registration.radius,
            "manifest radius metadata mismatch")
    scale, points, radius, supplied, step = scale_with_delta(registration)
    supplied_ids = depth.covered_ids(points, radius, tuple(2*x for x in supplied))
    require(supplied_ids == registration.reference_ids, "reference label mismatch")
    match(row, "reference_ids_match", True)
    match(row, "supplied_translation", list(map(str, registration.supplied)))
    match(row, "supplied_covered_ids", list(supplied_ids))
    match(row, "supplied_count", len(supplied_ids))
    centre = row["witness_translation"]
    require(type(centre) is list and len(centre) == 3 and all(type(x) is str for x in centre),
            "expected three rational witness coordinates")
    centre2 = tuple(2*scale*Fraction(x) for x in centre)
    require(all(x.denominator == 1 for x in centre2), "depth witness off the doubled grid")
    witness = depth.covered_ids(points, radius, tuple(x.numerator for x in centre2))
    require(witness and len(witness) >= len(supplied_ids), "insufficient depth witness")
    match(row, "witness_covered_ids", list(witness))
    match(row, "maximum_depth", len(witness))
    return {
        **{key: row[key] for key in ("id", "n", "data_sha256", "radius", "maximum_depth")},
        **triple_counts(points, radius, step),
        **leaf_counts(points, radius, scale, witness),
    }


def run(input_dir, depth_path):
    manifest_raw = (input_dir / "manifest.json").read_bytes()
    report_raw = depth_path.read_bytes()
    manifest, report = map(depth._decode, (manifest_raw, report_raw))
    manifest_hash = digest(manifest_raw)
    depth_script_hash = digest(Path(depth.__file__).read_bytes())
    match(report, "script_sha256", depth_script_hash)
    match(report, "manifest_sha256", manifest_hash)
    require(type(manifest) is list and manifest, "expected a nonempty manifest list")
    ids = [row["id"] for row in manifest]
    require(all(type(case) is str and re.fullmatch(r"[a-z0-9][a-z0-9-]*", case)
                for case in ids) and len(ids) == len(set(ids)), "invalid manifest case ids")
    rows = report["cases"]
    require(type(rows) is list and [row["id"] for row in rows] == ids,
            "depth report case ids or order do not match manifest")
    cases = []
    for case, meta, row in zip(ids, manifest, rows):
        try:
            cases.append(case_counts(input_dir / f"{case}.json", meta, row))
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    return {
        "script_sha256": digest(Path(__file__).read_bytes()),
        "depth_script_sha256": depth_script_hash,
        "depth_report_sha256": digest(report_raw),
        "manifest_sha256": manifest_hash,
        "delta": str(DELTA),
        "cases": cases,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("depth_report", type=Path)
    args = parser.parse_args(argv)
    try:
        result = run(args.input_dir, args.depth_report)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
