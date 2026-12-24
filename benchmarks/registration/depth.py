#!/usr/bin/env python3
"""Exact finite-data translation-depth experiment (stdlib only).

Import load_registration(path), scale_registration(registration), and
maximum_depth(points, radius, supplied) to replay the search. Coordinates
and radius passed to maximum_depth are integers in one common unit, but
its boxes bound *all real* translations, not just integer grid points.

The box upper bound counts all votes whose closed radius-r balls intersect
the box. Both children contain the splitting plane. A terminal box must
have upper bound at most the witnessed depth; exhausting any limit is an
error, not a certificate. In particular, subdivision with rational samples
is not a general decision procedure for tangency-only optima.
"""

import argparse
import hashlib
import heapq
import json
import math
import re
import sys
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple


EXTRA_BITS = 24
MAX_BOXES = 1_000_001
MAX_TREE_DEPTH = 256


class Registration(NamedTuple):
    votes: tuple  # (label, x, y, z), with rational coordinates
    radius: Fraction
    supplied: tuple
    reference_ids: tuple
    sha256: str


def _reject_constant(token):
    raise ValueError(f"non-JSON number: {token}")


def _distinct_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key}")
        obj[key] = value
    return obj


def _decode(raw):
    return json.loads(
        raw,
        parse_float=Decimal,
        parse_constant=_reject_constant,
        object_pairs_hook=_distinct_object,
    )


def _fraction(value):
    if type(value) not in (int, Decimal):
        raise ValueError("expected an exact JSON number")
    return Fraction(value)


def _vector(values, length):
    if not isinstance(values, list) or len(values) != length:
        raise ValueError(f"expected a {length}-entry vector")
    return tuple(map(_fraction, values))


def load_registration(path):
    """Read one case using the given pose coefficients, without re-fitting A."""
    raw = Path(path).read_bytes()
    data = _decode(raw)
    references = [row for row in data["sets"] if row["id"] == "reference"]
    if len(references) != 1:
        raise ValueError("expected exactly one reference set")
    reference = references[0]
    pose = _vector(reference["pose"], 16)
    supplied = (pose[3], pose[7], pose[11])
    radius = _fraction(data["evidence"]["diagnosticTolerance"])
    if radius < 0:
        raise ValueError("negative diagnostic tolerance")
    votes = []
    labels = set()
    for proposal in data["proposals"]:
        label = proposal["id"]
        if type(label) is not int or label in labels:
            raise ValueError(f"expected a distinct integer proposal id, got {label!r}")
        labels.add(label)
        source = _vector(proposal["source"], 3)
        target = _vector(proposal["target"], 3)
        vote = tuple(
            target[i] - sum(pose[4 * i + j] * source[j] for j in range(3))
            for i in range(3)
        )
        votes.append((label, *vote))
    if not votes:
        raise ValueError("no proposals")
    ids = reference["indices"]
    if (
        not isinstance(ids, list)
        or any(type(label) is not int for label in ids)
        or len(set(ids)) != len(ids)
        or not set(ids) <= labels
    ):
        raise ValueError("expected distinct reference indices naming proposal ids")
    return Registration(
        tuple(votes), radius, supplied, tuple(sorted(ids)), hashlib.sha256(raw).hexdigest()
    )


def scale_registration(registration, extra_bits=EXTRA_BITS):
    """Return (denominator, labelled integer points, integer r, integer t)."""
    if type(extra_bits) is not int or extra_bits < 0:
        raise ValueError("extra_bits must be a nonnegative integer")
    values = (registration.radius, *registration.supplied)
    scale = math.lcm(*(x.denominator for x in values))
    for _, *coords in registration.votes:
        scale = math.lcm(scale, *(x.denominator for x in coords))
    scale <<= extra_bits

    def integer(value):
        return value.numerator * (scale // value.denominator)

    return (
        scale,
        tuple((label, integer(x), integer(y), integer(z))
              for label, x, y, z in registration.votes),
        integer(registration.radius),
        tuple(map(integer, registration.supplied)),
    )


def covered_ids(points, radius, centre2):
    """Sorted labels in the closed ball at centre2 / 2 in scaled units."""
    cx, cy, cz = centre2
    limit = (2 * radius) ** 2
    return tuple(sorted(
        label for label, x, y, z in points
        if (2*x - cx)**2 + (2*y - cy)**2 + (2*z - cz)**2 <= limit
    ))


def box_candidates(points, radius_squared, lower, upper):
    """Retain exactly those candidate rows at distance <= r from the box."""
    lx, ly, lz = lower
    ux, uy, uz = upper
    kept = []
    for row in points:
        _, x, y, z = row
        dx = lx - x if x < lx else x - ux if x > ux else 0
        dy = ly - y if y < ly else y - uy if y > uy else 0
        dz = lz - z if z < lz else z - uz if z > uz else 0
        if dx*dx + dy*dy + dz*dz <= radius_squared:
            kept.append(row)
    return kept


def split_box(lower, upper):
    """Split the longest axis (x/y/z tie order), left child first."""
    widths = [hi - lo for lo, hi in zip(lower, upper)]
    axis = widths.index(max(widths))
    if widths[axis] < 2:
        raise ArithmeticError("integer grid exhausted at an unsettled box")
    midpoint = (lower[axis] + upper[axis]) // 2
    left_upper = upper[:axis] + (midpoint,) + upper[axis + 1:]
    right_lower = lower[:axis] + (midpoint,) + lower[axis + 1:]
    return (lower, left_upper), (right_lower, upper)


def maximum_depth(points, radius, supplied, *, max_boxes=MAX_BOXES,
                  max_tree_depth=MAX_TREE_DEPTH):
    """Return (twice centre, covered labels, deterministic replay summary).

    Input points are nonempty (int label, int x, int y, int z) rows with
    distinct labels, radius is a nonnegative integer, and supplied is an
    integer triple. The caller chooses the integer scaling.
    """
    points = tuple(points)
    if (
        not points
        or any(len(row) != 4 or any(type(x) is not int for x in row) for row in points)
        or len({row[0] for row in points}) != len(points)
        or type(radius) is not int
        or radius < 0
        or len(supplied) != 3
        or any(type(x) is not int for x in supplied)
        or max_boxes < 1
        or max_tree_depth < 0
    ):
        raise ValueError("invalid scaled search input or limits")

    radius_squared = radius * radius
    lower = tuple(min(row[i] for row in points) - radius for i in (1, 2, 3))
    upper = tuple(max(row[i] for row in points) + radius for i in (1, 2, 3))
    best_centre2 = tuple(2*x for x in supplied)
    best_ids = covered_ids(points, radius, best_centre2)
    summary = {
        "root_lower_scaled": list(map(str, lower)),
        "root_upper_scaled": list(map(str, upper)),
        "split_rule": "longest axis (ties x/y/z), floor midpoint, two closed children",
        "priority": "largest candidate count, then FIFO (left child inserted first)",
        "witness_rule": "seed supplied; test exact geometric midpoint when popped "
                        "with upper > best; retain first witness on count ties",
        "limits": {"max_boxes": max_boxes, "max_tree_depth": max_tree_depth},
        "initial_depth": len(best_ids),
        "boxes_generated": 1,
        "boxes_split": 0,
        "boxes_pruned_on_generation": 0,
        "boxes_pruned_on_pop": 0,
        "boxes_pruned_after_midpoint": 0,
        "max_generated_upper_bound": len(points),
        "max_split_upper_bound": 0,
        "max_terminal_upper_bound": 0,
        "max_tree_depth": 0,
        "max_frontier_size": 1,
        "midpoints_tested": 0,
        "witness_improvements": 0,
    }

    # Binary root-to-box index (root 1, children 2*i and 2*i+1) identifies
    # each processed box in the replay hash without storing its coordinates.
    trace = hashlib.sha256()

    def record(action, index, bound):
        trace.update(f"{action} {index} {bound} {len(best_ids)}\n".encode("ascii"))

    def prune(stage, index, bound):
        summary[f"boxes_pruned_{stage}"] += 1
        summary["max_terminal_upper_bound"] = max(summary["max_terminal_upper_bound"], bound)
        record(stage, index, bound)

    frontier = [(-len(points), 1, 1, 0, lower, upper, points)]
    while frontier:
        neg_bound, _, index, depth, lower, upper, candidates = heapq.heappop(frontier)
        bound = -neg_bound
        if bound <= len(best_ids):
            prune("on_pop", index, bound)
            continue

        # The doubled midpoint need not be even; no rounding is used here.
        centre2 = tuple(lo + hi for lo, hi in zip(lower, upper))
        ids = covered_ids(candidates, radius, centre2)
        summary["midpoints_tested"] += 1
        if len(ids) > len(best_ids):
            best_centre2, best_ids = centre2, ids
            summary["witness_improvements"] += 1
        if bound <= len(best_ids):
            prune("after_midpoint", index, bound)
            continue

        if depth >= max_tree_depth or summary["boxes_generated"] + 2 > max_boxes:
            raise ArithmeticError(
                f"search limit reached with upper bound {bound} > witnessed {len(best_ids)}"
            )
        children = split_box(lower, upper)
        summary["boxes_split"] += 1
        summary["max_split_upper_bound"] = max(summary["max_split_upper_bound"], bound)
        summary["max_tree_depth"] = max(summary["max_tree_depth"], depth + 1)
        record("split", index, bound)
        for side, (lo, hi) in enumerate(children):
            retained = box_candidates(candidates, radius_squared, lo, hi)
            child_bound = len(retained)
            child = 2*index + side
            summary["boxes_generated"] += 1
            if child_bound <= len(best_ids):
                prune("on_generation", child, child_bound)
            else:
                heapq.heappush(
                    frontier,
                    (-child_bound, summary["boxes_generated"], child, depth + 1, lo, hi, retained),
                )
        summary["max_frontier_size"] = max(summary["max_frontier_size"], len(frontier))

    terminal_count = sum(summary[f"boxes_pruned_{stage}"] for stage in
                         ("on_pop", "on_generation", "after_midpoint"))
    if (
        terminal_count != summary["boxes_split"] + 1
        or summary["boxes_generated"] != terminal_count + summary["boxes_split"]
        or summary["max_terminal_upper_bound"] > len(best_ids)
        or covered_ids(points, radius, best_centre2) != best_ids
    ):
        raise ArithmeticError("inconsistent completed search")
    summary["terminal_boxes"] = terminal_count
    summary["unsettled_boxes"] = 0
    summary["trace_encoding"] = "ASCII '<action> <binary path as base-10 int> <upper> <best>\\n'"
    summary["trace_sha256"] = trace.hexdigest()
    return best_centre2, best_ids, summary


def solve(path, *, max_boxes=MAX_BOXES, max_tree_depth=MAX_TREE_DEPTH):
    """Verify the supplied reference and return the exact depth report."""
    registration = load_registration(path)
    scale, points, radius, supplied = scale_registration(registration)
    supplied_ids = covered_ids(points, radius, tuple(2*x for x in supplied))
    if supplied_ids != registration.reference_ids:
        unexpected = sorted(set(supplied_ids) - set(registration.reference_ids))
        missing = sorted(set(registration.reference_ids) - set(supplied_ids))
        raise ValueError(f"reference label mismatch: unexpected={unexpected}, missing={missing}")
    centre2, ids, replay = maximum_depth(
        points, radius, supplied, max_boxes=max_boxes, max_tree_depth=max_tree_depth
    )
    replay["scale_denominator"] = str(scale)
    replay["extra_scale_bits"] = EXTRA_BITS
    return {
        "data_sha256": registration.sha256,
        "n": len(points),
        "radius": str(registration.radius),
        "supplied_translation": list(map(str, registration.supplied)),
        "supplied_count": len(supplied_ids),
        "reference_ids_match": True,
        "supplied_covered_ids": supplied_ids,
        "maximum_depth": len(ids),
        "witness_translation": [str(Fraction(x, 2*scale)) for x in centre2],
        "witness_covered_ids": ids,
        "upper_bound_replay": replay,
    }


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("--max-boxes", type=int, default=MAX_BOXES)
    parser.add_argument("--max-tree-depth", type=int, default=MAX_TREE_DEPTH)
    args = parser.parse_args(argv)
    manifest_path = args.input_dir / "manifest.json"
    try:
        raw = manifest_path.read_bytes()
        manifest = _decode(raw)
        if not isinstance(manifest, list) or not manifest:
            raise ValueError("expected a nonempty manifest list")
        case_ids = [case["id"] for case in manifest]
        if (
            any(not isinstance(case, str) or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", case)
                for case in case_ids)
            or len(set(case_ids)) != len(case_ids)
        ):
            raise ValueError("expected distinct manifest case ids")
    except (OSError, ValueError, TypeError, KeyError) as exc:
        parser.exit(1, f"{manifest_path}: {exc}\n")

    cases = []
    for case in case_ids:
        path = args.input_dir / f"{case}.json"
        try:
            result = solve(path, max_boxes=args.max_boxes, max_tree_depth=args.max_tree_depth)
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
            parser.exit(1, f"{path}: {exc}\n")
        cases.append({"id": case, **result})
    print(json.dumps({
        "command": (f"python3 -B depth.py INPUT_DIR --max-boxes {args.max_boxes} "
                    f"--max-tree-depth {args.max_tree_depth}"),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "manifest_sha256": hashlib.sha256(raw).hexdigest(),
        "cases": cases,
    }, indent=2))


if __name__ == "__main__":
    main()
