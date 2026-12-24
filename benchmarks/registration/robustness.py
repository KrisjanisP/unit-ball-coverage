#!/usr/bin/env python3
"""Replay the exact finite registration checks at a common vote-motion margin.

Run: python3 -B robustness.py INPUT_DIR DEPTH_JSON CLIQUE_JSON

The depth witness at tau-delta and the upper bound at tau+delta sandwich
the perturbed depth. Pairwise distances can change by at most 2*delta;
distances to the fixed supplied translation by at most delta; distances
to the mean of the same clique by at most 2*delta.
"""

import argparse
from dataclasses import replace
from fractions import Fraction
import hashlib
import json
from math import lcm
from pathlib import Path
import re

import clique
import depth


DELTAS = tuple(Fraction(1, 10**k) for k in (8, 9, 10))
ORTHOGONALITY_LIMIT = Fraction(1, 10**13)
SOURCE_NORM_LIMIT = 100


class UncertifiedMargin(ValueError):
    """The current common margin could not be certified."""


def compact(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def polar_checks(data):
    reference, = (s for s in data["sets"] if s["id"] == "reference")
    pose = depth._vector(reference["pose"], 16)
    a, b, c = (pose[i:i+3] for i in (0, 4, 8))
    det = (a[0]*(b[1]*c[2] - b[2]*c[1]) - a[1]*(b[0]*c[2] - b[2]*c[0])
           + a[2]*(b[0]*c[1] - b[1]*c[0]))
    columns = tuple(zip(a, b, c))
    defect2 = sum(
        (sum(x*y for x, y in zip(u, v)) - int(i == j))**2
        for i, u in enumerate(columns) for j, v in enumerate(columns)
    )
    max_source2 = max(sum(x*x for x in depth._vector(p["source"], 3))
                      for p in data["proposals"])
    clique.require(det > 0, "reference block has nonpositive determinant")
    clique.require(0 < defect2 < ORTHOGONALITY_LIMIT**2,
                   "reference block is outside the strict nonzero Frobenius defect bound")
    clique.require(max_source2 < SOURCE_NORM_LIMIT**2, "source norm bound failed")
    return {
        "det_a": str(det),
        "orthogonality_defect_frobenius_squared": str(defect2),
        "max_source_norm_squared": str(max_source2),
    }


def graph_sha256(labels, graph):
    digest = hashlib.sha256()
    for i, neighbors in enumerate(graph):
        for offset in clique.vertices(neighbors >> (i+1)):
            digest.update(f"{labels[i]} {labels[i+1+offset]}\n".encode("ascii"))
    return digest.hexdigest()


def check_case(path, depth_row, clique_row, delta):
    dataset = depth_row["id"]
    registration = depth.load_registration(path)
    # Replay the nominal depth proof, including its trace hash and the labels
    # at the reported rational witness. The clique proof is checked below.
    limits = depth_row["upper_bound_replay"]["limits"]
    expected = depth.solve(path, **limits)
    clique.require(compact(depth_row) == compact({"id": dataset, **expected})
                   and expected["data_sha256"] == registration.sha256,
                   "nominal depth report does not match replay")
    raw = path.read_bytes()
    clique.require(sha256(raw) == registration.sha256, "case bytes changed during replay")
    polar = polar_checks(depth._decode(raw))

    witness = tuple(map(Fraction, depth_row["witness_translation"]))
    mean = tuple(map(Fraction, clique_row["mean_translation"]))
    base_scale, base_points, _, _ = depth.scale_registration(registration)
    # LCM includes the actual witness, mean and delta, so even a denominator
    # that does not divide the nominal scale is represented without rounding.
    scale = lcm(base_scale, *(x.denominator for x in (*witness, *mean, delta)))
    factor = scale // base_scale
    points = tuple((label, x*factor, y*factor, z*factor) for label, x, y, z in base_points)

    def integer(x):
        scaled = x * scale
        clique.require(scaled.denominator == 1, "inexact scaled rational")
        return scaled.numerator

    radius = integer(registration.radius)
    step = integer(delta)
    rows = sorted(points)
    instance = clique.Instance(tuple(row[0] for row in rows),
                               tuple(row[1:] for row in rows),
                               scale, radius, registration.sha256)
    clique.verify(dataset, instance, clique_row)

    def check(condition, message):
        if not condition:
            raise UncertifiedMargin(message)

    check(radius > 2*step, "tau - 2*delta is not positive")

    def score(translation, slack):
        return depth.covered_ids(points, radius + slack,
                                 tuple(2*integer(x) for x in translation))

    witness_ids = score(witness, -step)
    check(witness_ids == tuple(depth_row["witness_covered_ids"]),
          "depth witness loses labels at tau - delta")
    seed = tuple(map(integer, witness))
    try:
        _, upper_ids, replay = depth.maximum_depth(points, radius + step, seed)
    except ArithmeticError as exc:
        raise UncertifiedMargin(f"search at tau + delta: {exc}") from exc
    check(len(upper_ids) == len(witness_ids), "depth increases at tau + delta")
    clique.require(replay["initial_depth"] == len(witness_ids)
                   and replay["unsettled_boxes"] == 0
                   and replay["max_terminal_upper_bound"] <= len(witness_ids),
                   "invalid expanded depth replay summary")

    graph = clique.adjacency(instance, clique.grid_pairs)
    for offset in (-step, step):
        other = clique.adjacency(replace(instance, radius=radius + offset), clique.grid_pairs)
        check(graph == other, f"pairwise graph changes at 2(tau {'-' if offset < 0 else '+'} delta)")
    edges = sum(neighbors.bit_count() for neighbors in graph) // 2
    clique.require(edges == clique_row["edges"], "nominal graph edge count mismatch")

    supplied_ids = registration.reference_ids
    check(score(registration.supplied, -step) == supplied_ids
          == score(registration.supplied, step), "supplied labels change at tau +/- delta")
    mean_ids = score(mean, 0)
    clique.require(len(mean_ids) == clique_row["mean_count"], "nominal clique mean count mismatch")
    check(score(mean, -2*step) == mean_ids == score(mean, 2*step),
          "clique mean labels change at tau +/- 2*delta")

    return {
        "id": dataset,
        "data_sha256": registration.sha256,
        "n": len(points),
        "radius": str(registration.radius),
        **polar,
        "maximum_depth": len(witness_ids),
        "depth_witness_ids_sha256": sha256(compact(witness_ids).encode("ascii")),
        "expanded_depth_bound": len(upper_ids),
        "expanded_depth_replay": {
            "radius": str(registration.radius + delta),
            "scale_denominator": str(scale),
            **{key: replay[key] for key in ("boxes_generated", "terminal_boxes",
                                           "max_terminal_upper_bound", "unsettled_boxes",
                                           "trace_sha256")},
        },
        "edges": edges,
        "edges_sha256": graph_sha256(instance.ids, graph),
        "graph_edges_identical": True,
        "supplied_count": len(supplied_ids),
        "supplied_ids_sha256": sha256(compact(supplied_ids).encode("ascii")),
        "supplied_label_set_stable": True,
        "clique_size": clique_row["clique_size"],
        "clique_mean_count": len(mean_ids),
        "clique_mean_ids_sha256": sha256(compact(mean_ids).encode("ascii")),
        "clique_mean_label_set_stable": True,
    }


def run(input_dir, depth_json, clique_json):
    manifest_raw = (input_dir / "manifest.json").read_bytes()
    depth_raw = depth_json.read_bytes()
    clique_raw = clique_json.read_bytes()
    manifest, depth_report, clique_rows = map(depth._decode, (manifest_raw, depth_raw, clique_raw))
    ids = [row["id"] for row in manifest]
    clique.require(ids and len(ids) == len(set(ids)) and
                   all(re.fullmatch(r"[a-z0-9][a-z0-9-]*", case) for case in ids),
                   "expected distinct manifest case ids")
    depth_script_hash = sha256(Path(depth.__file__).read_bytes())
    manifest_hash = sha256(manifest_raw)
    clique.require(depth_report["script_sha256"] == depth_script_hash
                   and depth_report["manifest_sha256"] == manifest_hash,
                   "depth report script or manifest hash mismatch")
    depth_rows = depth_report["cases"]
    clique.require(ids == [row["id"] for row in depth_rows] == [row["id"] for row in clique_rows],
                   "report case ids or lengths do not match manifest")

    failed_margins = []
    for delta in DELTAS:
        cases = []
        failures = {}
        for dataset, depth_row, clique_row in zip(ids, depth_rows, clique_rows):
            try:
                cases.append(check_case(input_dir / f"{dataset}.json", depth_row, clique_row, delta))
            except UncertifiedMargin as exc:
                failures[dataset] = str(exc)
            except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
                raise ValueError(f"{dataset}: {exc}") from exc
        if not failures:
            return {
                "script_sha256": sha256(Path(__file__).read_bytes()),
                "depth_script_sha256": depth_script_hash,
                "clique_script_sha256": sha256(Path(clique.__file__).read_bytes()),
                "manifest_sha256": manifest_hash,
                "depth_report_sha256": sha256(depth_raw),
                "clique_report_sha256": sha256(clique_raw),
                "delta": str(delta),
                "failed_margins": failed_margins,
                "orthogonality_frobenius_strict_limit": str(ORTHOGONALITY_LIMIT),
                "source_norm_strict_limit": SOURCE_NORM_LIMIT,
                "polar_vote_displacement_strict_limit": str(ORTHOGONALITY_LIMIT * SOURCE_NORM_LIMIT),
                "edge_hash_encoding": "ASCII 'smaller-label larger-label\\n', lexicographic numeric order",
                "label_hash_encoding": "compact JSON array of labels in ascending order",
                "cases": cases,
            }
        failed_margins.append({"delta": str(delta), "failures": failures})
    raise UncertifiedMargin(f"no common margin certified: {compact(failed_margins)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("depth_json", type=Path)
    parser.add_argument("clique_json", type=Path)
    args = parser.parse_args()
    try:
        print(compact(run(args.input_dir, args.depth_json, args.clique_json)))
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
