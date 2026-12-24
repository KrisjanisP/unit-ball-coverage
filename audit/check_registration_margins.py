#!/usr/bin/env python3
"""Reproduce the 1e-8 registration checks without importing any solver."""

import argparse
from dataclasses import replace
from fractions import Fraction
import hashlib
import heapq
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "benchmarks/registration"
sys.dont_write_bytecode = True
# Reuse the independent verifier's exact predicates and certificate checks,
# not the depth, clique or robustness producers.
sys.path.insert(0, str(SCRIPTS))
import verify as v

DELTA = Fraction(1, 10**8)
FROB_LIMIT = Fraction(1, 10**13)
SOURCE_LIMIT = 100


def compact(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, context):
    """Pin all keys and types, and say which field differs."""
    check(type(actual) is type(expected), f"{context}: type mismatch")
    if type(expected) is dict:
        check(actual.keys() == expected.keys(),
              f"{context}: key mismatch ({actual.keys() ^ expected.keys()})")
        for key in expected:
            same(actual[key], expected[key], f"{context}.{key}")
    elif type(expected) is list:
        check(len(actual) == len(expected), f"{context}: length mismatch")
        for index, (a, e) in enumerate(zip(actual, expected)):
            same(a, e, f"{context}[{index}]")
    else:
        check(actual == expected, f"{context}: {actual!r} != {expected!r}")


def integral(value):
    check(isinstance(value, Fraction) and value.denominator == 1,
          f"not an integral scaled quantity: {value}")
    return value.numerator


def rescale(instance, radius, *denominators):
    scale = lcm(instance.scale, radius.denominator, DELTA.denominator, *denominators)
    factor = scale // instance.scale
    points = tuple(tuple(a * factor for a in p) for p in instance.points)
    return replace(instance, scale=scale, points=points, radius=integral(scale * radius))


def directed_pose_checks(raw):
    reference, = (row for row in raw["sets"] if row["id"] == "reference")
    pose = v.vector(reference["pose"], 16)
    a, b, c, _, d, e, f, _, g, h, i, _, *_ = pose
    det = a*e*i + b*f*g + c*d*h - c*e*g - b*d*i - a*f*h
    diag = (a*a+d*d+g*g-1, b*b+e*e+h*h-1, c*c+f*f+i*i-1)
    off = (a*b+d*e+g*h, a*c+d*f+g*i, b*c+e*f+h*i)
    defect2 = sum(q*q for q in diag) + 2*sum(q*q for q in off)
    check(det > 0, "positive determinant")
    check(0 < defect2 < FROB_LIMIT**2, "strict nonzero squared Frobenius defect")
    norms = []
    for row in raw["proposals"]:
        x, y, z = v.vector(row["source"], 3)
        norm2 = x*x + y*y + z*z
        check(norm2 < SOURCE_LIMIT**2, f"source {row['id']} outside strict norm limit")
        norms.append(norm2)
    return {"det_a": str(det), "orthogonality_defect_frobenius_squared": str(defect2),
            "max_source_norm_squared": str(max(norms))}


def labels_hash(labels):
    return hashlib.sha256(compact(sorted(labels)).encode("ascii")).hexdigest()


def ordered_edges(graph):
    return [(i, j) for i, neighbors in enumerate(graph) for j in sorted(neighbors) if i < j]


def edge_hash(edges):
    return hashlib.sha256("".join(f"{i} {j}\n" for i, j in edges).encode("ascii")).hexdigest()


def score(instance, centre, integer_radius):
    # Keep translations rational; use no quantization or computed float.
    result = v.covered_ids(replace(instance, radius=integer_radius), centre)
    limit = Fraction(integer_radius, instance.scale)**2
    direct = [j for j, p in enumerate(instance.points)
              if sum((Fraction(x, instance.scale) - y)**2 for x, y in zip(p, centre)) <= limit]
    same(result, direct, "denominator-cleared score versus Fraction score")
    return result


def expanded_trace(instance, bound, limits):
    """Recreate report accounting, separate from the independent DFS certificate.

    Once the DFS has proved the bound, no search midpoint can improve the
    contracted witness (also feasible here). Thus the report replay becomes
    fixed-bound traversal with its documented padded root, floor midpoints,
    descending candidate count and FIFO ties. No witness search is used.
    """
    points, r = instance.points, instance.radius
    low = tuple(min(col) - r for col in zip(*points))
    high = tuple(max(col) + r for col in zip(*points))
    pending = [(-len(points), 1, 1, 0, low, high, points)]
    boxes, leaves, terminal = 1, 0, 0
    trace = hashlib.sha256()

    def record(action, path, count):
        nonlocal leaves, terminal
        trace.update(f"{action} {path} {count} {bound}\n".encode("ascii"))
        if action != "split":
            leaves += 1
            terminal = max(terminal, count)

    while pending:
        neg_count, _, path, level, low, high, candidates = heapq.heappop(pending)
        count = -neg_count
        if count <= bound:
            record("on_pop", path, count)
            continue
        check(level < limits["max_tree_depth"] and boxes + 2 <= limits["max_boxes"],
              "padded report replay exhausted limits")
        axis = max(range(3), key=lambda j: high[j] - low[j])
        midpoint = (low[axis] + high[axis]) // 2
        check(low[axis] < midpoint < high[axis], "padded report replay exhausted grid")
        left_max = high[:axis] + (midpoint,) + high[axis+1:]
        right_min = low[:axis] + (midpoint,) + low[axis+1:]
        record("split", path, count)
        for child, (lo, hi) in enumerate(((low, left_max), (right_min, high)), 2*path):
            keep = v.box_candidates(candidates, lo, hi, r*r)
            boxes += 1
            if len(keep) <= bound:
                record("on_generation", child, len(keep))
            else:
                heapq.heappush(pending, (-len(keep), boxes, child, level+1, lo, hi, keep))
    check(boxes == 2*leaves - 1, "padded report replay was not exhaustive")
    return {
        "radius": str(Fraction(r, instance.scale)),
        "scale_denominator": str(instance.scale),
        "boxes_generated": boxes,
        "terminal_boxes": leaves,
        "max_terminal_upper_bound": terminal,
        "unsettled_boxes": 0,
        "trace_sha256": trace.hexdigest(),
    }


def case_audit(case_path, pinned_hash, meta, depth, clique):
    instance = v.registration(case_path, meta)
    raw, input_hash = v.load_json(case_path)
    same(input_hash, pinned_hash, "pinned input hash")
    same(input_hash, instance.sha256, "raw input hash")
    r = Fraction(instance.radius, instance.scale)
    check(r > 2*DELTA, "nonpositive doubled contraction")
    geometry = rescale(instance, r)
    R, D = geometry.radius, integral(geometry.scale * DELTA)
    n = len(geometry.points)
    for row in (depth, clique):
        same(row["data_sha256"], input_hash, "nominal input hash")
        same(row["id"], meta["id"], "nominal case label")
        same(row["n"], n, "nominal point count")
        same(Fraction(row["radius"]), r, "nominal radius")

    witness = v.vector(depth["witness_translation"], 3, v.reported_number)
    witness_sets = [score(geometry, witness, radius) for radius in (R-D, R, R+D)]
    for ids in witness_sets:
        same(ids, depth["witness_covered_ids"], "witness labels")
    bound = len(witness_sets[0])
    check(bound > 0, "empty depth witness")
    same(depth["maximum_depth"], bound, "nominal maximum depth")
    dfs = v.certify_depth_bound(replace(geometry, radius=R+D), bound)
    same(dfs["max_terminal_upper_bound"], bound, "expanded DFS bound")

    supplied_t = v.vector(depth["supplied_translation"], 3, v.reported_number)
    same(supplied_t, geometry.supplied, "supplied translation")
    supplied_sets = [score(geometry, supplied_t, radius) for radius in (R-D, R, R+D)]
    supplied_ids = list(geometry.reference_ids)
    for ids in supplied_sets:
        same(ids, supplied_ids, "supplied labels")
    same(depth["supplied_count"], len(supplied_ids), "nominal supplied count")
    same(depth["supplied_covered_ids"], supplied_ids, "nominal supplied labels")
    same(depth["reference_ids_match"], True, "nominal supplied reference match")

    graphs = [v.distance_graph(replace(geometry, radius=radius)) for radius in (R-D, R, R+D)]
    edge_lists = [ordered_edges(graph) for graph in graphs]
    check(edge_lists[0] == edge_lists[1] == edge_lists[2], "endpoint edge lists differ")
    check(graphs[0] == graphs[1] == graphs[2], "endpoint labelled graphs differ")
    same(clique["edges"], len(edge_lists[1]), "nominal edge count")
    chosen = v.label_list(clique["ids"], n, "chosen clique")
    check(chosen and all(j in graphs[0][i] for i, j in combinations(chosen, 2)),
          "the reported clique is not a clique at contraction")
    same(clique["clique_size"], len(chosen), "chosen clique size")
    v.verify_clique_bound(graphs[1], len(chosen), clique["upper_bound_evidence"])
    mean = tuple(Fraction(sum(col), len(chosen)*geometry.scale)
                 for col in zip(*(geometry.points[i] for i in chosen)))
    same(mean, v.vector(clique["mean_translation"], 3, v.reported_number),
         "mean of the chosen clique")
    mean_sets = [score(geometry, mean, radius) for radius in (R-2*D, R, R+2*D)]
    check(mean_sets[0] == mean_sets[1] == mean_sets[2], "endpoint clique mean labels differ")
    same(clique["mean_count"], len(mean_sets[1]), "nominal mean count")
    check(max(len(supplied_ids), len(mean_sets[1])) <= bound <= len(chosen),
          "inconsistent geometry counts")

    # The published solver replay scale, unlike the independent DFS scale,
    # includes coordinate-denominator padding and the two reported centres.
    nominal_replay_scale = lcm(instance.scale, *(x.denominator for x in supplied_t)) << 24
    same(depth["upper_bound_replay"]["extra_scale_bits"], 24, "nominal padding")
    same(depth["upper_bound_replay"]["scale_denominator"], str(nominal_replay_scale),
         "nominal replay scale")
    trace_geometry = rescale(instance, r+DELTA, nominal_replay_scale,
                             *(x.denominator for x in (*witness, *mean)))
    replay = expanded_trace(trace_geometry, bound, depth["upper_bound_replay"]["limits"])
    # Hash each endpoint explicitly; all must equal the corresponding report
    # digest because their ordered lists have already been checked equal.
    hashes = {
        "depth_witness_ids_sha256": [labels_hash(ids) for ids in witness_sets],
        "supplied_ids_sha256": [labels_hash(ids) for ids in supplied_sets],
        "clique_mean_ids_sha256": [labels_hash(ids) for ids in mean_sets],
        "edges_sha256": [edge_hash(edges) for edges in edge_lists],
    }
    for key, values in hashes.items():
        check(values[0] == values[1] == values[2], f"endpoint {key} mismatch")
    return ({
        "id": meta["id"], "data_sha256": input_hash, "n": n, "radius": str(r),
        **directed_pose_checks(raw),
        "maximum_depth": bound, "expanded_depth_bound": bound, "expanded_depth_replay": replay,
        "edges": len(edge_lists[1]), "graph_edges_identical": True,
        "supplied_count": len(supplied_ids), "supplied_label_set_stable": True,
        "clique_size": len(chosen), "clique_mean_count": len(mean_sets[1]),
        "clique_mean_label_set_stable": True,
        **{key: values[1] for key, values in hashes.items()},
    }, dfs)


def check_input_pins(input_dir):
    names = {"manifest.json", *(f"{case}.json" for case in v.CASES)}
    pins = (SCRIPTS / "inputs.sha256").read_text(encoding="ascii").splitlines()
    frozen = {}
    for line in pins:
        digest_text, name = line.split()
        check(name in names and name not in frozen and re.fullmatch(r"[a-f0-9]{64}", digest_text),
              f"invalid input pin: {line!r}")
        frozen[name] = digest_text
    same(set(frozen), names, "input pin coverage")
    paths = {p.name: p for p in input_dir.glob("*.json")}
    same(set(paths), names, "input directory exports")
    for name, path in paths.items():
        same(v.digest(path.read_bytes()), frozen[name], f"frozen export hash: {name}")
    return frozen


def audit(input_dir):
    pins = check_input_pins(input_dir)
    manifest, manifest_hash = v.load_json(input_dir / "manifest.json")
    same(manifest_hash, pins["manifest.json"], "pinned manifest hash")
    results = SCRIPTS / "results"
    depth, depth_hash = v.load_json(results / "depth.json")
    clique, clique_hash = v.load_json(results / "clique.json")
    robust, robust_hash = v.load_json(results / "robustness.json")
    script_hash = {name: v.digest((SCRIPTS / f"{name}.py").read_bytes())
                   for name in ("depth", "clique", "robustness")}
    same(depth["manifest_sha256"], manifest_hash, "depth manifest binding")
    same(depth["script_sha256"], script_hash["depth"], "depth script binding")
    metadata = {
        "script_sha256": script_hash["robustness"], "depth_script_sha256": script_hash["depth"],
        "clique_script_sha256": script_hash["clique"], "manifest_sha256": manifest_hash,
        "depth_report_sha256": depth_hash, "clique_report_sha256": clique_hash,
        "delta": str(DELTA), "failed_margins": [],
        "orthogonality_frobenius_strict_limit": str(FROB_LIMIT),
        "source_norm_strict_limit": SOURCE_LIMIT,
        "polar_vote_displacement_strict_limit": str(FROB_LIMIT * SOURCE_LIMIT),
        "edge_hash_encoding": "ASCII 'smaller-label larger-label\\n', lexicographic numeric order",
        "label_hash_encoding": "compact JSON array of labels in ascending order",
    }
    same({k: val for k, val in robust.items() if k != "cases"}, metadata, "robustness metadata")
    for rows in (manifest, depth["cases"], clique, robust["cases"]):
        same(tuple(row["id"] for row in rows), v.CASES, "case ids/order")
    outcomes = []
    for meta, de, cl, expected in zip(manifest, depth["cases"], clique, robust["cases"]):
        case = meta["id"]
        try:
            name = f"{case}.json"
            row, dfs = case_audit(input_dir / name, pins[name], meta, de, cl)
            same(row, expected, "robustness row")
        except (ValueError, KeyError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
        counts = {k: row[k] for k in ("n", "supplied_count", "maximum_depth", "edges",
                                      "clique_size", "clique_mean_count")}
        outcomes.append({"id": case, **counts, "independent_expanded_dfs": dfs,
                         "expanded_report_replay_boxes": row["expanded_depth_replay"]["boxes_generated"]})
    same(sum(row["n"] for row in outcomes), 21_606, "total proposals")
    return {"status": "verified", "delta": str(DELTA), "robustness_sha256": robust_hash,
            "all_robustness_fields_match": True, "cases": outcomes}


class AuditTests(unittest.TestCase):
    def test_scaling_and_closed_tangencies(self):
        original = v.Registration(((0, 0, 0), (1, 0, 0), (2, 0, 0)),
                                  3, 1, (Fraction(0),)*3, (0, 1), "")
        inst = rescale(original, Fraction(1, 3))
        self.assertEqual(inst.scale, 3*10**8)
        self.assertEqual(inst.radius, 10**8)
        self.assertEqual(score(inst, inst.supplied, inst.radius), [0, 1])
        self.assertEqual(score(inst, inst.supplied, inst.radius - 3), [0])
        self.assertEqual(ordered_edges(v.distance_graph(inst)), [(0, 1), (0, 2), (1, 2)])
        smaller = replace(inst, radius=inst.radius - 3)
        self.assertEqual(ordered_edges(v.distance_graph(smaller)), [(0, 1), (1, 2)])
        self.assertEqual(v.certify_depth_bound(smaller, 2)["max_terminal_upper_bound"], 2)

    def test_hash_order_and_field_tampering(self):
        graph = [{11, 2}] + [set() for _ in range(11)]
        self.assertEqual(edge_hash(ordered_edges(graph)), v.digest(b"0 2\n0 11\n"))
        self.assertEqual(labels_hash([11, 2]), v.digest(b"[2,11]"))
        self.assertNotEqual(labels_hash([2, 11]), labels_hash([3, 11]))
        for changed in (1, False, "true", None):
            with self.assertRaises(ValueError):
                same({"flag": changed}, {"flag": True}, "tampered flag")

    def test_polar_inequalities_strict(self):
        from decimal import Decimal
        pose = [1, Decimal("1e-16"), 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
        source = [99, 0, 0]
        raw = {"sets": [{"id": "reference", "pose": pose}],
               "proposals": [{"id": 0, "source": source}]}
        self.assertEqual(directed_pose_checks(raw)["det_a"], "1")
        for index, replacement, expected in (
                (1, 0, "nonzero"), (1, Decimal("1e-13"), "Frobenius"), (0, -1, "determinant")):
            old = pose[index]
            pose[index] = replacement
            with self.assertRaisesRegex(ValueError, expected):
                directed_pose_checks(raw)
            pose[index] = old
        source[0] = 100
        with self.assertRaisesRegex(ValueError, "source 0"):
            directed_pose_checks(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_dir", metavar="INPUT_DIR", type=Path, nargs="?",
                        help="directory containing the eight pinned JSON exports")
    parser.add_argument("--self-test", action="store_true",
                        help="run unit tests without requiring INPUT_DIR")
    args = parser.parse_args()
    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(AuditTests)
        return int(not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful())
    if args.input_dir is None:
        parser.error("INPUT_DIR is required unless --self-test is used")
    print(json.dumps(audit(args.input_dir), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
