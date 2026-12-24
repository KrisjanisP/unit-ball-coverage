#!/usr/bin/env python3
"""Replay four exact KITTI profiles and transfer the 52-to-53 jump."""

import argparse
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import audit_link as link
import check_nearest as near
import check_profile as profile


SWEEP_SHA256 = "9a6c381275be9cd1fe2731048d00b43817721909c45480968e4222f3251bfeca"
RADIUS = Fraction("0.30")
TRANSFER = Fraction("0.0001")
SENSITIVITY = Fraction("0.001")
VOTE_LIMIT = Fraction("0.000052")
SEED_LIMIT = Fraction("0.000000002")
ENDPOINTS = {RADIUS-SENSITIVITY: 53, RADIUS-TRANSFER: 53,
             RADIUS+TRANSFER: 53, RADIUS+SENSITIVITY: 54}


def digest(blob):
    return sha256(blob).hexdigest()


def integer(x):
    link.require(x.denominator == 1, "nonintegral scaled coordinate")
    return x.numerator


def load_sweep(path):
    raw = path.read_bytes()
    link.require(digest(raw) == SWEEP_SHA256, "sweep SHA-256 mismatch")
    sweep = json.loads(raw, object_pairs_hook=near.distinct_object,
                       parse_float=profile.reject_float, parse_constant=near.reject_nonfinite)
    link.require(sweep["schema"] == 1 and sweep["case"] == link.CASE, "wrong sweep schema or case")
    return sweep


def endpoint(sweep_row, base, radius, expected_max):
    case = replace(base, radius=integer(radius*base.scale), optimum=expected_max)
    lines = [(len(case.labels), case.radius, *case.seed),
             *((label, *p) for label, p in zip(case.labels, case.points, strict=True))]
    stdin = "".join(" ".join(map(str, line)) + "\n" for line in lines).encode("ascii")
    stdin_hash = digest(stdin)
    link.require(sweep_row["scaled_radius"] == str(case.radius)
                 and sweep_row["stdin_sha256"] == stdin_hash, "endpoint geometry/input mismatch")
    witness = sweep_row["producer_witness"]
    link.require(witness.keys() == {"seed_count", "frontier"}, "wrong producer witness fields")
    # These four required schema fields were not posted. Use inert, valid
    # placeholders: verify_result does not use them in the geometric proof.
    result = dict(witness, rows=0, stats=dict.fromkeys(near.COUNTERS, 0), wall_ns=0, cpu_ns=0)
    verified = profile.verify_result(case, result)
    distances = {}
    for quota in (52, 53):
        row = next(row for row in verified["frontier"] if row["count"] >= quota)
        cost = profile.Distance2(**{k: int(v) for k, v in row["scaled_distance2"].items()})
        distances[quota] = replace(cost, d=cost.d * case.scale**2)
    replay = {"tolerance_m": str(radius), "stdin_sha256": stdin_hash,
              "certified_global_maximum": verified["count"], "exact_seed_count": verified["seed_count"],
              "certificate": verified["certificate"]}
    return distances, replay


def check_distance(cost, cutoff, side):
    """Compare the exact squared distance in metres to a rational cutoff squared."""
    link.require(cutoff >= 0, "negative cutoff")
    squared = cutoff**2
    sign = near.sign(cost.a*squared.denominator - cost.d*squared.numerator,
                     cost.b*squared.denominator, cost.q)
    link.require(sign == side, f"nearest distance is not {'below' if side < 0 else 'above'} {cutoff} m")
    return {"distance_squared_m2": cost.expression(), "distance_cutoff_m": str(cutoff),
            "exact_comparison_sign": sign}


def check_band(distances, delta, seed_limit, budget_lo, budget_hi):
    lo, hi = Fraction(budget_lo), Fraction(budget_hi)
    lower_radius, upper_radius = RADIUS-delta, RADIUS+delta
    upper52 = check_distance(distances[lower_radius][52], lo-seed_limit, -1)
    lower53 = check_distance(distances[upper_radius][53], hi+seed_limit, 1)
    return {"swept_tolerances_m": list(map(str, (lower_radius, upper_radius))),
            "seed_shift_allowance_m": str(seed_limit), "closed_search_budget_m": [budget_lo, budget_hi],
            "maximum_count_at_every_budget_in_band": 52,
            "nearest_52_upper_bound_check_at_contracted_radius": upper52,
            "nearest_53_lower_bound_check_at_expanded_radius": lower53}


def check(root, input_dir, row_file, sweep_path):
    sweep = load_sweep(sweep_path)
    pin_hash = digest((root / link.REG / "inputs.sha256").read_bytes())
    link.require(pin_hash == near.PIN_FILE_SHA256 == sweep["bindings"]["input_pin_file_sha256"],
                 "input pin file SHA-256 mismatch")
    data, pins_checked = link.read_pinned(root, input_dir)
    entry, = [v for v in data["manifest.json"] if v["id"] == link.CASE]
    link.require((entry["dataset"], entry["sourceScan"], entry["targetScan"]) == ("kitti-lc", 50, 859),
                 "manifest pair mismatch")
    case = data[f"{link.CASE}.json"]
    link.require(case["evidence"]["diagnosticTolerance"] == RADIUS == entry["voxelSize"]
                 == entry["epsilon"]/2, "exported tolerance mismatch")
    exported, = [v for v in case["sets"] if v["id"] == "reference"]
    export_a, export_t = link.split_pose(exported["pose"])
    row_a, row_t = link.split_pose(link.benchmark_row(row_file))
    proposals = case["proposals"]
    export_sites = link.votes(proposals, export_a)
    row_sites = link.votes(proposals, row_a)
    link.require(len(proposals) == len(export_sites) == len(row_sites) == sweep["n"] == 5604
                 and export_sites.keys() == row_sites.keys(), "proposal or label coverage mismatch")

    changes2 = {i: link.square(link.subtract(p, row_sites[i])) for i, p in export_sites.items()}
    max_change2 = max(changes2.values())
    maximizers = [i for i, change2 in changes2.items() if change2 == max_change2]
    link.require(maximizers == [3829] and 0 < max_change2 < VOTE_LIMIT**2 < TRANSFER**2,
                 "unexpected maximum Euclidean vote change")
    seed_change2 = link.square(link.subtract(export_t, row_t))
    link.require(0 < seed_change2 < SEED_LIMIT**2, "unexpected Euclidean seed shift")
    export_hits = link.rational_hits(export_sites, export_t, RADIUS)
    row_hits = link.rational_hits(row_sites, row_t, RADIUS)
    link.exported_hits(export_hits, exported["indices"], 42, "exported reference")
    link.exported_hits(row_hits, exported["indices"], 42, "upstream benchmark")

    scale = lcm(*(r.denominator for r in (RADIUS, *ENDPOINTS)),
                *(v.denominator for v in export_t),
                *(v.denominator for p in export_sites.values() for v in p))
    link.require(str(scale) == sweep["scale"], "sweep scale mismatch")
    base = near.Case(labels=tuple(export_sites),
                     points=tuple(tuple(integer(v*scale) for v in p) for p in export_sites.values()),
                     radius=integer(RADIUS*scale), seed=tuple(integer(v*scale) for v in export_t),
                     optimum=53, scale=scale)
    distances, replays = {}, {}
    for radius, optimum in ENDPOINTS.items():
        row, = [v for v in sweep["points"] if v["exact_tolerance_m"] == str(radius)]
        distances[radius], replays[radius] = endpoint(row, base, radius, optimum)

    # At every centre x, contracted export hits are a subset of row hits,
    # which are a subset of expanded export hits, by the triangle inequality.
    # With a shifted seed, a budget B contains export distances <= B-eta
    # and excludes export distances > B+eta (eta bounds the shift).
    jump = check_band(distances, TRANSFER, SEED_LIMIT, "0.132", "27.73")
    jump.update(certified_global_maximum=53, nearest_52_strictly_below_m="0.132",
                nearest_53_strictly_above_m="27.73")
    # Same pointwise sandwich for any fixed-seed perturbation satisfying
    # |radius'-radius| + max_i ||vote'_i-vote_i|| <= SENSITIVITY.
    robust = check_band(distances, SENSITIVITY, Fraction(0), "0.133650", "27.730494")
    robust.update(total_radius_and_vote_perturbation_at_most_m="0.001",
                  global_maximum_inclusive_bounds=[53, 54])

    return {
        "schema": 1, "status": "verified", "case": link.CASE, "n": len(proposals),
        "nominal_tolerance_m": str(RADIUS), "inputs_pins_checked": pins_checked,
        "bindings": {"sweep_sha256": SWEEP_SHA256, "benchmark_row_file_sha256": link.ROW_SHA256,
                     "input_pin_file_sha256": pin_hash},
        "benchmark_row": {"physical_line_1based": 850, "sequence": "06", "source_scan": 50,
                          "target_scan": 859, "count": len(row_hits),
                          "matches_exported_reference_labels": True, "hit_labels": sorted(row_hits)},
        "max_vote_change": {"label": maximizers[0], "squared_m2": str(max_change2),
                            "strictly_below_m": "0.000052"},
        "seed_shift": {"squared_m2": str(seed_change2), "strictly_below_m": "0.000000002"},
        "endpoint_replay": list(replays.values()),
        "result_fields_filled_for_schema_only": ["rows", "stats", "wall_ns", "cpu_ns"],
        "postprocessed_sweep_fields_not_used_as_proof": [
            "points[].producer_terminal_count", "points[].status", "points[].verified",
            "symmetric_intervals"],
        "upstream_row_transfer": jump,
        "fixed_export_seed_sensitivity": robust,
        "scope": "Fixed matrix blocks rounded as supplied; translation-only on the same "
                 "5604 labeled proposals using closed tolerance and search balls, not SE(3).",
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    cli.add_argument("row_file", type=Path, metavar="ROW_FILE")
    cli.add_argument("--root", required=True, type=Path, metavar="PROJECT")
    cli.add_argument("--sweep", required=True, type=Path, metavar="FILE")
    args = cli.parse_args()
    try:
        report = check(args.root, args.input_dir, args.row_file, args.sweep)
    except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, RecursionError) as exc:
        cli.exit(1, f"check_transfer: {exc}\n")
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
