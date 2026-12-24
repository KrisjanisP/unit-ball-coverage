#!/usr/bin/env python3
"""Verify nine fixed-rotation KITTI tolerance profiles; print deterministic JSON."""

import argparse
from dataclasses import replace
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import subprocess
import sys
from time import monotonic_ns


NAME = "loop-closure"
R0 = Fraction("0.30")
CUTOFFS = ("0.15", "0.30")
PERTURBATIONS = ("0.00001", "0.00010", "0.00100", "0.01000")
GRID = 10**6
CPU = "4"
TIMEOUT_S = 120
FLAGS = ("--profile", "--union")
PINNED_BINARY = "03e6b2b735cbe22d486cda4b4f2e9df2efeff0f1c6de2519d723d4942c8fb5ec"
ARCHIVE = Path("benchmarks/registration/nearest/results/profiles-2026-12-22/union.jsonl")
PINNED_ARCHIVE = "8465d09ab0057b03d5f29327c59847b71194bcfe956582cbd312d02b62f57c42"
PIN_FILE = Path("benchmarks/registration/inputs.sha256")


def digest(blob):
    return sha256(blob).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decimal_grid(n, places=6):
    whole, fractional = divmod(abs(n), 10**places)
    return f"{'-' if n < 0 else ''}{whole}.{fractional:0{places}d}"


def grid_bracket(compare):
    """Return adjacent micrometre grid indices, or coinciding indices at equality."""
    at_zero = compare(Fraction(0))
    require(at_zero >= 0, "negative distance")
    if at_zero == 0:
        return 0, 0
    lo, hi = 0, GRID
    while True:
        s = compare(Fraction(hi, GRID))
        if s == 0:
            return hi, hi
        if s < 0:
            break
        lo, hi = hi, hi * 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        s = compare(Fraction(mid, GRID))
        if s == 0:
            return mid, mid
        if s > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def strict_bracket(lo, hi):
    if lo == hi:
        lo, hi = lo - 1, hi + 1
    return [decimal_grid(lo), decimal_grid(hi)]


def inner_band(grid52, grid53):
    """Finite endpoints are rigorous, strictly interior six-decimal cutoffs."""
    if grid52 is None:
        return None
    lo = grid52[0] + 1
    hi = None if grid53 is None else grid53[1] - 1
    if hi is not None and hi <= lo:
        return None
    return {"lower_m": decimal_grid(lo), "upper_m": None if hi is None else decimal_grid(hi)}


def integer(x):
    require(x.denominator == 1, f"nonintegral scaled coordinate: {x}")
    return x.numerator


def payload(case):
    rows = [(len(case.labels), case.radius, *case.seed),
            *((label, *p) for label, p in zip(case.labels, case.points, strict=True))]
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")


def witness_core(result):
    return {k: v for k, v in result.items() if k not in {"rows", "stats", "wall_ns", "cpu_ns"}}


def verify_point(case, result, pinned_ref, near, profile):
    terminal = result["frontier"][-1]["count"]
    # This is only the proposed optimum. The independent closed-box proof
    # in verify_result must prove no real centre exceeds it.
    case = replace(case, optimum=terminal)
    verified = profile.verify_result(case, result)
    reference = near.seed_hits(case)
    costs = []
    for row in verified["frontier"]:
        cost = profile.Distance2(**{k: int(v) for k, v in row["scaled_distance2"].items()})
        costs.append(replace(cost, d=cost.d * case.scale**2))

    def compare(cost, cutoff):
        require(cutoff >= 0, "negative cutoff")
        square = cutoff**2
        return near.sign(cost.a*square.denominator - cost.d*square.numerator,
                         cost.b*square.denominator, cost.q)

    details = {}

    def describe(index):
        if index in details:
            return details[index]
        wire = result["frontier"][index]
        x = near.Centre.parse(wire["centre"]).rationalize()
        limit = (x.d * case.radius)**2
        hits, tight = [], []
        for label, point in zip(case.labels, case.points, strict=True):
            a, b = x.distance2_numerator(point)
            sign = near.sign(a - limit, b, x.q)
            if sign <= 0:
                hits.append(label)
                if sign == 0:
                    tight.append(label)
        overlap, nominal_overlap = [i for i in hits if i in ref_set], [i for i in hits if i in pinned_ref]
        require(len(hits) == wire["count"] and
                len(overlap) == verified["frontier"][index]["seed_intersection"],
                "selected witness rescore disagrees with validator")
        cost = costs[index]
        lo, hi = grid_bracket(lambda cutoff: compare(cost, cutoff))
        details[index] = ({"count": len(hits), "frontier_index": index,
                           "distance_m_rounded_6": verified["frontier"][index]["distance_m"],
                           "distance_m_strict_bounds_6": strict_bracket(lo, hi),
                           "distance_squared_m2": cost.expression(),
                           "hit_labels": hits, "tight_labels": tight,
                           "overlap_current_reference_labels": overlap,
                           "overlap_nominal_reference_labels": nominal_overlap},
                          (lo, hi))
        return details[index]

    ref_set = set(reference)
    nearest, grids = {}, {}
    for quota in (52, 53):
        key = str(quota)
        i = next((i for i, row in enumerate(verified["frontier"]) if row["count"] >= quota), None)
        if i is None:
            nearest[key], grids[key] = {"status": "infeasible"}, None
        else:
            witness, grids[key] = describe(i)
            nearest[key] = {"status": "verified", "witness": witness}

    within = {}
    for bound in CUTOFFS:
        index = max(i for i, cost in enumerate(costs) if compare(cost, Fraction(bound)) <= 0)
        within[bound] = describe(index)[0]

    proof_work = verified.pop("certificate")
    report = {"validator": verified, "at_reference": describe(0)[0],
              "global_maximum": describe(len(costs)-1)[0], "within_reference_m": within,
              "nearest_at_least": nearest,
              "strict_52_count_search_budget_band_m_6": inner_band(grids["52"], grids["53"])}
    return report, proof_work, grids


def json_bytes(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def decode_result(data, near, profile):
    return json.loads(data, object_pairs_hook=near.distinct_object,
                      parse_float=profile.reject_float, parse_constant=near.reject_nonfinite)


def run(args):
    root = args.root.resolve()
    inputs = args.input_dir.resolve()
    binary = args.binary.resolve()
    binary_hash = digest(binary.read_bytes())
    require(binary_hash == PINNED_BINARY, "producer SHA-256 does not match pinned v2")
    archive = (root / ARCHIVE).read_bytes()
    require(digest(archive) == PINNED_ARCHIVE, "nominal archive SHA-256 mismatch")
    audit_dir = root / "audit/nearest"
    sys.dont_write_bytecode = True  # Import installed validators without project edits.
    sys.path.insert(0, str(audit_dir))
    import check_nearest as near
    import check_profile as profile

    files = ("audit/nearest/check_nearest.py", "audit/nearest/check_profile.py",
             "audit/check_localization.py")
    bindings = {"script_sha256": digest(Path(__file__).read_bytes()), "binary_sha256": binary_hash,
                "validators_sha256": {name: digest((root / name).read_bytes()) for name in files},
                "archived_nominal_union_jsonl_sha256": digest(archive),
                "input_pin_file_sha256": digest((root / PIN_FILE).read_bytes()),
                "inputs_sha256": {}}
    for line in (root / PIN_FILE).read_text(encoding="ascii").splitlines():
        hash_, name = line.split()
        bindings["inputs_sha256"][name] = hash_
    base = near.load_cases(inputs, root)[NAME]
    past = profile.read_profiles(archive.decode("utf-8").splitlines(), near.DEPTHS)[NAME]
    require(Fraction(base.radius, base.scale) == R0, "unexpected nominal tolerance")
    ref = set(near.seed_hits(base))
    radii = [R0] + sorted(R0 + s * Fraction(delta)
                          for delta in PERTURBATIONS for s in (-1, 1))
    scale = lcm(base.scale, *(r.denominator for r in radii))
    require(scale == base.scale, "unexpected changed scale relative to nominal archive")
    command = ["taskset", "-c", CPU, str(binary), *FLAGS]
    report = {"schema": 1, "case": NAME, "bindings": bindings, "n": len(base.points),
              "scale": str(scale), "flags": list(FLAGS), "cpu": int(CPU),
              "timeout_per_producer_s": TIMEOUT_S, "points": [], "symmetric_intervals": [],
              "scope": "Fixed exported reference rotation and translation, with only tolerance varied.",
              "quota_definition": "At least the given count. All search cutoffs are closed.",
              "band_definition": "Finite endpoints are strictly interior to the exact count-52 "
              "search-budget regime (a null upper endpoint denotes no upper constraint); the band "
              "exists only if it can be represented with ordered six-decimal endpoints.",
              "symmetric_interval_basis": "For fixed data, increasing tolerance can only add hits "
              "at any centre. Feasible quotas and counts are nondecreasing; each feasible quota's "
              "nearest distance is nonincreasing. Endpoint conclusions used below apply between "
              "those endpoints as well, but do not imply stable witness labels or distances."}
    metrics = {"points": [], "command": command, "python_optimization": sys.flags.optimize}
    grids, by_r, ok = {}, {}, True
    for r in radii:
        case = replace(base, radius=integer(r*scale))
        data = payload(case)
        row = {"tolerance_m": decimal_grid(integer(r*10**5), 5), "exact_tolerance_m": str(r),
               "scaled_radius": str(case.radius), "stdin_sha256": digest(data)}
        observation = {"tolerance_m": row["tolerance_m"]}
        report["points"].append(row)
        metrics["points"].append(observation)
        by_r[r] = row
        stage = "producer"
        proc = None
        start = monotonic_ns()
        try:
            try:
                proc = subprocess.run(command, input=data, capture_output=True, timeout=TIMEOUT_S,
                                      check=False)
            except subprocess.TimeoutExpired as exc:
                observation["partial_stdout"] = (exc.stdout or b"").decode("utf-8", errors="replace")
                observation["stderr"] = (exc.stderr or b"").decode("utf-8", errors="replace")
                raise ValueError(f"producer timeout after {TIMEOUT_S} s") from exc
            finally:
                observation["producer_elapsed_ns"] = monotonic_ns() - start
            observation.update(returncode=proc.returncode,
                               stderr=proc.stderr.decode("utf-8", errors="replace"))
            require(proc.returncode == 0, f"producer exit status {proc.returncode}")
            stage = "parse"
            result = decode_result(proc.stdout, near, profile)
            require(type(result) is dict, "producer result must be an object")
            observation["producer_fields_not_used_as_evidence"] = {
                k: result[k] for k in ("rows", "stats", "wall_ns", "cpu_ns") if k in result}
            row["producer_witness"] = witness_core(result)
            row["producer_terminal_count"] = result["frontier"][-1]["count"]
            stage = "validation"
            start = monotonic_ns()
            try:
                verified, observation["validator_box_counters"], grids[r] = verify_point(
                    case, result, ref, near, profile)
            finally:
                observation["validation_and_rescore_elapsed_ns"] = monotonic_ns() - start
            row["verified"] = verified
            if r == R0:
                stage = "base_reproduction"
                row["matches_nominal_archived_witness"] = witness_core(result) == witness_core(past)
                require(row["matches_nominal_archived_witness"],
                        "geometry and counts differ from the nominal archived union witness")
            row["status"] = "verified"
        except (OSError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, RecursionError) as exc:
            row.update(status="failed", failure={"stage": stage, "error": str(exc)})
            if stage in {"parse", "producer"} and proc is not None:
                observation["unparsed_stdout"] = proc.stdout.decode("utf-8", errors="replace")
            ok = False

    for delta in PERTURBATIONS:
        lower, upper = R0-Fraction(delta), R0+Fraction(delta)
        a, b = by_r[lower], by_r[upper]
        pair = {"perturbation_m": delta, "endpoint_tolerances_m": [a["tolerance_m"], b["tolerance_m"]]}
        report["symmetric_intervals"].append(pair)
        if any(row["status"] != "verified" for row in (a, b)):
            pair["status"] = "missing verified endpoint"
            continue
        av, bv = a["verified"], b["verified"]
        counts = {"at_reference": (av["at_reference"]["count"], bv["at_reference"]["count"]),
                  "global_maximum": (av["global_maximum"]["count"], bv["global_maximum"]["count"])}
        for cutoff in CUTOFFS:
            counts[f"within_{cutoff}_m"] = (av["within_reference_m"][cutoff]["count"],
                                          bv["within_reference_m"][cutoff]["count"])
        pair.update(status="verified endpoint bounds", count_endpoint_bounds=counts,
                    stable_counts={key: x for key, (x, y) in counts.items() if x == y},
                    uniform_strict_52_count_search_budget_band_m_6=inner_band(grids[lower]["52"],
                                                                               grids[upper]["53"]))
        require(all(x <= y for x, y in counts.values()), "verified endpoints violate count monotonicity")

    if args.metrics is not None:
        args.metrics.write_bytes(json_bytes(metrics))
    return report, ok


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    cli.add_argument("--root", required=True, type=Path, metavar="PROJECT")
    cli.add_argument("--binary", required=True, type=Path, metavar="PATH")
    cli.add_argument("--metrics", type=Path, metavar="FILE", help="separate timings and counters")
    args = cli.parse_args()
    try:
        report, ok = run(args)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        cli.exit(1, f"sweep setup/report failed: {exc}\n")
    sys.stdout.buffer.write(json_bytes(report))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
