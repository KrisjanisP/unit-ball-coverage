#!/usr/bin/env python3
"""Pair exact rational box searches with and without localization (offline)."""

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from time import perf_counter_ns, process_time_ns

import clique
import depth
import localization
import replay


HERE = Path(__file__).resolve().parent
DEPTH_REPORT = HERE / "results/depth.json"
SOURCES = ("paired.py", "depth.py", "localization.py", "clique.py", "replay.py",
           "inputs.sha256")
VARIANTS = ("whole", "all", "large", "union", "core")
HASH_SEED = "0"
DEFAULT_TIMEOUT = 120


def require(condition, message):
    if not condition:
        raise ValueError(message)


def select_jobs(points, radius, c, variant):
    if variant == "whole":
        return (points,)
    if variant == "core":
        instance = clique.Instance(
            tuple(row[0] for row in points), tuple(row[1:] for row in points),
            1, radius, "",
        )

        def pairs(coords, width):
            # Width one also enumerates every coincident pair at radius zero;
            # adjacency still tests against the exact, possibly zero diameter.
            return clique.grid_pairs(coords, max(1, width))

        graph = clique.adjacency(instance, pairs)
        mask = clique.k_core(graph, (1 << len(points)) - 1, c)
        return (tuple(points[i] for i in clique.vertices(mask)),)
    if variant not in ("all", "large", "union"):
        raise ValueError(f"unknown variant: {variant}")
    tree, _ = localization.window_tree(points, radius)
    leaves = (leaf for x in tree for y in x for leaf in y
              if variant == "all" or len(leaf) > c)
    if variant == "union":
        kept = {label for leaf in leaves for label in leaf}
        return (tuple(row for row in points if row[0] in kept),)
    by_label = {row[0]: row for row in points}
    return (tuple(by_label[label] for label in leaf) for leaf in leaves)


def measure(points, radius, supplied, variant, *, timed):
    if timed:
        wall_start, process_start = perf_counter_ns(), process_time_ns()
    centre2 = tuple(2*x for x in supplied)
    seed_ids = depth.covered_ids(points, radius, centre2)
    c = len(seed_ids)
    jobs = select_jobs(points, radius, c, variant)
    best_local_count = None
    best_count = c
    solves = candidate_rows = boxes_generated = 0
    for rows in jobs:
        if not rows:
            continue
        local_centre2, local_ids, summary = depth.maximum_depth(rows, radius, supplied)
        solves += 1
        candidate_rows += len(rows)
        boxes_generated += summary["boxes_generated"]
        count = len(local_ids)
        if best_local_count is None or count > best_local_count:
            best_local_count = count
        if count > best_count:
            best_count, centre2 = count, local_centre2
    covered_ids = depth.covered_ids(points, radius, centre2)
    timing = (dict(process_ns=process_time_ns() - process_start,
                   wall_ns=perf_counter_ns() - wall_start) if timed else None)
    return dict(
        timing=timing, solves=solves, candidate_rows=candidate_rows,
        boxes_generated=boxes_generated, best_local_count=best_local_count,
        supplied_count=c, supplied_covered_ids=seed_ids, centre2=centre2,
        covered_ids=covered_ids, count=len(covered_ids),
        retained_labels=tuple(row[0] for row in jobs[0]) if variant == "union" else None,
    )


@contextmanager
def instrument(variant):
    box, covered, distance2 = depth.box_candidates, depth.covered_ids, clique.distance2
    counts = dict(box_candidate_calls=0, box_distance_tests=0,
                  covered_calls=0, point_distance_tests=0)

    def count_box(rows, *args):
        counts["box_candidate_calls"] += 1
        counts["box_distance_tests"] += len(rows)
        return box(rows, *args)

    def count_covered(rows, *args):
        counts["covered_calls"] += 1
        counts["point_distance_tests"] += len(rows)
        return covered(rows, *args)

    def count_distance2(a, b):
        counts["graph_distance_tests"] += 1
        return distance2(a, b)

    try:
        depth.box_candidates, depth.covered_ids = count_box, count_covered
        if variant == "core":
            counts["graph_distance_tests"] = 0
            clique.distance2 = count_distance2
        yield counts
    finally:
        depth.box_candidates, depth.covered_ids, clique.distance2 = box, covered, distance2


def worker(input_dir, case, variant, instrumented):
    registration = depth.load_registration(input_dir / f"{case}.json")
    scale, points, radius, supplied = depth.scale_registration(registration)
    counts = None
    if instrumented:
        with instrument(variant) as counts:
            result = measure(points, radius, supplied, variant, timed=False)
        require(result["solves"] + counts["box_candidate_calls"] == result["boxes_generated"],
                "box instrumentation disagrees with solve summaries")
    else:
        result = measure(points, radius, supplied, variant, timed=True)
    return dict(n=len(points), data_sha256=registration.sha256, scale_denominator=str(scale),
                distance_metrics=counts, **result)


def cpu_model():
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace").splitlines():
            key, _, model = line.partition(":")
            if key.strip() in ("model name", "Hardware") and model.strip():
                return model.strip()
    except OSError:
        pass
    return platform.processor() or None


def metadata(pins, cases, rounds, timeout):
    return dict(
        kind="metadata", schema=1, algorithm="exact rational Python box search",
        started_utc=datetime.now(timezone.utc).isoformat(),
        case_order=cases, variant_order=VARIANTS, rounds=rounds,
        worker_timeout_s=timeout, python_hash_seed=HASH_SEED, pins=pins,
        source_hashes={name: replay.digest((HERE / name).read_bytes()) for name in SOURCES},
        environment=dict(python=platform.python_version(), implementation=platform.python_implementation(),
                         system=platform.system(), release=platform.release(), machine=platform.machine(),
                         cpu_model=cpu_model(), logical_cpus=os.cpu_count(),
                         affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None),
    )


def text(value):
    return value.decode("utf-8", "replace") if isinstance(value, bytes) else value


def run_worker(command, timeout):
    start = perf_counter_ns()
    try:
        proc = subprocess.run(command, env={**os.environ, "PYTHONHASHSEED": HASH_SEED},
                              capture_output=True, encoding="utf-8", errors="replace",
                              timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        result = dict(status="timeout", stdout=text(exc.stdout), stderr=text(exc.stderr))
    except OSError as exc:
        result = dict(status="error", error=str(exc))
    else:
        result = dict(status="error", returncode=proc.returncode, stderr=proc.stderr)
        try:
            if proc.returncode:
                raise ValueError(f"worker exited with status {proc.returncode}")
            payload = json.loads(proc.stdout)
            require(type(payload) is dict, "worker did not return a JSON object")
        except ValueError as exc:
            result.update(error=str(exc), stdout=proc.stdout)
        else:
            result.update(status="completed", result=payload)
    return dict(subprocess_wall_ns=perf_counter_ns() - start, **result)


def bind_case(path, pin, meta, expected):
    registration = depth.load_registration(path)
    require(pin == registration.sha256, "data changed since input validation")
    scale, points, radius, supplied = depth.scale_registration(registration)
    require(Fraction(meta["voxelSize"]) == registration.radius
            and Fraction(meta["epsilon"]) == 2*registration.radius, "manifest radius mismatch")
    seed2 = tuple(2*x for x in supplied)
    seed_ids = depth.covered_ids(points, radius, seed2)
    require(seed_ids == registration.reference_ids, "reference label mismatch")
    replay.match_fields(expected, dict(
        n=len(points), data_sha256=pin, radius=str(registration.radius),
        supplied_translation=list(map(str, registration.supplied)),
        supplied_count=len(seed_ids), supplied_covered_ids=seed_ids, reference_ids_match=True,
    ), "depth report")
    replay.match_fields(expected["upper_bound_replay"], dict(
        scale_denominator=str(scale), extra_scale_bits=depth.EXTRA_BITS,
        limits=dict(max_boxes=depth.MAX_BOXES, max_tree_depth=depth.MAX_TREE_DEPTH),
        unsettled_boxes=0,
    ), "depth upper bound")
    centre = expected["witness_translation"]
    require(type(centre) is list and len(centre) == 3 and all(type(x) is str for x in centre),
            "expected three rational depth witness coordinates")
    centre2 = tuple(2*scale*Fraction(x) for x in centre)
    require(all(x.denominator == 1 for x in centre2), "depth witness off the doubled grid")
    witness = depth.covered_ids(points, radius, tuple(x.numerator for x in centre2))
    require(witness and len(witness) >= len(seed_ids), "invalid depth witness")
    replay.match_fields(expected, dict(witness_covered_ids=witness, maximum_depth=len(witness)),
                        "depth report")
    return scale, points, radius, seed2, seed_ids, len(witness)


def verify_trial(result, bound, pin):
    scale, points, radius, seed2, seed_ids, optimum = bound
    centre2 = result["centre2"]
    require(type(centre2) is list and len(centre2) == 3 and all(type(x) is int for x in centre2),
            "invalid doubled centre")
    covered = depth.covered_ids(points, radius, centre2)
    replay.match_fields(result, dict(
        n=len(points), data_sha256=pin, scale_denominator=str(scale),
        supplied_count=len(seed_ids), supplied_covered_ids=seed_ids,
        count=len(covered), covered_ids=covered,
    ), "worker result")
    local = result["best_local_count"]
    require(local is None if result["solves"] == 0 else type(local) is int and local > 0,
            "missing or invalid local depth")
    require(len(covered) == max(len(seed_ids), local or 0),
            "global rescan disagrees with max of supplied and local depths")
    require(len(covered) > len(seed_ids) or tuple(centre2) == seed2, "seed not retained on tie")
    require(len(covered) == optimum, "computed depth disagrees with verified optimum")


def verify_run(input_dir, pins, manifest, sources, trials):
    # No worker reads this report. Even the driver only opens it after all trials.
    errors = []
    summary = dict(verified_optima={}, validated_trials=0, validation_errors=errors)
    try:
        for name, digest in sources.items():
            replay.check_hash(name, (HERE / name).read_bytes(), digest)
        raw = DEPTH_REPORT.read_bytes()
        summary["depth_report_sha256"] = replay.digest(raw)
        report = depth._decode(raw)
        replay.match_fields(report, dict(script_sha256=sources["depth.py"],
                                        manifest_sha256=pins["manifest.json"]), "depth report")
        require([row["id"] for row in report["cases"]] == [meta["id"] for meta in manifest],
                "depth report case IDs or order do not match manifest")
    except (OSError, ValueError, TypeError, KeyError) as exc:
        errors.append(dict(error=str(exc)))
        return summary
    for meta, expected in zip(manifest, report["cases"]):
        case = meta["id"]
        filename = f"{case}.json"
        pin = pins[filename]
        try:
            bound = bind_case(input_dir / filename, pin, meta, expected)
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError) as exc:
            errors.append(dict(case=case, error=str(exc)))
            continue
        summary["verified_optima"][case] = bound[-1]
        for trial in trials:
            if trial["case"] != case or trial["status"] != "completed":
                continue
            try:
                verify_trial(trial["result"], bound, pin)
            except (ValueError, TypeError, KeyError) as exc:
                errors.append(dict(case=case, variant=trial["variant"], round=trial["round"],
                                   error=str(exc)))
            else:
                summary["validated_trials"] += 1
    return summary


def write_record(stream, record):
    print(json.dumps(record, sort_keys=True), file=stream, flush=True)


def run(input_dir, rounds, output, timeout):
    pins, manifest = replay.validate_inputs(input_dir, fetch=False)
    cases = [meta["id"] for meta in manifest]
    header = metadata(pins, cases, rounds, timeout)
    trials = []
    baseline = {}
    with output.open("x", encoding="utf-8") as stream:
        write_record(stream, header)
        for r in range(rounds + 1):
            instrumented = r == rounds
            offset = 0 if instrumented else r % len(VARIANTS)
            for case in cases:
                for variant in VARIANTS[offset:] + VARIANTS[:offset]:
                    command = [sys.executable, "-B", str(HERE / "paired.py"), str(input_dir),
                               "--worker", case, variant]
                    if instrumented:
                        command.append("--instrument")
                    trial = dict(kind="trial", case=case, variant=variant,
                                 round=None if instrumented else r + 1, instrumented=instrumented,
                                 **run_worker(command, timeout))
                    if trial["status"] == "completed":
                        deterministic = {k: v for k, v in trial["result"].items()
                                         if k not in ("timing", "distance_metrics")}
                        key = case, variant
                        trial["reproducible"] = (baseline[key] == deterministic
                                                 if key in baseline else None)
                        baseline.setdefault(key, deterministic)
                    write_record(stream, trial)
                    trials.append(trial)
        summary = verify_run(input_dir, pins, manifest, header["source_hashes"], trials)
        worker_failures = sum(t["status"] != "completed" for t in trials)
        repeat_failures = sum(t.get("reproducible") is False for t in trials)
        failed = bool(worker_failures or repeat_failures or summary["validation_errors"])
        write_record(stream, dict(kind="summary", status="failed" if failed else "verified",
                                  trials=len(trials), worker_failures=worker_failures,
                                  repeat_failures=repeat_failures, **summary))
    if failed:
        print(f"paired: {worker_failures} worker, {repeat_failures} repeat, "
              f"{len(summary['validation_errors'])} validation failures; see JSONL", file=sys.stderr)
    return int(failed)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("--rounds", default=5, type=int, help="timed trials per variant (0: counters only)")
    parser.add_argument("--output", type=Path, help="new JSONL file (required)")
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT, help="worker timeout in seconds")
    parser.add_argument("--worker", nargs=2, help=argparse.SUPPRESS)
    parser.add_argument("--instrument", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.worker:
        case, variant = args.worker
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", case) or variant not in VARIANTS:
            parser.error("invalid worker case or variant")
        print(json.dumps(worker(args.input_dir, case, variant, args.instrument)))
        return 0
    if args.output is None or args.rounds < 0 or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error("need --output, nonnegative --rounds and a positive finite --timeout")
    try:
        return run(args.input_dir.resolve(), args.rounds, args.output, args.timeout)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.exit(1, f"paired: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
