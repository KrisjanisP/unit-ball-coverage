#!/usr/bin/env python3
"""Compare whole, restarting Large, and threshold-sharing Large box searches.

Put this and test_threshold.py alongside paired.py or put that producer
directory on PYTHONPATH. Run offline on the pinned input directory:

    python3 -B threshold.py INPUT_DIR --output NEW_LOG.jsonl

The default is six timed rounds; --rounds 0 does one untimed smoke pass.
On Linux, use taskset -c CPU to pin the driver and its fresh child workers.
Output is JSONL (metadata, one record per fresh worker, final audit summary).
Only a log with a verified summary and a successful exit passed the audit.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
import heapq
import json
import math
import os
from pathlib import Path
import re
import sys
from time import perf_counter_ns, process_time_ns

import clique
import depth
import localization
import paired
import replay
import verify
from paired import require


HERE = Path(__file__).resolve().parent
SCRIPT = Path(__file__).resolve()
VARIANTS = ("whole", "restart", "share")
PRODUCER_VARIANT = {"whole": "whole", "restart": "large", "share": "large"}
PRODUCER = Path(paired.__file__).resolve().parent
PRODUCER_MODULES = (clique, depth, localization, paired, replay, verify)
SOURCE_PINS = {
    "paired.py": "8c2c604b8c5b0cc090c6352d2ac5fe38d9ca0a523662d7d4d262a5e18ca7fdac",
    "depth.py": "dc877cc0149321f6bb98bfa0cbe97d7f621414b7ff549c110554c254a2cb7d13",
    "localization.py": "14a45f4ed0f1004bdd5cb0938c53478b04d1f20bae9a8d3984fc14ec6d100956",
    "clique.py": "632f484b44b473090e8e014ce39925e45773758d90cacf8fc6f357271498c065",
    "replay.py": "b47a0a409b5f82c837d8a9234ba5a4c266a7cbd39a2befd0b7533bb45373369a",
    "verify.py": "14f417e0d08c481c31bd8053140577d940515a45c78817d6f1f8ebf9681fc037",
    "inputs.sha256": "ea08ef55056b04302c7f2165761ab7c0cd5dd6d7f1f3463e8d4b1c504631bc96",
}
REPORT_PINS = {
    "depth": "fcb38a1d64c727193dca30cd0a96768aa370b9f00bc6fffc0e7071cfb992dc13",
    "verify": "fd62a74b8eccee875ec7fdd70a413c38e340529df66eaab96bfb0d6182544cd4",
    "clique": "3d4901568b1d2cb16eb67bd3f0ac56020a7eef2d677e241d7b2bafa151043754",
}
VALIDATION_ERRORS = (OSError, ValueError, KeyError, TypeError, ArithmeticError)


def maximum_depth(points, radius, supplied, *, incoming_threshold=0,
                  max_boxes=depth.MAX_BOXES, max_tree_depth=depth.MAX_TREE_DEPTH):
    """Run depth.maximum_depth's integer search with a separate pruning floor.

    The returned centre and labels are an actual local sample (possibly the
    supplied centre with zero hits). The threshold never supplies a witness.
    Exhaustion proves local depth at most max(incoming_threshold, len(ids)),
    not necessarily len(ids). A limit at an unsettled box raises, as in depth.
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
        or type(incoming_threshold) is not int
        or incoming_threshold < 0
        or max_boxes < 1
        or max_tree_depth < 0
    ):
        raise ValueError("invalid scaled search input, threshold or limits")

    # Keep the original root, midpoint, queue, audit counters and trace.
    radius_squared = radius * radius
    lower = tuple(min(row[i] for row in points) - radius for i in (1, 2, 3))
    upper = tuple(max(row[i] for row in points) + radius for i in (1, 2, 3))
    best_centre2 = tuple(2*x for x in supplied)
    best_ids = depth.covered_ids(points, radius, best_centre2)
    pruning_floor = max(incoming_threshold, len(best_ids))
    summary = {
        "root_lower_scaled": list(map(str, lower)),
        "root_upper_scaled": list(map(str, upper)),
        "split_rule": "longest axis (ties x/y/z), floor midpoint, two closed children",
        "priority": "largest candidate count, then FIFO (left child inserted first)",
        "witness_rule": "seed supplied; test exact geometric midpoint when popped "
                        "with upper > pruning floor; retain first witness on count ties",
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
    trace = sha256()

    def record(action, index, bound):
        trace.update(f"{action} {index} {bound} {len(best_ids)}\n".encode("ascii"))

    def prune(stage, index, bound):
        summary[f"boxes_pruned_{stage}"] += 1
        summary["max_terminal_upper_bound"] = max(summary["max_terminal_upper_bound"], bound)
        record(stage, index, bound)

    frontier = [(-len(points), 1, 1, 0, lower, upper, points)]
    while frontier:
        neg_bound, _, index, level, lower, upper, candidates = heapq.heappop(frontier)
        bound = -neg_bound
        if bound <= pruning_floor:
            prune("on_pop", index, bound)
            continue

        centre2 = tuple(lo + hi for lo, hi in zip(lower, upper))
        ids = depth.covered_ids(candidates, radius, centre2)
        summary["midpoints_tested"] += 1
        if len(ids) > len(best_ids):
            best_centre2, best_ids = centre2, ids
            pruning_floor = max(pruning_floor, len(best_ids))
            summary["witness_improvements"] += 1
        if bound <= pruning_floor:
            prune("after_midpoint", index, bound)
            continue

        if level >= max_tree_depth or summary["boxes_generated"] + 2 > max_boxes:
            raise ArithmeticError(
                f"search limit reached with upper bound {bound} > pruning floor {pruning_floor}"
            )
        children = depth.split_box(lower, upper)
        summary["boxes_split"] += 1
        summary["max_split_upper_bound"] = max(summary["max_split_upper_bound"], bound)
        summary["max_tree_depth"] = max(summary["max_tree_depth"], level + 1)
        record("split", index, bound)
        for side, (lo, hi) in enumerate(children):
            retained = depth.box_candidates(candidates, radius_squared, lo, hi)
            child_bound = len(retained)
            child = 2*index + side
            summary["boxes_generated"] += 1
            if child_bound <= pruning_floor:
                prune("on_generation", child, child_bound)
            else:
                heapq.heappush(
                    frontier,
                    (-child_bound, summary["boxes_generated"], child, level + 1, lo, hi, retained),
                )
        summary["max_frontier_size"] = max(summary["max_frontier_size"], len(frontier))

    terminal_count = sum(summary[f"boxes_pruned_{stage}"] for stage in
                         ("on_pop", "on_generation", "after_midpoint"))
    if (
        terminal_count != summary["boxes_split"] + 1
        or summary["boxes_generated"] != terminal_count + summary["boxes_split"]
        or summary["max_terminal_upper_bound"] > pruning_floor
        or depth.covered_ids(points, radius, best_centre2) != best_ids
    ):
        raise ArithmeticError("inconsistent completed search")
    summary["terminal_boxes"] = terminal_count
    summary["unsettled_boxes"] = 0
    summary["trace_encoding"] = "ASCII '<action> <binary path as base-10 int> <upper> <best>\\n'"
    summary["trace_sha256"] = trace.hexdigest()
    return best_centre2, best_ids, summary


def job_digest(rows):
    return replay.label_digest([row[0] for row in rows])


def measure(points, radius, supplied, variant, *, timed):
    """Mirror paired.measure's timing boundaries; format job logs afterwards."""
    producer_variant = PRODUCER_VARIANT[variant]
    job_records = []
    if timed:
        wall_start, process_start = perf_counter_ns(), process_time_ns()
    centre2 = tuple(2*x for x in supplied)
    seed_ids = depth.covered_ids(points, radius, centre2)
    c = len(seed_ids)
    jobs = paired.select_jobs(points, radius, c, producer_variant)
    best_local_count = None
    best_count = c
    solves = candidate_rows = boxes_generated = 0
    for rows in jobs:
        if not rows:
            continue
        threshold = best_count if variant == "share" else 0
        local_centre2, local_ids, summary = maximum_depth(
            rows, radius, supplied, incoming_threshold=threshold)
        solves += 1
        candidate_rows += len(rows)
        boxes_generated += summary["boxes_generated"]
        count = len(local_ids)
        job_records.append((rows, threshold, local_centre2, count, summary))
        if best_local_count is None or count > best_local_count:
            best_local_count = count
        if count > best_count:
            best_count, centre2 = count, local_centre2
    covered_ids = depth.covered_ids(points, radius, centre2)
    timing = (dict(process_ns=process_time_ns() - process_start,
                   wall_ns=perf_counter_ns() - wall_start) if timed else None)
    return dict(
        timing=timing, solves=solves, candidate_rows=candidate_rows,
        boxes_generated=boxes_generated, best_local_witness_count=best_local_count,
        supplied_count=c, supplied_covered_ids=seed_ids, centre2=centre2,
        covered_ids=covered_ids, count=len(covered_ids),
        jobs=[
            dict(rows=len(rows), ordered_labels_sha256=job_digest(rows),
                 incoming_threshold=threshold, local_initial_score=summary["initial_depth"],
                 local_witness_score=count, local_witness_centre2=local_centre2,
                 terminal_upper_bound=summary["max_terminal_upper_bound"],
                 boxes_generated=summary["boxes_generated"], trace_sha256=summary["trace_sha256"])
            for rows, threshold, local_centre2, count, summary in job_records
        ],
    )


def check_producer():
    for module in PRODUCER_MODULES:
        expected = PRODUCER / f"{module.__name__}.py"
        require(Path(module.__file__).resolve() == expected, f"mixed producer module: {module.__name__}")
    for name, pin in SOURCE_PINS.items():
        replay.check_hash(name, (PRODUCER / name).read_bytes(), pin)


def source_hashes():
    check_producer()
    return {
        **SOURCE_PINS,
        "threshold.py": replay.digest(SCRIPT.read_bytes()),
        "test_threshold.py": replay.digest((HERE / "test_threshold.py").read_bytes()),
    }


def worker(input_dir, case, variant, driver_sha256, *, timed):
    check_producer()
    replay.check_hash(SCRIPT.name, SCRIPT.read_bytes(), driver_sha256)
    require(os.environ.get("PYTHONHASHSEED") == paired.HASH_SEED, "worker hash seed not pinned")
    filename = f"{case}.json"
    pin = replay.load_pins()[filename]
    registration = depth.load_registration(input_dir / filename)
    require(registration.sha256 == pin, "worker case hash disagrees with pin")
    scale, points, radius, supplied = depth.scale_registration(registration)
    result = measure(points, radius, supplied, variant, timed=timed)
    return dict(n=len(points), data_sha256=pin, scale_denominator=str(scale), **result)


def load_reports(pins, manifest):
    reports = {}
    for stage, pin in REPORT_PINS.items():
        name = f"results/{stage}.json"
        raw = (PRODUCER / name).read_bytes()
        replay.check_hash(name, raw, pin)
        if stage != "clique":
            reports[stage] = depth._decode(raw)
    script_hashes = {Path(name).stem: pin for name, pin in SOURCE_PINS.items()}
    for stage, report in reports.items():
        replay.check_bindings(stage, report, script_hashes, REPORT_PINS, pins["manifest.json"])
        require([row["id"] for row in report["cases"]] == [row["id"] for row in manifest],
                f"{stage}: report case IDs/order do not match manifest")
    return tuple({row["id"]: row for row in reports[stage]["cases"]}
                 for stage in ("depth", "verify"))


def centre_field(value):
    require(type(value) is list and len(value) == 3 and all(type(x) is int for x in value),
            "expected three doubled integer coordinates")
    return value


def integer(row, key, low, high):
    value = row[key]
    require(type(value) is int and low <= value <= high, f"invalid {key}: {value!r}")
    return value


def verify_trial(result, bound, independent, jobs, variant, *, timed, elapsed_ns):
    scale, points, radius, seed2, seed_ids, optimum = bound
    centre2 = centre_field(result["centre2"])
    covered = verify.covered_ids(independent, tuple(Fraction(x, 2*scale) for x in centre2))
    records = result["jobs"]
    require(type(records) is list and len(records) == len(jobs), "missing or extra job records")
    replay.match_fields(result, dict(
        n=len(points), data_sha256=independent.sha256, scale_denominator=str(scale),
        supplied_count=len(seed_ids), supplied_covered_ids=seed_ids, count=optimum,
        covered_ids=covered, solves=len(jobs), candidate_rows=sum(map(len, jobs)),
    ), "worker result")
    require(len(covered) == optimum, "exact global rescan disagrees with independent optimum")
    current_count = len(seed_ids)
    current_centre2 = seed2
    scores = []
    generated = 0
    for index, (rows, job) in enumerate(zip(jobs, records, strict=True), 1):
        incoming = current_count if variant == "share" else 0
        initial = len(depth.covered_ids(rows, radius, seed2))
        replay.match_fields(job, dict(rows=len(rows), ordered_labels_sha256=job_digest(rows),
                                      incoming_threshold=incoming, local_initial_score=initial),
                            f"job {index}")
        local_centre2 = centre_field(job["local_witness_centre2"])
        score = len(depth.covered_ids(rows, radius, local_centre2))
        replay.match_fields(job, dict(local_witness_score=score), f"job {index}")
        require(initial <= score <= optimum, f"job {index}: local witness outside bounds")
        require(score > initial or tuple(local_centre2) == seed2,
                f"job {index}: supplied centre not retained on a local tie")
        boxes = integer(job, "boxes_generated", 1, depth.MAX_BOXES)
        require(boxes % 2 == 1, f"job {index}: invalid binary tree size")
        upper = integer(job, "terminal_upper_bound", 0, min(len(rows), max(incoming, score)))
        # A local score is only a lower bound unless the terminal partition
        # gives at least as strong an upper bound.
        require(upper >= score, f"job {index}: terminal bound below the witnessed score")
        if len(rows) <= max(incoming, initial):
            replay.match_fields(job, dict(boxes_generated=1, terminal_upper_bound=len(rows),
                                          local_witness_centre2=seed2), f"job {index} root")
        require(type(job["trace_sha256"]) is str and re.fullmatch(r"[a-f0-9]{64}", job["trace_sha256"]),
                f"job {index}: invalid search trace hash")
        generated += boxes
        scores.append(score)
        if score > current_count:
            current_count, current_centre2 = score, tuple(local_centre2)
    replay.match_fields(result, dict(centre2=current_centre2, count=current_count,
                                     best_local_witness_count=max(scores, default=None),
                                     boxes_generated=generated), "worker vs job witnesses")
    timing = result["timing"]
    if timed:
        require(type(timing) is dict and timing.keys() == {"wall_ns", "process_ns"},
                "missing or unexpected timing fields")
        wall = integer(timing, "wall_ns", 1, elapsed_ns)
        integer(timing, "process_ns", 1, wall)
    else:
        require(timing is None, "unexpected timing for untimed worker")


def baseline_results(bound, expected):
    scale, points, radius, seed2, _, _ = bound
    supplied = tuple(x // 2 for x in seed2)
    results = {}
    for variant in ("whole", "restart"):
        row = paired.measure(points, radius, supplied, PRODUCER_VARIANT[variant], timed=False)
        results[variant] = {key: value for key, value in row.items()
                            if key not in ("timing", "retained_labels", "best_local_count")}
        results[variant]["best_local_witness_count"] = row["best_local_count"]
    centre2 = tuple(int(2 * scale * Fraction(x)) for x in expected["witness_translation"])
    replay.match_fields(results["whole"], dict(
        centre2=centre2, covered_ids=expected["witness_covered_ids"],
        boxes_generated=expected["upper_bound_replay"]["boxes_generated"],
    ), "paired whole vs depth report")
    return results


def audit(input_dir, pins, manifest, selected, sources, trials):
    errors = []
    summary = dict(verified_optima={}, validated_trials=0, validation_errors=errors)
    try:
        require(sources == source_hashes(), "source hashes changed during run")
        replay.check_hash("manifest.json", (input_dir / "manifest.json").read_bytes(), pins["manifest.json"])
        expected, independently_verified = load_reports(pins, manifest)
    except VALIDATION_ERRORS as exc:
        errors.append(dict(error=str(exc)))
        return summary
    for meta in selected:
        case = meta["id"]
        filename = f"{case}.json"
        try:
            bound = paired.bind_case(input_dir / filename, pins[filename], meta, expected[case])
            _, points, radius, _, seed_ids, optimum = bound
            independent = verify.registration(input_dir / filename, meta)
            certificate = verify.verify_depth(independent, expected[case])
            replay.match_fields(independently_verified[case], dict(
                n=len(points), data_sha256=pins[filename], supplied_count=len(seed_ids),
                maximum_depth=optimum, depth_certificate=certificate,
            ), f"{case}: independent DFS verification")
            require(independent.sha256 == pins[filename], "independent input hash disagrees with pin")
            baseline = baseline_results(bound, expected[case])
            whole = (points,)
            large = tuple(rows for rows in paired.select_jobs(points, radius, len(seed_ids), "large")
                          if rows)
        except VALIDATION_ERRORS as exc:
            errors.append(dict(case=case, error=str(exc)))
            continue
        summary["verified_optima"][case] = optimum
        for trial in trials:
            if trial["case"] != case or trial["status"] != "completed":
                continue
            variant = trial["variant"]
            result = trial["result"]
            try:
                require(trial["returncode"] == 0 and not trial["stderr"], "unclean worker success")
                verify_trial(result, bound, independent, whole if variant == "whole" else large,
                             variant, timed=trial["round"] is not None,
                             elapsed_ns=trial["subprocess_wall_ns"])
                if variant in baseline:
                    replay.match_fields(result, baseline[variant], f"{case}: paired {variant} baseline")
                if variant == "whole":
                    replay.match_fields(result["jobs"][0], dict(
                        trace_sha256=expected[case]["upper_bound_replay"]["trace_sha256"]),
                        f"{case}: whole depth trace")
            except VALIDATION_ERRORS as exc:
                errors.append(dict(case=case, variant=variant, round=trial["round"], error=str(exc)))
            else:
                summary["validated_trials"] += 1
    return summary


def schedule(cases, rounds):
    for r in range(rounds or 1):
        offset = r % len(VARIANTS)
        for case in cases:
            for variant in VARIANTS[offset:] + VARIANTS[:offset]:
                yield case, variant, r + 1 if rounds else None


def run(input_dir, rounds, output, timeout, requested):
    sources = source_hashes()
    pins, manifest = replay.validate_inputs(input_dir, fetch=False)
    cases = [meta["id"] for meta in manifest if not requested or meta["id"] in requested]
    require(not requested or set(cases) == set(requested), "requested case is not pinned")
    selected = [meta for meta in manifest if meta["id"] in cases]
    header = paired.metadata(pins, cases, rounds, timeout)
    replay.match_fields(sources, header["source_hashes"], "producer source pins")
    header.update(algorithm="exact rational Python box search with controlled Large thresholds",
                  variant_order=VARIANTS, source_hashes=sources, frozen_report_hashes=REPORT_PINS,
                  python_optimize=sys.flags.optimize, seed_policy="supplied translation on own rows",
                  thresholds=dict(whole="zero", restart="zero", share="running global lower bound"))
    trials = []
    first = {}
    python = [sys.executable, "-B"]
    if sys.flags.optimize:
        python.append("-" + "O"*sys.flags.optimize)
    with output.open("x", encoding="utf-8") as stream:
        paired.write_record(stream, header)
        for case, variant, round_number in schedule(cases, rounds):
            command = [*python, str(SCRIPT), str(input_dir), "--worker",
                       case, variant, sources["threshold.py"]]
            if round_number is None:
                command.append("--untimed")
            trial = dict(kind="trial", case=case, variant=variant, round=round_number,
                         **paired.run_worker(command, timeout))
            if trial["status"] == "completed":
                deterministic = {k: v for k, v in trial["result"].items() if k != "timing"}
                key = case, variant
                trial["reproducible"] = (deterministic == first[key] if key in first else None)
                first.setdefault(key, deterministic)
            paired.write_record(stream, trial)
            trials.append(trial)

        # Never pass an answer or baseline witness to a benchmark subprocess.
        summary = audit(input_dir, pins, manifest, selected, sources, trials)
        worker_failures = sum(t["status"] != "completed" for t in trials)
        repeat_failures = sum(t.get("reproducible") is False for t in trials)
        failed = (worker_failures or repeat_failures or summary["validation_errors"]
                  or summary["validated_trials"] != len(trials))
        paired.write_record(stream, dict(kind="summary", status="failed" if failed else "verified",
                                         trials=len(trials), worker_failures=worker_failures,
                                         repeat_failures=repeat_failures, **summary))
    print(f"threshold: {'FAIL' if failed else 'PASS'}: "
          f"{summary['validated_trials']}/{len(trials)} trials validated; see {output}",
          file=sys.stderr if failed else sys.stdout)
    return int(bool(failed))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path)
    parser.add_argument("--rounds", default=6, type=int, help="timed rounds (0: one untimed pass)")
    parser.add_argument("--case", action="append", help="restrict to this pinned case, repeatable")
    parser.add_argument("--output", type=Path, help="new JSONL file (required)")
    parser.add_argument("--timeout", type=float, default=paired.DEFAULT_TIMEOUT,
                        help="worker timeout in seconds")
    parser.add_argument("--worker", nargs=3, help=argparse.SUPPRESS)
    parser.add_argument("--untimed", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    if args.worker:
        case, variant, driver_sha256 = args.worker
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", case) or variant not in VARIANTS:
            parser.error("invalid worker case or variant")
        print(json.dumps(worker(args.input_dir, case, variant, driver_sha256, timed=not args.untimed)))
        return 0
    if (args.output is None or args.rounds < 0 or not math.isfinite(args.timeout)
            or args.timeout <= 0 or args.untimed):
        parser.error("need --output, nonnegative --rounds and a positive finite --timeout")
    try:
        return run(args.input_dir.resolve(), args.rounds, args.output, args.timeout, args.case)
    except VALIDATION_ERRORS as exc:
        parser.exit(1, f"threshold: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
