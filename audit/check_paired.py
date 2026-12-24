#!/usr/bin/env python3
"""Audit the completed registration timing log offline, without running its workers.

Timed durations are observations, not reproducible proof data. Job selections,
labels, graph-test counts and depth bounds are recomputed; other search counters
are cross-checked, not reconstructed by replaying the measured box search.
"""

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass
from datetime import datetime, timedelta
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import re
from statistics import median
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from audit.check_localization import (
    CASES, SCRIPTS, decode, digest, geometry, integer, pinned_inputs,
    require, same, translation, window_groups,
)
from benchmarks.registration.verify import Registration, certify_depth_bound


VARIANTS = ("whole", "all", "large", "union", "core")
ROUNDS = len(VARIANTS)
SOURCES = ("paired.py", "depth.py", "localization.py", "clique.py", "replay.py",
           "inputs.sha256")
# The pin table is the offline trust anchor, not the copy in the trial header.
PIN_FILE_SHA256 = "ea08ef55056b04302c7f2165761ab7c0cd5dd6d7f1f3463e8d4b1c504631bc96"
EXTRA_BITS = 24
MAX_BOXES = 1_000_001
MAX_LEVEL = 256
NS_PER_S = 10**9
RESULT_FIELDS = (
    "n data_sha256 scale_denominator timing distance_metrics solves candidate_rows "
    "boxes_generated best_local_count supplied_count supplied_covered_ids centre2 "
    "covered_ids count retained_labels"
)


def fields(row, names, context):
    require(type(row) is dict, f"{context}: expected an object")
    keys = set(names.split())
    require(row.keys() == keys,
            f"{context}: unexpected or missing fields {row.keys() ^ keys}")


def match(row, context, **expected):
    for key, value in expected.items():
        require(key in row, f"{context}: missing {key}")
        same(row[key], value, f"{context}.{key}")


def int_field(row, name, minimum=0, maximum=None):
    n = row[name]
    require(type(n) is int and n >= minimum and (maximum is None or n <= maximum),
            f"{name}: invalid integer")
    return n


def jsonl(raw):
    records = []
    for i, line in enumerate(raw.splitlines(), 1):
        try:
            records.append(decode(line))
        except ValueError as exc:
            raise ValueError(f"JSONL line {i}: {exc}") from exc
    return records


def schedule(cases=CASES):
    """Yield serial identities (case, variant, timed round or None)."""
    for r in range(ROUNDS):
        for case in cases:
            for variant in VARIANTS[r:] + VARIANTS[:r]:
                yield case, variant, r + 1
    for case in cases:
        for variant in VARIANTS:
            yield case, variant, None


def check_header(row, cases, pins, sources):
    fields(row, "kind schema algorithm started_utc case_order variant_order rounds "
                "worker_timeout_s python_hash_seed pins source_hashes environment", "metadata")
    match(row, "metadata", kind="metadata", schema=1, algorithm="exact rational Python box search",
          case_order=list(cases), variant_order=list(VARIANTS), rounds=ROUNDS,
          python_hash_seed="0", pins=pins, source_hashes=sources)
    started = row["started_utc"]
    require(type(started) is str and datetime.fromisoformat(started).utcoffset() == timedelta(0),
            "metadata.started_utc: expected a UTC datetime")
    seconds = row["worker_timeout_s"]
    require(type(seconds) in (int, Fraction) and seconds > 0,
            "metadata.worker_timeout_s: expected a positive finite duration")
    env = row["environment"]
    text = "python implementation system release machine".split()
    fields(env, " ".join(text + ["cpu_model", "logical_cpus", "affinity"]), "environment")
    require(all(type(env[k]) is str and env[k] for k in text), "environment: missing host details")
    require(env["cpu_model"] is None or type(env["cpu_model"]) is str, "environment.cpu_model")
    logical = env["logical_cpus"]
    if logical is not None:
        int_field(env, "logical_cpus", 1)
    cpus = env["affinity"]
    if cpus is not None:
        require(type(cpus) is list and cpus and all(type(i) is int and i >= 0 for i in cpus)
                and cpus == sorted(set(cpus)) and (logical is None or len(cpus) <= logical),
                "environment.affinity: expected sorted distinct CPU indices")
    return seconds * NS_PER_S


def check_envelope(trial, identity, timeout_ns):
    case, variant, round_number = identity
    counts_only = round_number is None
    require(type(trial) is dict, "trial: expected an object")
    match(trial, "trial identity", kind="trial", case=case, variant=variant,
          round=round_number, instrumented=counts_only)
    # Fail closed on timeouts, worker errors, and unknown status values even if
    # the summary claims no failures. Check the success schema only on success.
    require(trial.get("status") == "completed", f"worker status: {trial.get('status')!r}")
    fields(trial, "kind case variant round instrumented status subprocess_wall_ns "
                  "returncode stderr result reproducible", "trial")
    match(trial, "completed trial", returncode=0, stderr="")
    elapsed = int_field(trial, "subprocess_wall_ns", 1)
    # A conservative acceptance condition for this run, not a model of
    # subprocess.run's timeout: process creation/cleanup can overrun its limit.
    require(elapsed <= timeout_ns, "completed launch exceeds recorded timeout budget")
    result = trial["result"]
    fields(result, RESULT_FIELDS, "result")
    if counts_only:
        match(result, "counts-only trial", timing=None)
        require(type(result["distance_metrics"]) is dict, "missing instrumentation")
    else:
        match(result, "timed trial", distance_metrics=None)
        timing = result["timing"]
        fields(timing, "wall_ns process_ns", "timing")
        wall = int_field(timing, "wall_ns", 1, elapsed)
        int_field(timing, "process_ns", 1, wall)
    return result


def check_repeat(trial, identity, baseline):
    key = identity[:2]
    result = {k: v for k, v in trial["result"].items()
              if k not in ("timing", "distance_metrics")}
    if key in baseline:
        same(result, baseline[key], "deterministic repeat")
        same(trial["reproducible"], True, "repeat flag")
    else:
        same(trial["reproducible"], None, "first-repeat flag")
        baseline[key] = result


def ordered_rows(rows, name):
    require(type(rows) is list and all(type(row) is dict for row in rows),
            f"{name}: expected an array of objects")
    same([row["id"] for row in rows], list(CASES), f"{name} case IDs/order")
    return rows


def scaled_geometry(raw, meta):
    labels, points, base, radius, supplied, reference = geometry(decode(raw), meta)
    # The localization loader may also clear denominators for its radius
    # margin. Recover the minimal nominal scale before adding the grid bits.
    scale = lcm(radius.denominator, *(x.denominator for x in supplied),
                *(base // gcd(base, x) for point in points for x in point)) << EXTRA_BITS
    points = tuple(tuple(integer(Fraction(x * scale, base)) for x in p) for p in points)
    r = integer(radius * scale)
    seed2 = tuple(integer(2 * scale * x) for x in supplied)
    same(hits2(labels, points, r, seed2), reference, "seed/reference IDs")
    return labels, points, scale, r, supplied, seed2, reference


def hits2(labels, points, radius, centre2):
    limit = (2 * radius)**2
    a, b, c = centre2
    return sorted(label for label, (x, y, z) in zip(labels, points, strict=True)
                  if (2*x-a)**2 + (2*y-b)**2 + (2*z-c)**2 <= limit)


def peel_core(points, diameter, degree):
    """Exact diameter graph via raw-coordinate sweep; iterated queue peeling."""
    graph = [set() for _ in points]
    order = sorted(range(len(points)), key=lambda i: points[i][0])
    start = edges = 0
    limit = diameter**2
    for end, i in enumerate(order):
        x, y, z = points[i]
        while x - points[order[start]][0] > diameter:
            start += 1
        for k in range(start, end):
            j = order[k]
            u, v, w = points[j]
            if (x-u)**2 + (y-v)**2 + (z-w)**2 <= limit:
                graph[i].add(j)
                graph[j].add(i)
                edges += 1
    active = set(order)
    pending = deque(i for i in order if len(graph[i]) < degree)
    while pending:
        i = pending.popleft()
        active.remove(i)
        for j in graph[i] & active:
            graph[j].remove(i)
            if len(graph[j]) == degree - 1:
                pending.append(j)
    return tuple(i for i in range(len(points)) if i in active), edges


def graph_test_count(points, diameter):
    """Count the worker's distance tests by sweeping cell coordinates.

    Two rows are tested exactly once if their floor quotients differ by at
    most one on every axis. These counts do not build the audit graph.
    """
    width = max(1, diameter)
    order = sorted((x // width, y // width, z // width) for x, y, z in points)
    start = count = 0
    for end, (x, y, z) in enumerate(order):
        while x - order[start][0] > 1:
            start += 1
        for i in range(start, end):
            _, v, w = order[i]
            count += abs(y-v) <= 1 and abs(z-w) <= 1
    return count


def enumerate_jobs(labels, points, radius, c):
    tree, _ = window_groups(points, radius)
    leaves = tuple(leaf for x in tree for y in x for leaf in y)
    large = tuple(leaf for leaf in leaves if len(leaf) > c)
    retained = set().union(*large)
    union = tuple(i for i in range(len(points)) if i in retained)
    core, edges = peel_core(points, 2 * radius, c)
    # Producer leaves are in increasing label order; the merged variants
    # preserve the order of proposal rows instead.
    def ordered(jobs):
        return tuple(tuple(sorted(job, key=labels.__getitem__)) for job in jobs)

    return dict(whole=(tuple(range(len(points))),), all=ordered(leaves), large=ordered(large),
                union=(union,) if union else (), core=(core,) if core else ()), edges


@dataclass(frozen=True)
class Jobs:
    labels: tuple
    candidate_rows: int
    active_roots: int
    split_roots: int
    split_root_tests: int
    midpoint_leaves: int
    midpoint_leaf_tests: int
    min_child_split_size: int
    max_split_size: int
    improvement_budget: int


def job_stats(jobs, labels, points, radius, reference, optimum):
    reference = set(reference)
    keys = tuple(frozenset(labels[i] for i in job) for job in jobs)
    active = splits = split_tests = midpoint_leaves = leaf_tests = budget = max_split_size = 0
    min_child_split_size = optimum + 1
    for job, members in zip(jobs, keys, strict=True):
        size = len(job)
        initial = len(members & reference)
        budget += min(size, optimum) - initial
        if initial == size:
            continue
        active += 1
        coords = tuple(points[i] for i in job)
        # The root is enlarged by r at each endpoint, so r cancels in
        # the doubled root midpoint. Only these first decisions are replayed.
        midpoint2 = tuple(min(axis) + max(axis) for axis in zip(*coords))
        root_count = len(hits2(range(size), coords, radius, midpoint2))
        if root_count == size:
            midpoint_leaves += 1
            leaf_tests += size
        else:
            splits += 1
            split_tests += size
            max_split_size = max(max_split_size, size)
            min_child_split_size = min(min_child_split_size, 1 + max(initial, root_count))
    return Jobs(keys, sum(map(len, keys)), active, splits, split_tests,
                midpoint_leaves, leaf_tests, min_child_split_size, max_split_size, budget)


def check_counters(result, jobs, n, optimum, graph_tests, whole_midpoints=None):
    solves, rows = len(jobs.labels), jobs.candidate_rows
    match(result, "selected jobs", solves=solves, candidate_rows=rows)
    boxes = int_field(result, "boxes_generated", solves, solves * MAX_BOXES)
    splits, parity = divmod(boxes - solves, 2)
    require(not parity and jobs.split_roots <= splits <= jobs.split_roots * (MAX_BOXES // 2),
            "inconsistent binary box counts for selected jobs")
    metrics = result["distance_metrics"]
    if metrics is None:
        return
    fields(metrics, "box_candidate_calls box_distance_tests covered_calls point_distance_tests"
           + (" graph_distance_tests" if graph_tests is not None else ""), "instrumentation")
    match(metrics, "instrumentation", box_candidate_calls=2*splits)
    if graph_tests is not None:
        match(metrics, "instrumentation", graph_distance_tests=graph_tests)

    # Each split tests one midpoint and tests the same parent rows twice
    # against child boxes. Only terminal tests after a strict improvement
    # add midpoint calls beyond those splits. With s splits in one tree there
    # are s+1 leaves, including any pruned without testing a midpoint.
    mids = int_field(metrics, "covered_calls", 2 + 2*solves) - 2 - 2*solves
    leaves_tested = mids - splits
    require(jobs.midpoint_leaves <= leaves_tested
            <= min(splits + jobs.active_roots, jobs.improvement_budget),
            "inconsistent midpoint calls for selected jobs")
    if whole_midpoints is not None:
        same(mids, whole_midpoints, "whole midpoint calls vs depth report")
    box_tests, parity = divmod(int_field(metrics, "box_distance_tests"), 2)
    extra_splits = splits - jobs.split_roots
    require(not parity and jobs.split_root_tests + extra_splits * jobs.min_child_split_size <= box_tests
            <= jobs.split_root_tests + extra_splits * jobs.max_split_size,
            "inconsistent box distance tests for selected jobs")
    leaf_tests = int_field(metrics, "point_distance_tests") - 2*n - 2*rows - box_tests
    extra_leaves = leaves_tested - jobs.midpoint_leaves
    require(jobs.midpoint_leaf_tests + extra_leaves <= leaf_tests
            <= jobs.midpoint_leaf_tests + extra_leaves * min(optimum, jobs.max_split_size),
            "inconsistent point distance tests for selected jobs")


def check_depth_replay(row, points, radius, scale, initial, optimum):
    fields(row, "root_lower_scaled root_upper_scaled split_rule priority witness_rule "
                "limits initial_depth boxes_generated boxes_split boxes_pruned_on_generation "
                "boxes_pruned_on_pop boxes_pruned_after_midpoint max_generated_upper_bound "
                "max_split_upper_bound max_terminal_upper_bound max_tree_depth "
                "max_frontier_size midpoints_tested witness_improvements terminal_boxes "
                "unsettled_boxes trace_encoding trace_sha256 scale_denominator extra_scale_bits",
           "depth upper-bound replay")
    n = len(points)
    splits = int_field(row, "boxes_split", 0, MAX_BOXES // 2)
    prunes = [int_field(row, f"boxes_pruned_{stage}", 0, splits + 1)
              for stage in ("on_generation", "on_pop", "after_midpoint")]
    int_field(row, "max_tree_depth", int(splits > 0), min(MAX_LEVEL, splits))
    int_field(row, "max_frontier_size", 1, splits + 1)
    int_field(row, "witness_improvements", max(prunes[-1], int(optimum > initial)),
              min(splits + prunes[-1], optimum - initial))
    match(row, "depth upper-bound replay",
          root_lower_scaled=[str(min(axis) - radius) for axis in zip(*points)],
          root_upper_scaled=[str(max(axis) + radius) for axis in zip(*points)],
          limits=dict(max_boxes=MAX_BOXES, max_tree_depth=MAX_LEVEL),
          initial_depth=initial, boxes_generated=2*splits + 1, terminal_boxes=splits + 1,
          midpoints_tested=splits + prunes[-1], max_generated_upper_bound=n,
          max_split_upper_bound=n if splits else 0, max_terminal_upper_bound=optimum,
          unsettled_boxes=0, scale_denominator=str(scale), extra_scale_bits=EXTRA_BITS)
    require(sum(prunes) == splits + 1, "depth replay: incomplete tree")
    require(type(row["trace_sha256"]) is str and re.fullmatch(r"[a-f0-9]{64}", row["trace_sha256"]),
            "depth replay: invalid trace hash")
    require(all(type(row[k]) is str and row[k]
                for k in ("split_rule", "priority", "witness_rule", "trace_encoding")),
            "depth replay: missing algorithm description")


@dataclass(frozen=True)
class Case:
    labels: list
    points: tuple
    scale: int
    radius: int
    seed2: tuple
    reference: list
    checksum: str
    optimum: int
    depth_centre2: tuple
    depth_ids: list
    depth_boxes: int
    depth_midpoints: int
    jobs: dict
    union: list
    graph_tests: int


def bind_case(raw, meta, checksum, depth, verification):
    fields(depth, "id n data_sha256 radius supplied_translation supplied_count reference_ids_match "
                  "supplied_covered_ids maximum_depth witness_translation witness_covered_ids "
                  "upper_bound_replay", "depth report")
    fields(verification, "id n data_sha256 supplied_count maximum_depth depth_certificate edges "
                         "clique_size mean_count clique_certificate", "independent verify report")
    labels, points, scale, radius, supplied, seed2, reference = scaled_geometry(raw, meta)
    witness = translation(depth["witness_translation"])
    centre2 = tuple(integer(2 * scale * x) for x in witness)
    ids = hits2(labels, points, radius, centre2)
    optimum, initial = len(ids), len(reference)
    require(optimum > 0 and optimum >= initial, "depth witness does not improve or tie seed")
    common = dict(n=len(points), data_sha256=checksum, supplied_count=initial,
                  maximum_depth=optimum)
    match(depth, "depth report", **common, radius=str(Fraction(radius, scale)),
          supplied_translation=list(map(str, supplied)), supplied_covered_ids=reference,
          reference_ids_match=True, witness_covered_ids=ids)
    replay = depth["upper_bound_replay"]
    check_depth_replay(replay, points, radius, scale, initial, optimum)

    # Rebuild the independent DFS certificate; do not infer an upper bound
    # from the existence of the measured witness or from its trace digest.
    divisor = 1 << EXTRA_BITS
    certificate_input = Registration(tuple(tuple(x // divisor for x in p) for p in points),
                                     scale // divisor, radius // divisor, supplied,
                                     tuple(reference), checksum)
    certificate = certify_depth_bound(certificate_input, optimum)
    match(verification, "independent depth verification", **common, depth_certificate=certificate)

    jobs, edges = enumerate_jobs(labels, points, radius, initial)
    match(verification, "independent depth verification", edges=edges)
    clique_size = int_field(verification, "clique_size", optimum, len(points))
    int_field(verification, "mean_count", 0, optimum)
    clique = verification["clique_certificate"]
    fields(clique, "core_size core_degree nodes branches explicit_colors", "clique certificate")
    int_field(clique, "core_size", 0, len(points))
    int_field(clique, "core_degree", 0, clique_size)
    int_field(clique, "explicit_colors")
    nodes = int_field(clique, "nodes", 1)
    match(clique, "clique certificate", branches=nodes - 1)
    stats = {variant: job_stats(rows, labels, points, radius, reference, optimum)
             for variant, rows in jobs.items()}
    # For strictly better solutions, each variant must retain at least
    # one job containing the exact depth-report witness.
    if optimum > initial:
        for variant, info in stats.items():
            require(any(job.issuperset(ids) for job in info.labels), f"{variant}: lost depth witness")
    union = [labels[i] for job in jobs["union"] for i in job]
    return Case(labels, points, scale, radius, seed2, reference, checksum, optimum, centre2, ids,
                replay["boxes_generated"], replay["midpoints_tested"], stats, union,
                graph_test_count(points, 2 * radius))


def check_result(result, case, variant):
    centre2 = result["centre2"]
    require(type(centre2) is list and len(centre2) == 3 and all(type(x) is int for x in centre2),
            "invalid doubled centre")
    ids = hits2(case.labels, case.points, case.radius, centre2)
    initial = len(case.reference)
    match(result, "result", n=len(case.points), data_sha256=case.checksum,
          scale_denominator=str(case.scale), supplied_count=initial,
          supplied_covered_ids=case.reference, count=len(ids), covered_ids=ids,
          retained_labels=case.union if variant == "union" else None)
    same(len(ids), case.optimum, "winner vs verified depth")
    if len(ids) == initial:
        same(centre2, list(case.seed2), "seed retained on tie")

    jobs = case.jobs[variant]
    if jobs.labels:
        witnesses = tuple(map(set, (case.reference, case.depth_ids, ids)))
        lower = max(len(job & witness) for job in jobs.labels for witness in witnesses)
        upper = min(case.optimum, max(map(len, jobs.labels)))
        local = int_field(result, "best_local_count", max(1, lower), upper)
        if local > initial:
            require(any(job.issuperset(ids) for job in jobs.labels),
                    "no selected job can witness the local improvement")
    else:
        same(result["best_local_count"], None, "local count without solves")
        local = 0
    same(len(ids), max(initial, local), "rescored winner vs local/seed maximum")
    if variant == "whole":
        match(result, "whole vs depth report", centre2=list(case.depth_centre2),
              boxes_generated=case.depth_boxes)
    check_counters(result, jobs, len(case.points), case.optimum,
                   case.graph_tests if variant == "core" else None,
                   case.depth_midpoints if variant == "whole" else None)


def check_trials(trials, cases, timeout_ns):
    baseline = {}
    grouped = defaultdict(list)
    expected = list(schedule(cases))
    same(len(trials), len(expected), "serial trial count")
    for index, (identity, trial) in enumerate(zip(expected, trials, strict=True), 1):
        case, variant, round_number = identity
        try:
            result = check_envelope(trial, identity, timeout_ns)
            check_repeat(trial, identity, baseline)
            check_result(result, cases[case], variant)
            grouped[case, variant].append(result)
        except (ValueError, KeyError, TypeError, ArithmeticError) as exc:
            raise ValueError(f"trial {index} ({case}/{variant}, round {round_number}): {exc}") from exc
    return grouped


def check_summary(summary, trial_count, optima, depth_hash):
    same(summary, dict(kind="summary", status="verified", trials=trial_count, worker_failures=0,
                       repeat_failures=0, validated_trials=trial_count, validation_errors=[],
                       verified_optima=optima, depth_report_sha256=depth_hash), "summary")


def audit(input_dir, trials_bytes):
    records = jsonl(trials_bytes)
    same(len(records), 2 + len(CASES) * len(VARIANTS) * (ROUNDS + 1), "JSONL record count")
    header, *trials, summary = records
    sources = {name: digest((SCRIPTS / name).read_bytes()) for name in SOURCES}
    same(sources["inputs.sha256"], PIN_FILE_SHA256, "frozen pin file SHA-256")
    inputs, pins = pinned_inputs(input_dir, SCRIPTS / "inputs.sha256")
    manifest = ordered_rows(decode(inputs["manifest.json"]), "manifest")
    timeout_ns = check_header(header, CASES, pins, sources)

    reports = SCRIPTS / "results"
    depth_bytes = (reports / "depth.json").read_bytes()
    verify_bytes = (reports / "verify.json").read_bytes()
    depth, verified = map(decode, (depth_bytes, verify_bytes))
    dhash = digest(depth_bytes)
    fields(depth, "manifest_sha256 script_sha256 command cases", "depth report")
    fields(verified, "status manifest_sha256 script_sha256 report_sha256 cases", "verify report")
    match(depth, "depth report bindings", manifest_sha256=pins["manifest.json"],
          script_sha256=sources["depth.py"],
          command=f"python3 -B depth.py INPUT_DIR --max-boxes {MAX_BOXES} --max-tree-depth {MAX_LEVEL}")
    match(verified, "independent verify report bindings", status="verified",
          manifest_sha256=pins["manifest.json"],
          script_sha256={k: sources[k] for k in ("depth.py", "clique.py")}
          | {"verify.py": digest((SCRIPTS / "verify.py").read_bytes())},
          report_sha256={"depth": dhash, "clique": digest((reports / "clique.json").read_bytes())})
    cases = {}
    for case, meta, d, v in zip(CASES, manifest, ordered_rows(depth["cases"], "depth report"),
                                ordered_rows(verified["cases"], "verify report"), strict=True):
        try:
            name = case + ".json"
            cases[case] = bind_case(inputs[name], meta, pins[name], d, v)
        except (ValueError, KeyError, TypeError, ArithmeticError) as exc:
            raise ValueError(f"{case}: {exc}") from exc
    grouped = check_trials(trials, cases, timeout_ns)
    optima = {key: case.optimum for key, case in cases.items()}
    check_summary(summary, len(trials), optima, dhash)
    return grouped, optima, {"trials": digest(trials_bytes), "manifest": pins["manifest.json"],
                             "depth": dhash, "verify": digest(verify_bytes)}


def print_results(grouped, optima, hashes):
    n = sum(map(len, grouped.values()))
    print(f"PASS: {n} successful trials ({ROUNDS} timed rounds + one counts-only run); "
          f"verified depths: {', '.join(f'{case}={k}' for case, k in optima.items())}")
    for name, checksum in hashes.items():
        print(f"{name} sha256 {checksum}")
    print("Wall/CPU: median [min..max] ms; ratios are variant/whole medians. "
          "Counters are from the separate counts-only run.")
    print(f"{'case':12} {'job':5} {'wall ms':>23} {'CPU ms':>23} {'wall/CPU ratio':>15} "
          f"{'solves':>6} {'rows':>6} {'boxes':>8} {'box calls/tests':>17} "
          f"{'cover calls/tests':>18} {'graph tests':>11}")
    for case in optima:
        whole = [r["timing"] for r in grouped[case, "whole"][:-1]]
        for variant in VARIANTS:
            *timed, counted = grouped[case, variant]
            timing = []
            ratios = []
            for key in ("wall_ns", "process_ns"):
                samples = [r["timing"][key] for r in timed]
                mid = median(samples)
                timing.append(f"{mid/1e6:.2f} [{min(samples)/1e6:.2f}..{max(samples)/1e6:.2f}]")
                ratios.append(mid / median([r[key] for r in whole]))
            metrics = counted["distance_metrics"]
            box = f"{metrics['box_candidate_calls']}/{metrics['box_distance_tests']}"
            cover = f"{metrics['covered_calls']}/{metrics['point_distance_tests']}"
            ratio = f"{ratios[0]:.3f}/{ratios[1]:.3f}"
            print(f"{case:12} {variant:5} {timing[0]:>23} {timing[1]:>23} {ratio:>15} "
                  f"{counted['solves']:6} {counted['candidate_rows']:6} "
                  f"{counted['boxes_generated']:8} {box:>17} {cover:>18} "
                  f"{metrics.get('graph_distance_tests', '-'):>11}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    parser.add_argument("trials", type=Path, metavar="TRIALS.jsonl")
    args = parser.parse_args(argv)
    try:
        result = audit(args.input_dir, args.trials.read_bytes())
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"paired audit failed: {exc}\n")
    print_results(*result)


if __name__ == "__main__":
    main()
