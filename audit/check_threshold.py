#!/usr/bin/env python3
"""Verify the seven-case threshold benchmark offline. No workers are run.

    python3 -B audit/check_threshold.py INPUT_DIR LOG

The archive must contain six timed rounds. --smoke accepts only a single
untimed pass; it reports no timing statistics. Timings are observations, not
proof data. The old paired run is used only for deterministic controls.
"""

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass
from datetime import datetime, timedelta
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = Path("benchmarks/registration")
PAIRED_LOG = Path("timings/paired-2026-12-22.jsonl")
PAIRED_SHA256 = "00ce1e275fcfd756cbc76be1cfe50a53adef13a8bd669981d52cd643d12eccda"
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
THRESHOLD_SOURCES = ("threshold.py", "test_threshold.py")
VARIANTS = ("whole", "restart", "share")
ROUNDS = 6
MAX_BOXES = 1_000_001
MAX_LEVEL = 256
NS_PER_S = 10**9
ERRORS = (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError)


def require(condition, context):
    if not condition:
        raise ValueError(context)


def equal(actual, expected, context):
    """Strict JSON comparison, including the distinction between int and bool."""
    require(type(actual) is type(expected), f"{context}: wrong type")
    if type(expected) is dict:
        require(actual.keys() == expected.keys(),
                f"{context}: missing or extra fields {actual.keys() ^ expected.keys()}")
        for key in expected:
            equal(actual[key], expected[key], f"{context}.{key}")
    elif type(expected) is list:
        require(len(actual) == len(expected), f"{context}: wrong length")
        for i, (a, b) in enumerate(zip(actual, expected, strict=True)):
            equal(a, b, f"{context}[{i}]")
    else:
        require(actual == expected, f"{context}: {actual!r} != {expected!r}")


def fields(row, names, context):
    require(type(row) is dict, f"{context}: expected an object")
    keys = set(names.split())
    require(row.keys() == keys,
            f"{context}: missing or extra fields {row.keys() ^ keys}")


def integer(value, low, high, context):
    require(type(value) is int and low <= value <= high, f"{context}: invalid integer")
    return value


def pinned_bytes(path, checksum):
    raw = path.read_bytes()
    equal(sha256(raw).hexdigest(), checksum, f"{path.name} SHA-256")
    return raw


def check_header(header, cases, pins, sources, *, smoke):
    fields(header, "kind schema algorithm case_order variant_order rounds "
                   "worker_timeout_s started_utc python_hash_seed source_hashes pins "
                   "environment frozen_report_hashes python_optimize seed_policy thresholds",
           "header")
    expected = dict(
        kind="metadata", schema=1,
        algorithm="exact rational Python box search with controlled Large thresholds",
        case_order=list(cases), variant_order=list(VARIANTS), rounds=0 if smoke else ROUNDS,
        python_hash_seed="0", source_hashes=sources, pins=pins, frozen_report_hashes=REPORT_PINS,
        seed_policy="supplied translation on own rows",
        thresholds=dict(whole="zero", restart="zero", share="running global lower bound"),
    )
    for key, value in expected.items():
        equal(header[key], value, f"header.{key}")
    stamp = header["started_utc"]
    require(type(stamp) is str and datetime.fromisoformat(stamp).utcoffset() == timedelta(0),
            "header.started_utc: expected a UTC datetime")
    timeout = header["worker_timeout_s"]
    require(type(timeout) in (int, Fraction) and timeout > 0,
            "header.worker_timeout_s: expected a positive finite duration")
    integer(header["python_optimize"], 0, 2, "header.python_optimize")
    env = header["environment"]
    text = "python implementation system release machine"
    fields(env, text + " cpu_model logical_cpus affinity", "environment")
    require(all(type(env[k]) is str and env[k] for k in text.split()),
            "environment: missing host details")
    require(env["cpu_model"] is None or type(env["cpu_model"]) is str, "environment.cpu_model")
    logical, cpus = env["logical_cpus"], env["affinity"]
    require(logical is None or (type(logical) is int and logical > 0), "environment.logical_cpus")
    require(cpus is None or (type(cpus) is list and cpus
                            and all(type(i) is int and i >= 0 for i in cpus)
                            and cpus == sorted(set(cpus))
                            and (logical is None or len(cpus) <= logical)),
            "environment.affinity: expected sorted distinct CPU indices")
    return timeout * NS_PER_S


def schedule(cases, *, smoke):
    for index in range(1 if smoke else ROUNDS):
        for case in cases:
            for position in range(len(VARIANTS)):
                yield case, VARIANTS[(position + index) % len(VARIANTS)], None if smoke else index + 1


def check_trials(trials, expected, timeout_ns, *, smoke):
    """Match every repeat to the same independent reconstruction, not to the log's first row."""
    cases = tuple(dict.fromkeys(case for case, _ in expected))
    identities = list(schedule(cases, smoke=smoke))
    equal(len(trials), len(identities), "serial trial count")
    grouped = defaultdict(list)
    for index, (row, (case, variant, round_number)) in enumerate(zip(trials, identities, strict=True), 1):
        where = f"trial {index} ({case}/{variant}, round {round_number})"
        fields(row, "kind case variant round status returncode stderr subprocess_wall_ns "
                    "result reproducible", where)
        key = case, variant
        envelope = dict(kind="trial", case=case, variant=variant, round=round_number,
                        status="completed", returncode=0, stderr="",
                        reproducible=True if key in grouped else None)
        for name, value in envelope.items():
            equal(row[name], value, f"{where}.{name}")
        # A conservative acceptance condition, not an assertion that the
        # child-process timeout bounds OS launch and cleanup overhead.
        elapsed = integer(row["subprocess_wall_ns"], 1, timeout_ns, f"{where}.subprocess_wall_ns")
        result = row["result"]
        fields(result, " ".join(expected[key]) + " timing", f"{where}.result")
        timing = result["timing"]
        if round_number is None:
            equal(timing, None, f"{where}.timing")
        else:
            fields(timing, "wall_ns process_ns", f"{where}.timing")
            wall = integer(timing["wall_ns"], 1, elapsed, f"{where}.timing.wall_ns")
            integer(timing["process_ns"], 1, wall, f"{where}.timing.process_ns")
        equal({k: v for k, v in result.items() if k != "timing"}, expected[key], f"{where}.result")
        grouped[key].append(timing)
    return grouped


def check_summary(summary, trials, optima):
    equal(summary, dict(kind="summary", status="verified", trials=trials, worker_failures=0,
                        repeat_failures=0, validated_trials=trials, validation_errors=[],
                        verified_optima=optima), "summary")


def hits(rows, radius, centre2):
    a, b, c = centre2
    lim = 4 * radius**2
    return sorted(label for label, x, y, z in rows
                  if (2*x-a)**2 + (2*y-b)**2 + (2*z-c)**2 <= lim)


def intersecting(rows, lo, hi, radius_squared):
    """Squared Euclidean distance to a closed box, by coordinate clamping."""
    a, b, c = lo
    d, e, f = hi
    return tuple(row for row in rows
                 if (max(a-row[1], row[1]-d, 0)**2 + max(b-row[2], row[2]-e, 0)**2
                     + max(c-row[3], row[3]-f, 0)**2) <= radius_squared)


@dataclass(frozen=True)
class Search:
    initial: int
    centre2: tuple
    labels: list
    terminal_upper: int
    boxes: int
    trace: str


def replay_search(rows, radius, seed2, incoming, *, max_boxes=MAX_BOXES, max_level=MAX_LEVEL):
    """Exhaust an integer box tree with FIFO buckets keyed by candidate count.

    Each split covers its parent by two closed children. Every possible hit
    in a child survives its distance test. A terminal box proves only its
    own upper bound; an incoming score is never a witness on these rows.
    """
    require(rows and radius >= 0 and type(incoming) is int and incoming >= 0
            and max_boxes >= 1 and max_level >= 0, "invalid box search inputs")
    axes = tuple(zip(*(row[1:] for row in rows), strict=True))
    lo = tuple(min(v) - radius for v in axes)
    hi = tuple(max(v) + radius for v in axes)
    limit = radius**2
    best_centre, best_labels = seed2, hits(rows, radius, seed2)
    initial = len(best_labels)
    buckets = {len(rows): deque([(1, lo, hi, rows)])}
    boxes = 1
    leaves = terminal_upper = 0
    trace = sha256()

    def event(action, path, bound):
        nonlocal leaves, terminal_upper
        trace.update(f"{action} {path} {bound} {len(best_labels)}\n".encode("ascii"))
        if action != "split":
            leaves += 1
            terminal_upper = max(terminal_upper, bound)

    while buckets:
        upper = max(buckets)
        active = buckets[upper]
        path, lo, hi, candidates = active.popleft()
        if not active:
            del buckets[upper]
        if upper <= max(incoming, len(best_labels)):
            event("on_pop", path, upper)
            continue
        mid2 = tuple(a + b for a, b in zip(lo, hi, strict=True))
        sample = hits(candidates, radius, mid2)
        if len(sample) > len(best_labels):
            best_centre, best_labels = mid2, sample
        floor = max(incoming, len(best_labels))
        if upper <= floor:
            event("after_midpoint", path, upper)
            continue
        if path.bit_length() - 1 >= max_level or boxes + 2 > max_boxes:
            raise ArithmeticError("search limit reached at an unsettled box")
        width = tuple(b - a for a, b in zip(lo, hi, strict=True))
        axis = max(range(3), key=width.__getitem__)
        if width[axis] < 2:
            raise ArithmeticError("integer grid exhausted at an unsettled box")
        mid = mid2[axis] // 2
        left_hi, right_lo = list(hi), list(lo)
        left_hi[axis] = right_lo[axis] = mid
        event("split", path, upper)
        boxes += 2
        for child, a, b in ((path << 1, lo, tuple(left_hi)), ((path << 1) | 1, tuple(right_lo), hi)):
            survivors = intersecting(candidates, a, b, limit)
            count = len(survivors)
            if count > floor:
                buckets.setdefault(count, deque()).append((child, a, b, survivors))
            else:
                event("on_generation", child, count)

    equal(hits(rows, radius, best_centre), best_labels, "local witness full rescan")
    require(boxes == 2*leaves - 1 and len(best_labels) <= terminal_upper <= max(incoming, len(best_labels)),
            "inconsistent terminal partition")
    return Search(initial, best_centre, best_labels, terminal_upper, boxes, trace.hexdigest())


def large_jobs(tree, rows, seed_score):
    """Keep ordered x/y/z leaves with >c rows; each leaf is sorted by label."""
    return tuple(tuple(sorted((rows[i] for i in leaf), key=lambda row: row[0]))
                 for x in tree for y in x for leaf in y if len(leaf) > seed_score)


def replay_variant(rows, radius, seed2, selected, sharing, scale, checksum, optimum):
    seed_labels = hits(rows, radius, seed2)
    centre2, incumbent = seed2, len(seed_labels)
    jobs = []
    for job in selected:
        incoming = incumbent if sharing else 0
        local = replay_search(job, radius, seed2, incoming)
        score = len(local.labels)
        order = json.dumps([r[0] for r in job], separators=(",", ":")).encode("ascii")
        jobs.append(dict(rows=len(job), ordered_labels_sha256=sha256(order).hexdigest(),
                         incoming_threshold=incoming, local_initial_score=local.initial,
                         local_witness_score=score, local_witness_centre2=list(local.centre2),
                         terminal_upper_bound=local.terminal_upper, boxes_generated=local.boxes,
                         trace_sha256=local.trace))
        if score > incumbent:
            centre2, incumbent = local.centre2, score
    covered = hits(rows, radius, centre2)
    equal(incumbent, optimum, "winning seed/local count vs independently certified optimum")
    equal(len(covered), optimum, "global witness rescan vs independently certified optimum")
    return dict(n=len(rows), data_sha256=checksum, scale_denominator=str(scale),
                solves=len(jobs), candidate_rows=sum(j["rows"] for j in jobs),
                boxes_generated=sum(j["boxes_generated"] for j in jobs),
                best_local_witness_count=max((j["local_witness_score"] for j in jobs), default=None),
                supplied_count=len(seed_labels), supplied_covered_ids=seed_labels,
                centre2=list(centre2), covered_ids=covered, count=len(covered), jobs=jobs)


def check_paired_controls(replayed, previous):
    bindings = {"whole": "whole", "restart": "large"}
    for (case, variant), result in replayed.items():
        if variant not in bindings:
            continue
        legacy = bindings[variant]
        projection = {k: v for k, v in result.items() if k not in ("jobs", "best_local_witness_count")}
        projection["best_local_count"] = result["best_local_witness_count"]
        group = previous[case, legacy]
        # The paired audit has already checked schedule, schema and success.
        for index, row in enumerate(group, 1):
            deterministic = {k: v for k, v in row.items()
                             if k not in ("timing", "distance_metrics", "retained_labels")}
            equal(deterministic, projection, f"{case}/{variant} vs archived paired {legacy} record {index}")


def independent_helpers(root):
    # Resolve relative to the project, even when this file runs from scratch.
    # Never add the benchmark producer directory to sys.path.
    sys.path.insert(0, str(root))
    try:
        from audit import check_localization as local, check_paired as paired
    finally:
        sys.path.pop(0)
    for module, name in ((local, "check_localization"), (paired, "check_paired")):
        equal(Path(module.__file__).resolve(), (root / "audit" / f"{name}.py").resolve(),
              f"independent helper path ({name})")
    return local, paired


def audit(input_dir, log_raw, *, root=ROOT, smoke=False):
    root = root.resolve()
    benchmark = root / SCRIPTS
    # --- Frozen provenance and header -------------------------------------
    for name, pin in SOURCE_PINS.items():
        pinned_bytes(benchmark / name, pin)
    reports = {stage: pinned_bytes(benchmark / "results" / f"{stage}.json", pin)
               for stage, pin in REPORT_PINS.items()}
    paired_raw = pinned_bytes(benchmark / PAIRED_LOG, PAIRED_SHA256)
    # Before installation the two new files can live above the scratch audit
    # directory. Do not mix scratch and project files from a partial install.
    new_sources = benchmark
    if root != ROOT and not any((benchmark / name).exists() for name in THRESHOLD_SOURCES):
        new_sources = ROOT
    sources = SOURCE_PINS | {name: sha256((new_sources / name).read_bytes()).hexdigest()
                             for name in THRESHOLD_SOURCES}
    local, paired = independent_helpers(root)
    inputs, pins = local.pinned_inputs(input_dir, benchmark / "inputs.sha256")
    manifest = paired.ordered_rows(local.decode(inputs["manifest.json"]), "manifest")
    records = paired.jsonl(log_raw)
    cases = local.CASES
    mode = "smoke" if smoke else "six-round archive (use --smoke for untimed)"
    equal(len(records), 2 + len(cases)*len(VARIANTS)*(1 if smoke else ROUNDS), f"{mode} JSONL record count")
    header, *trials, summary = records
    timeout_ns = check_header(header, cases, pins, sources, smoke=smoke)

    # --- Independent optimum proof and immutable paired baseline ----------
    previous, optima, _ = paired.audit(input_dir, paired_raw)
    check_summary(summary, len(trials), optima)
    depth_rows = paired.ordered_rows(local.decode(reports["depth"])["cases"], "depth report")
    expected, unique, shares = {}, {}, {}
    for case, meta, depth in zip(cases, manifest, depth_rows, strict=True):
        try:
            filename = case + ".json"
            labels, points, scale, radius, _, seed2, reference = paired.scaled_geometry(inputs[filename], meta)
            rows = tuple((label, *point) for label, point in zip(labels, points, strict=True))
            initial = hits(rows, radius, seed2)
            equal(initial, reference, "supplied label rescan")
            tree, _ = local.window_groups(points, radius)
            selected = large_jobs(tree, rows, len(initial))
            unique[case] = len({row[0] for job in selected for row in job})
            for variant in VARIANTS:
                expected[case, variant] = replay_variant(
                    rows, radius, seed2, (rows,) if variant == "whole" else selected,
                    variant == "share", scale, pins[filename], optima[case],
                )
            depth_trace = depth["upper_bound_replay"]["trace_sha256"]
            equal(expected[case, "whole"]["jobs"][0]["trace_sha256"], depth_trace, "whole vs frozen trace")
            shares[case] = share_counts(expected[case, "share"], expected[case, "restart"])
        except ERRORS as exc:
            raise ValueError(f"{case}: {exc}") from exc
    check_paired_controls(expected, previous)
    timings = check_trials(trials, expected, timeout_ns, smoke=smoke)
    hashes = {"threshold log": sha256(log_raw).hexdigest(), "paired log": PAIRED_SHA256,
              "manifest": pins["manifest.json"], **REPORT_PINS,
              "threshold.py": sources["threshold.py"], "test_threshold.py": sources["test_threshold.py"]}
    return expected, timings, unique, shares, optima, hashes, header


def share_counts(result, restart):
    """(Root skips, root skips uncertified, all uncertified, witnessed below restart optimum)."""
    skips = uncertified_skips = uncertified = below = 0
    for job, control in zip(result["jobs"], restart["jobs"], strict=True):
        equal(job["ordered_labels_sha256"], control["ordered_labels_sha256"], "share vs restart job order")
        witness = job["local_witness_score"]
        bound = job["terminal_upper_bound"]
        optimum = control["local_witness_score"]
        equal(control["terminal_upper_bound"], optimum, "restart exact local bound")
        require(witness <= optimum <= bound, "restart optimum outside share local interval")
        skip = job["rows"] <= job["incoming_threshold"] and job["local_initial_score"] < job["rows"]
        if skip:
            equal(job["boxes_generated"], 1, "share threshold root skip")
        gap = bound > witness
        skips += skip
        uncertified_skips += skip and gap
        uncertified += gap
        below += witness < optimum
    return skips, uncertified_skips, uncertified, below


@dataclass(frozen=True)
class Timing:
    median: Fraction
    lo: int
    hi: int

    @classmethod
    def from_samples(cls, samples):
        ordered = sorted(samples)
        equal(len(ordered), ROUNDS, "statistics sample count")
        mid = len(ordered) // 2
        return cls(Fraction(ordered[mid-1] + ordered[mid], 2), ordered[0], ordered[-1])

    def show(self):
        numerator = self.median.numerator
        med = str(numerator) if self.median.denominator == 1 else f"{numerator // 2}.5"
        return f"{med} [{self.lo}..{self.hi}]"

    def overlaps(self, other):
        return max(self.lo, other.lo) <= min(self.hi, other.hi)

    def ratio(self, other):
        # Compute the ratio with exact medians; round only for display.
        ticks = round(1000 * self.median / other.median)
        return f"{ticks // 1000}.{ticks % 1000:03d}"


def print_results(results, timings, unique, shares, optima, hashes, header):
    smoke = header["rounds"] == 0
    n = sum(map(len, timings.values()))
    mode = "untimed smoke; not timing evidence" if smoke else "six timed rounds"
    print(f"PASS: {n} successful trials ({mode}); verified depths: "
          + ", ".join(f"{case}={k}" for case, k in optima.items()))
    for name, checksum in hashes.items():
        print(f"{name} sha256 {checksum}")
    env = header["environment"]
    print(f"Recorded host: {env['implementation']} {env['python']} (optimize={header['python_optimize']}), "
          f"{env['system']} {env['release']} {env['machine']}, affinity={env['affinity']}, "
          f"CPU={env['cpu_model']}, started={header['started_utc']}")
    print("Counts per deterministic traversal. Repeated rows = candidate rows minus distinct labels.")
    print("Share root skips: incoming threshold closed the root before a midpoint test. "
          "Uncertified: the share terminal bound exceeds its own witness.")
    print(f"{'case':12} {'job':7} {'c':>4} {'opt':>4} {'local':>5} {'jobs':>5} {'rows':>6} {'repeat':>6} "
          f"{'boxes':>8} {'root skip':>9} {'uncert.root':>11} {'uncert.all':>10} {'below opt.':>10}")
    totals = {}
    for case in optima:
        for variant in VARIANTS:
            row = results[case, variant]
            repeated = 0 if variant == "whole" else row["candidate_rows"] - unique[case]
            counts = (row["solves"], row["candidate_rows"], repeated, row["boxes_generated"])
            skips = shares[case] if variant == "share" else (0, 0, 0, 0)
            totals[variant] = tuple(a+b for a, b in zip(totals.get(variant, (0,)*8), counts+skips, strict=True))
            local = row["best_local_witness_count"]
            print(f"{case:12} {variant:7} {row['supplied_count']:4} {row['count']:4} "
                  f"{local if local is not None else '-':>5} {counts[0]:5} {counts[1]:6} "
                  f"{counts[2]:6} {counts[3]:8} "
                  + (" ".join(f"{value:{w}}" for value, w in zip(skips, (9, 11, 10, 10)))
                     if variant == "share" else "        -           -          -          -"))
    for variant, (jobs, rows, repeated, boxes, *skips) in totals.items():
        print(f"{'TOTAL':12} {variant:7} {'-':>4} {'-':>4} {'-':>5} {jobs:5} {rows:6} {repeated:6} {boxes:8} "
              + (" ".join(f"{value:{w}}" for value, w in zip(skips, (9, 11, 10, 10)))
                 if variant == "share" else "        -           -          -          -"))
    print("'below opt.' compares the share witness with the restart optimum on the same job.")
    if smoke:
        print("Timing withheld: no timed worker records.")
        return

    keys = ("wall_ns", "process_ns")
    stats = {identity: tuple(Timing.from_samples(t[k] for t in values) for k in keys)
             for identity, values in timings.items()}
    for variant in VARIANTS:
        stats["TOTAL", variant] = tuple(
            Timing.from_samples(sum(timings[case, variant][i][k] for case in optima) for i in range(ROUNDS))
            for k in keys
        )
    print("Wall and process CPU ns: exact median [min..max]. Ratios divide medians (wall/CPU), "
          "rounded to three decimals. Overlap is closed range overlap (wall/CPU).")
    print("TOTAL timings summarize the six within-round sums of observed worker times; "
          "they are not end-to-end times or extrapolations.")
    print(f"{'case':12} {'job':7} {'wall ns':>34} {'CPU ns':>34} "
          f"{'vs whole':>13} {'ov.':>5} {'vs restart':>13} {'ov.':>5}")
    for case in (*optima, "TOTAL"):
        for variant in VARIANTS:
            current = stats[case, variant]
            pairs = []
            for control in ("whole", "restart"):
                comp = tuple(zip(current, stats[case, control], strict=True))
                ratio = "/".join(x.ratio(ref) for x, ref in comp)
                overlap = "/".join("Y" if x.overlaps(ref) else "N" for x, ref in comp)
                pairs.append(f"{ratio:>13} {overlap:>5}")
            print(f"{case:12} {variant:7} {current[0].show():>34} {current[1].show():>34} " + " ".join(pairs))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    parser.add_argument("log", type=Path, metavar="LOG")
    parser.add_argument("--root", type=Path, default=ROOT, help="project root when auditing from scratch")
    parser.add_argument("--smoke", action="store_true", help="accept only one untimed pass")
    args = parser.parse_args(argv)
    try:
        result = audit(args.input_dir, args.log.read_bytes(), root=args.root, smoke=args.smoke)
        print_results(*result)
    except (*ERRORS, ImportError) as exc:
        parser.exit(1, f"threshold audit failed: {exc}\n")


if __name__ == "__main__":
    main()
