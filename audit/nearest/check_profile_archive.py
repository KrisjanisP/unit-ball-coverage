#!/usr/bin/env python3
"""Audit the installed 2026-12-22 profiles and certify the quota frontiers.

No producer, binary or clock is run. Historical paths and run metadata are
claims, not attestations or file lookup instructions. Hash checks bind local
bytes and reconstructed streams, not a build or elapsed times. Search counters
are structurally checked, not replayed.
"""

import argparse
from datetime import datetime
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import posixpath
import re

from check_nearest import (Centre, DEPTHS, distinct_object, is_int, load_cases,
                           reject_nonfinite, require)
from check_nearest_trials import (CENTRE_ORDER, MODES, PINS, STATS_ORDER, audit_log,
                                  compact, digest, fields, input_pins, path_text,
                                  prepare, read_log, same, text)
from check_profile import RESULT_FIELDS, Distance2, read_profiles, verify_result


NEAREST_DIR = Path("benchmarks/registration/nearest")
ARCHIVE = "profiles-2026-12-22"
FLAGS = {"whole": ["--profile"], "union": ["--profile", "--union"]}
SCALE_POLICY = dict(extra_bits=0, denominator="LCM of exact vote, radius and seed denominators")
STREAM_LIMIT = 8 * 1024 * 1024
ARTIFACT_PATHS = {
    "source": "v2/nearest.cpp",
    "driver": "pilots/run_profiles.py",
    "prepare_driver": "pilots/bench_nearest.py",
}
PROVENANCE_CONSTANTS = dict(
    schema=1, status="verified", errors=[], case_order=list(DEPTHS),
    registration_pins=PINS, scale_policy=SCALE_POLICY, variant_order=list(FLAGS),
    flags=FLAGS, cpu=6, child_affinity=[6], child_env={"LC_ALL": "C", "TZ": "UTC"},
    stream_limit_bytes=STREAM_LIMIT,
    stream_hashes="Hash of bytes read; complete means the stream reached EOF.",
    timing=("Untimed controls. Keep the emitted timing fields in the raw result logs only; "
            "do not compare these times or use them as benchmark measurements."),
    validation_scope=("Structural replay against the pinned cases, including exact frontier "
                      "agreement between modes. Not an independent objective or witness check."),
)


def decode(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=distinct_object,
                      parse_float=Decimal, parse_constant=reject_nonfinite)


def artifact_hashes(nearest_dir, binary):
    hashes = {name: digest((nearest_dir / path).read_bytes())
              for name, path in ARTIFACT_PATHS.items()}
    if binary is not None:
        hashes["binary"] = digest(binary.read_bytes())
    return hashes


def utc_date(stamp, context):
    require(text(stamp) and re.fullmatch(r"2026-12-22T\d\d:\d\d:\d\d(?:\.\d{6})?\+00:00",
                                         stamp, re.ASCII), f"{context}: invalid archival UTC timestamp")
    return datetime.fromisoformat(stamp)


def check_provenance(p, prepared, pins, artifacts):
    fields(p, (*PROVENANCE_CONSTANTS, "started_utc", "finished_utc", "root", "input_dir",
               "inputs_sha256", "cases", *ARTIFACT_PATHS, "binary", "commands", "invocation",
               "timeout_s", "parent_affinity", "python", "host", "cpu_model",
               "trials", "frontier_comparisons"), "provenance")
    expected = dict(PROVENANCE_CONSTANTS, inputs_sha256=pins,
                    cases={name: data.header for name, data in prepared.items()},
                    frontier_comparisons=dict.fromkeys(prepared, "equal"))
    for key, value in expected.items():
        same(p[key], value, f"provenance.{key}")
    fields(p["trials"], FLAGS, "provenance.trials")
    for mode in FLAGS:
        fields(p["trials"][mode], prepared, f"provenance.trials.{mode}")

    started = utc_date(p["started_utc"], "started_utc")
    finished = utc_date(p["finished_utc"], "finished_utc")
    require(started <= finished, "provenance: reversed timestamps")
    require(type(p["timeout_s"]) in (int, Decimal) and p["timeout_s"] == 120,
            "provenance.timeout_s: expected 120 seconds")
    parent = p["parent_affinity"]
    require(type(parent) is list and all(is_int(i, 0) for i in parent)
            and parent == sorted(set(parent)) and p["cpu"] in parent,
            "provenance.parent_affinity: invalid mask")
    for key in ("python", "cpu_model"):
        require(text(p[key]) and p[key].strip(), f"provenance.{key}: expected text")
    host = p["host"]
    fields(host, ("system", "node", "release", "version", "machine", "processor"), "provenance.host")
    require(all(map(text, host.values())) and host["system"] == "Linux",
            "provenance.host: invalid Linux metadata")

    def absolute(path):
        return path_text(path) and posixpath.normpath(path) == path

    require(absolute(p["root"]) and absolute(p["input_dir"]), "provenance: invalid root/input paths")
    require(ARTIFACT_PATHS.keys() <= artifacts.keys(), "missing required local artifact hashes")
    for key in (*ARTIFACT_PATHS, "binary"):
        row = p[key]
        fields(row, ("path", "sha256"), f"provenance.{key}")
        require(absolute(row["path"]) and text(row["sha256"])
                and re.fullmatch(r"[a-f0-9]{64}", row["sha256"]),
                f"provenance.{key}: invalid artifact metadata")
        if key in artifacts:
            same(row["sha256"], artifacts[key], f"provenance.{key}.sha256")

    cwd = posixpath.dirname(p["driver"]["path"])
    historical_nearest = posixpath.dirname(cwd)
    for key, relative in dict(ARTIFACT_PATHS, binary="v2/nearest-rebuilt").items():
        same(p[key]["path"], posixpath.join(historical_nearest, relative), f"provenance.{key}.path")
    same(p["commands"], {v: [p["binary"]["path"], *flags] for v, flags in FLAGS.items()},
         "provenance.commands")
    argv = p["invocation"]
    require(type(argv) is list and len(argv) == 16 and all(map(text, argv)),
            "provenance.invocation: expected archived argv")
    same(argv[:3], ["python3", "-B", "run_profiles.py"], "provenance.invocation prefix")
    same(argv[4::2], ["--root", "--source", "--binary", "--output-dir", "--cpu", "--timeout"],
         "provenance.invocation options")
    for name, arg in (("input_dir", argv[3]), ("root", argv[5]),
                      ("source", argv[7]), ("binary", argv[9])):
        target = p[name]["path"] if name in ("source", "binary") else p[name]
        same(posixpath.normpath(posixpath.join(cwd, arg)), target, f"provenance.invocation {name}")
    same(argv[11::2], [ARCHIVE, "6", "120"], "provenance.invocation output/cpu/timeout")


def read_variant(raw, cases, mode):
    lines = raw.decode("utf-8").split("\n")
    require(lines[-1] == "", f"{mode}.jsonl: missing final newline")
    results = read_profiles(lines[:-1], cases)
    same(list(results), list(cases), f"{mode}.jsonl case order")
    return results


def ordered_profile(result):
    """Reconstruct write_result(profile=true) byte order, not JSONL wrapper order."""
    frontier = [dict(count=row["count"], support=row["support"],
                     centre={k: row["centre"][k] for k in CENTRE_ORDER})
                for row in result["frontier"]]
    return dict(seed_count=result["seed_count"], rows=result["rows"], frontier=frontier,
                stats={k: result["stats"][k] for k in STATS_ORDER},
                wall_ns=result["wall_ns"], cpu_ns=result["cpu_ns"])


def check_trial(meta, result, mode, name, prepared):
    context = f"{mode}/{name}"
    fields(result, RESULT_FIELDS, context)
    selected = prepared.union if mode == "union" else prepared.order.keys()
    same(result["rows"], len(selected), f"{context}.rows")
    same(result["seed_count"], prepared.header["seed_count"], f"{context}.seed_count")
    require(all(is_int(result[k], 0) for k in ("wall_ns", "cpu_ns")), f"{context}: invalid time")
    stats = result["stats"]
    fields(stats, STATS_ORDER, f"{context}.stats")
    require(all(is_int(v, 0) for v in stats.values()), f"{context}.stats: invalid counter")
    misses = len(selected) - len(prepared.seed.intersection(selected))
    same(stats["anchors"], misses if prepared.header["seed_count"] != prepared.header["n"] else 0,
         f"{context}.stats.anchors")
    require(stats["normal_rejected"] <= stats["triples"]
            and (prepared.header["optimum"] > prepared.header["seed_count"]) == (stats["updates"] > 0)
            and stats["updates"] <= stats["scored"] <=
            misses + stats["pairs"] + stats["triples"] - stats["normal_rejected"],
            f"{context}.stats: inconsistent counters")
    frontier = result["frontier"]
    require(type(frontier) is list and frontier, f"{context}.frontier: expected nonempty list")
    for i, row in enumerate(frontier):
        where = f"{context}.frontier[{i}]"
        fields(row, ("count", "support", "centre"), where)
        support = row["support"]
        require(type(support) is list and len(support) <= 3
                and all(type(label) is int and label in selected for label in support),
                f"{where}.support: invalid selected labels")
        require(is_int(row["count"], 0, prepared.header["optimum"]), f"{where}.count: invalid count")
        Centre.parse(row["centre"])

    raw = compact(ordered_profile(result)) + b"\n"
    require(len(raw) <= STREAM_LIMIT, f"{context}.stdout: exceeds archival stream limit")
    same(meta, dict(status="ok", errors=[], returncode=0,
                    stdout=dict(bytes=len(raw), complete=True, sha256=digest(raw)),
                    stderr=dict(bytes=0, complete=True, sha256=digest(b""))), f"{context}.trial")


def check_profiles(profiles, results, prepared):
    records = []
    for name, data in prepared.items():
        whole, union = (results[mode][name] for mode in FLAGS)
        same(union["frontier"], whole["frontier"], f"{name}: whole/union frontier")
        records.append(dict(id=name, frontier=whole["frontier"],
                            **{k: data.header[k] for k in ("scale", "n", "optimum", "seed_count")},
                            variants={mode: {k: results[mode][name][k] for k in ("rows", "stats")}
                                      for mode in FLAGS}))
    same(profiles, dict(schema=1, cases=records, scale_policy=SCALE_POLICY), "profiles.json")


def certify_profiles(cases, results):
    reports = {}
    for name, case in cases.items():
        try:
            # Both modes supplied the same witnesses and passed per-mode structural checks.
            reports[name] = verify_result(case, results["whole"][name])
        except ValueError as exc:
            raise ValueError(f"{name}: profile certificate failed: {exc}") from exc
    return reports


def squared_distance(breakpoint):
    return Distance2(**{k: int(v) for k, v in breakpoint["scaled_distance2"].items()})


def check_nearest_audit(raw, saved, cases, prepared, pins, artifacts, reports):
    checked = audit_log(raw, cases, pins, artifacts)
    # Do not claim to have the historical v1 binary: --binary is v2 only.
    # The saved flag records the older run of the checker, not this run.
    fields(saved, checked, "nearest-audit")
    same(saved["binary_hash_checked"], True, "nearest-audit historical binary_hash_checked")
    same({k: v for k, v in saved.items() if k != "binary_hash_checked"},
         {k: v for k, v in checked.items() if k != "binary_hash_checked"}, "nearest-audit")

    round_one_whole = {row["id"]: row["result"] for row in read_log(raw)[1:-1]
                       if row["round"] == 1 and row["variant"] == "whole"}
    for name, report in reports.items():
        other = checked["cases"][name]
        for key in ("n", "seed_count", "count", "r"):
            same(report[key], other[key], f"{name}: profile vs nearest {key}")
        final = report["frontier"][-1]
        same(final["distance_m"], other["nearest_m"], f"{name}: profile vs nearest rounded distance")
        c = Centre.parse(round_one_whole[name]["centre"]).rationalize()
        nearest_d2 = Distance2(*c.distance2_numerator(cases[name].seed), c.q, c.d**2)
        require(squared_distance(final).compare(nearest_d2) == 0,
                f"{name}: profile vs nearest exact squared distance")
        # This archive's overlaps agree; this is not necessary for tied optima in general.
        for mode in MODES:
            overlap = other["variants"][mode]["seed_intersection"]
            same(final["seed_intersection"], overlap, f"{name}: profile vs nearest {mode} overlap")
        same(other["union_rows"], prepared[name].header["union_rows"], f"{name}: nearest union rows")


def make_table(reports, binary_checked):
    cases = {}
    for name, report in reports.items():
        frontier = report["frontier"]
        last = frontier[-1]
        twice_r = 2 * Fraction(report["r"]) * int(report["scale"])
        require(twice_r.denominator == 1, f"{name}: twice the scaled radius is not integral")
        exceeds = squared_distance(last).above(twice_r.numerator**2)
        cases[name] = dict(n=report["n"], r_m=report["r"], seed_count=report["seed_count"],
                           max_count=report["count"], quota_breakpoints=[row["count"] for row in frontier],
                           breakpoint_distances_m=[row["distance_m"] for row in frontier],
                           min_distance_at_max_m=last["distance_m"], within_1r=report["within_1r"],
                           within_2r=report["within_2r"], seed_intersection_at_max=last["seed_intersection"],
                           minimum_at_max_exceeds_twice_radius=exceeds)
    kitti = reports["loop-closure"]
    columns = ["quota", "min_distance_m", "seed_intersection_at_breakpoint"]
    # Each at-least quota uses the first breakpoint whose count reaches it.
    rows = []
    quota = kitti["seed_count"]
    for row in kitti["frontier"]:
        while quota <= row["count"]:
            rows.append([quota, row["distance_m"], row["seed_intersection"]])
            quota += 1
    totals = dict(breakpoints=sum(len(report["frontier"]) for report in reports.values()),
                  feasible_quotas_including_zero=sum(report["count"] + 1 for report in reports.values()))
    return dict(status="verified", binary_hash_checked=binary_checked, timing_certified=False, totals=totals,
                profile_trials=len(cases)*len(FLAGS), cases=cases,
                kitti=dict(id="loop-closure", columns=columns, rows=rows))


def audit_archive(root, binary=None, *, input_dir):
    nearest = root / NEAREST_DIR
    results_dir = nearest / "results"
    archive = results_dir / ARCHIVE
    pins = input_pins(root)
    cases = load_cases(input_dir, root)
    same(list(cases), list(DEPTHS), "pinned cases")
    prepared = {name: prepare(case) for name, case in cases.items()}
    artifacts = artifact_hashes(nearest, binary)
    provenance = decode((archive / "provenance.json").read_bytes())
    check_provenance(provenance, prepared, pins, artifacts)
    results = {mode: read_variant((archive / f"{mode}.jsonl").read_bytes(), cases, mode)
               for mode in FLAGS}
    for mode in FLAGS:
        for name, data in prepared.items():
            check_trial(provenance["trials"][mode][name], results[mode][name], mode, name, data)
    check_profiles(decode((archive / "profiles.json").read_bytes()), results, prepared)
    reports = certify_profiles(cases, results)
    same(decode((archive / "whole-audit.json").read_bytes()), dict(status="verified", cases=reports),
         "whole-audit.json")

    check_nearest_audit((results_dir / "nearest-2026-12-22.jsonl").read_bytes(),
                        decode((results_dir / "nearest-audit-2026-12-22.json").read_bytes()),
                        cases, prepared, pins,
                        {"source": digest((nearest / "src/nearest.cpp").read_bytes()),
                         "driver": artifacts["prepare_driver"]}, reports)
    return make_table(reports, "binary" in artifacts)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, metavar="INPUT_DIR", help="manifest and seven pinned registration exports")
    parser.add_argument("--root", required=True, type=Path, help="max-cover-sphere project root")
    parser.add_argument("--binary", type=Path, help="check the v2 binary hash without executing it")
    args = parser.parse_args(argv)
    try:
        report = audit_archive(args.root, args.binary, input_dir=args.input_dir)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"profile archive audit failed: {exc}\n")
    print(json.dumps(report, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
