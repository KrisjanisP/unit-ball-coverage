#!/usr/bin/env python3
"""Audit one nearest timing log and independently certify both objectives.

The producer and executable are not run. Paths in the log are provenance,
not file lookup instructions. Hashes bind supplied bytes and reconstructed
stdout, not the source-to-binary build, the historical run, or its clocks.
Host, invocation and build metadata are claims. Except for anchors and
structural checks, search counters are reported, not replayed. Ratios divide
medians within this log only; they are not paired trial ratios.
"""

import argparse
from dataclasses import dataclass
from datetime import datetime
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re

from check_nearest import (Centre, DEPTHS, PIN_FILE_SHA256, distinct_object, is_int,
                           load_cases, reject_nonfinite, require, seed_hits,
                           sign, verify_result)


PINS = {
    "inputs.sha256": PIN_FILE_SHA256,
    "depth.py": "dc877cc0149321f6bb98bfa0cbe97d7f621414b7ff549c110554c254a2cb7d13",
    "results/depth.json": "fcb38a1d64c727193dca30cd0a96768aa370b9f00bc6fffc0e7071cfb992dc13",
}
MODES = {"whole": [], "union": ["--union"], "plain": ["--no-normal"], "full": ["--no-miss"]}
RESULT_ORDER = tuple("count ids seed_count rows support centre stats wall_ns cpu_ns".split())
CENTRE_ORDER = ("d", "a", "b", "q")
STATS_ORDER = ("anchors", "pairs", "triples", "normal_rejected", "scored", "updates")
WITNESS = ("count", "ids", "seed_count", "support", "centre")
TIMING_BOUNDARY = {
    "result": ("solver wall/cpu ns after input validation through final exact rescan, including "
               "seed, row selection, search and hits/support; excludes parsing, startup, "
               "validation, serialization and reporting"),
    "subprocess_wall_ns": "driver wall ns for whole child invocation including stdin/stdout I/O",
    "comparison": "raw trials only; do not pair ratios across separate runs",
}


def digest(raw):
    return sha256(raw).hexdigest()


def compact(value):
    return json.dumps(value, separators=(",", ":"), allow_nan=False).encode("ascii")


def fields(row, keys, context):
    require(type(row) is dict and row.keys() == set(keys), f"{context}: wrong fields")


def same(actual, expected, context):
    """Exact typed equality for schema values; bool must not equal int."""
    require(type(actual) is type(expected), f"{context}: wrong type")
    if type(expected) is dict:
        fields(actual, expected, context)
        for key in expected:
            same(actual[key], expected[key], f"{context}.{key}")
    elif type(expected) is list:
        require(len(actual) == len(expected), f"{context}: wrong length")
        for i, (a, b) in enumerate(zip(actual, expected, strict=True)):
            same(a, b, f"{context}[{i}]")
    else:
        require(actual == expected, f"{context}: unexpected value")


def text(value):
    return type(value) is str and "\0" not in value


def path_text(value):
    return text(value) and value.startswith("/")


def read_log(raw):
    lines = raw.decode("utf-8").split("\n")
    require(len(lines) >= 3 and lines[-1] == "", "expected newline-terminated JSONL")
    rows = []
    for i, line in enumerate(lines[:-1], 1):
        try:
            rows.append(json.loads(line, object_pairs_hook=distinct_object,
                                   parse_float=Decimal, parse_constant=reject_nonfinite))
        except ValueError as exc:
            raise ValueError(f"line {i}: {exc}") from exc
    return rows


def input_pins(root):
    base = root / "benchmarks/registration"
    pin_bytes = None
    for name, expected in PINS.items():
        raw = (base / name).read_bytes()
        require(digest(raw) == expected, f"{name}: frozen registration SHA-256 mismatch")
        if name == "inputs.sha256":
            pin_bytes = raw
    return {name: sha for sha, name in (line.split() for line in pin_bytes.decode("ascii").splitlines())}


def artifact_hashes(nearest_dir, binary):
    def named(name, fallback):
        path = nearest_dir / name
        if not path.exists():
            path = nearest_dir / fallback / name
        return digest(path.read_bytes())

    return {"source": named("nearest.cpp", "src"), "driver": named("bench_nearest.py", "pilots"),
            **({"binary": digest(binary.read_bytes())} if binary is not None else {})}


def selected_labels(case, seed_count):
    """Union of qualifying x/y/z leaves, independent of the solver's sweep."""
    kept = set()

    def visit(indices, axis):
        if len(indices) <= seed_count:
            return
        if axis == 3:
            kept.update(case.labels[i] for i in indices)
            return
        coords = axes[axis]
        while len(indices) > seed_count:
            start = min(coords[i] for i in indices)
            cut, end = start + 2*case.radius, start + 4*case.radius
            visit([i for i in indices if coords[i] <= end], axis + 1)
            indices = [i for i in indices if coords[i] > cut]

    axes = tuple(zip(*case.points, strict=True))
    visit(range(len(case.points)), 0)
    return kept


@dataclass(frozen=True)
class Prepared:
    seed: frozenset
    union: set
    order: dict
    header: dict


def prepare(case):
    seed = frozenset(seed_hits(case))
    union = selected_labels(case, len(seed))
    n = len(case.labels)
    rows = [(n, case.radius, *case.seed),
            *((label, *p) for label, p in zip(case.labels, case.points, strict=True))]
    payload = "".join(" ".join(map(str, row)) + "\n" for row in rows).encode("ascii")
    order = {label: (label in seed, i) for i, label in enumerate(case.labels)}
    return Prepared(seed, union, order,
                    dict(scale=str(case.scale), stdin_sha256=digest(payload), n=n,
                         seed_count=len(seed), optimum=case.optimum, union_rows=len(union)))


def check_header(h, prepared, pins, artifacts, pilot, rounds):
    fields(h, ("type schema started_utc root input_dir inputs_sha256 registration_pins driver "
               "source binary compiler_flags build_command commands invocation case_order "
               "variant_order rounds timeout_s variant_schedule scale_policy cases environment "
               "host timing_boundary").split(), "header")
    expected = dict(type="header", schema=1, inputs_sha256=pins, registration_pins=PINS,
                    case_order=list(prepared), cases={i: p.header for i, p in prepared.items()},
                    rounds=rounds, timing_boundary=TIMING_BOUNDARY,
                    variant_schedule="left rotation by (zero-based round + case index) mod variant count",
                    scale_policy=dict(extra_bits=0,
                                      denominator="LCM of exact vote, radius and seed denominators"))
    for key, value in expected.items():
        same(h[key], value, f"header.{key}")
    require(type(h["timeout_s"]) in (Decimal, int) and h["timeout_s"] == 120,
            "header.timeout_s: expected 120 seconds")
    started = h["started_utc"]
    require(text(started) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{6})?\+00:00",
                                         started, re.ASCII), "header.started_utc: expected UTC timestamp")
    datetime.fromisoformat(started)
    require(path_text(h["root"]) and path_text(h["input_dir"]), "header: invalid paths")
    require(text(h["compiler_flags"]) and (h["build_command"] is None or text(h["build_command"])),
            "header: invalid build metadata")
    argv = h["invocation"]
    require(type(argv) is list and argv and argv[0] and all(map(text, argv)),
            "header.invocation: expected nonempty string list")
    for name in ("source", "driver", "binary"):
        row = h[name]
        fields(row, ("path", "sha256"), name)
        require(path_text(row["path"]) and text(row["sha256"])
                and re.fullmatch(r"[a-f0-9]{64}", row["sha256"]), f"{name}: invalid artifact metadata")
        if name in artifacts:
            same(row["sha256"], artifacts[name], f"{name}.sha256")

    variants = h["variant_order"]
    require(type(variants) is list and variants and all(text(v) and v in MODES for v in variants)
            and len(variants) == len(set(variants)), "header.variant_order: invalid variants")
    if not pilot:
        same(variants, list(MODES), "header.variant_order")
    same(h["commands"], {v: [h["binary"]["path"], *MODES[v]] for v in variants}, "header.commands")

    env = h["environment"]
    fields(env, ("python", "child_env", "parent_affinity", "child_affinity", "child_cwd"), "environment")
    require(text(env["python"]) and env["python"].strip(), "environment.python: invalid version")
    same(env["child_env"], {"LC_ALL": "C", "TZ": "UTC"}, "environment.child_env")
    same(env["child_cwd"], h["root"], "environment.child_cwd")
    parent, child = env["parent_affinity"], env["child_affinity"]
    require(type(parent) is list and parent and all(is_int(i, 0) for i in parent)
            and parent == sorted(set(parent)), "environment.parent_affinity: invalid mask")
    require(type(child) is list and len(child) == 1 and is_int(child[0], 0) and child[0] in parent,
            "environment.child_affinity: expected one CPU in parent mask")
    if not pilot:
        same(child, [6], "environment.child_affinity")

    host = h["host"]
    fields(host, ("uname", "cpu_model", "logical_cpus"), "host")
    uname = host["uname"]
    fields(uname, ("system", "node", "release", "version", "machine", "processor"), "host.uname")
    require(all(map(text, uname.values())) and uname["system"] == "Linux", "host.uname: expected Linux")
    require(host["cpu_model"] is None or (text(host["cpu_model"]) and host["cpu_model"].strip()),
            "host.cpu_model: invalid model")
    require(host["logical_cpus"] is None or is_int(host["logical_cpus"], 1), "host.logical_cpus: invalid count")
    return variants


def schedule(cases, variants, rounds):
    for r in range(rounds):
        for i, name in enumerate(cases):
            for j in range(len(variants)):
                yield r+1, name, variants[(r+i+j) % len(variants)]


def check_trial(row, r, name, variant, prepared):
    context = f"round {r}, {name}/{variant}"
    try:
        fields(row, ("type id round variant scale result status errors returncode reproducible "
                     "subprocess_wall_ns stdout stderr").split(), "trial")
        repeated = r > 1
        expected = dict(type="trial", id=name, round=r, variant=variant, scale=prepared.header["scale"],
                        status="ok", errors=[], returncode=0, reproducible=True if repeated else None,
                        stderr=dict(bytes=0, sha256=digest(b"")))
        for key, value in expected.items():
            same(row[key], value, f"trial.{key}")
        require(is_int(row["subprocess_wall_ns"], 0), "trial.subprocess_wall_ns: invalid time")
        result = row["result"]
        fields(result, RESULT_ORDER, "result")
        n, seed, opt = (prepared.header[k] for k in ("n", "seed_count", "optimum"))
        selected = prepared.union if variant == "union" else prepared.order.keys()
        rows = len(selected)
        misses = rows - len(prepared.seed.intersection(selected))
        anchors = 0 if seed == n else rows if variant == "full" else misses
        for key, value in (("rows", rows), ("seed_count", seed), ("count", opt)):
            same(result[key], value, f"result.{key}")
        require(all(is_int(result[k], 0) for k in ("wall_ns", "cpu_ns")), "result: invalid time")
        ids, support = result["ids"], result["support"]
        require(type(ids) is list and len(ids) == opt
                and all(type(i) is int and i in prepared.order for i in ids), "result.ids: invalid hits")
        require(type(support) is list and len(support) <= 3
                and all(type(i) is int and i in selected for i in support)
                and len(set(support)) == len(support)
                and support == sorted(support, key=prepared.order.__getitem__)
                and (not support or support[0] not in prepared.seed or
                     (variant == "full" and len(support) > 1)), "result.support: invalid generator labels/order")
        stats = result["stats"]
        fields(stats, STATS_ORDER, "result.stats")
        require(all(is_int(v, 0) for v in stats.values()), "result.stats: invalid counter")
        same(stats["anchors"], anchors, "result.stats.anchors")
        rejected = stats["normal_rejected"]
        require(variant != "plain" or rejected == 0, "plain: normal test must be off")
        require(rejected <= stats["triples"] and (opt > seed) == (stats["updates"] > 0)
                and stats["updates"] <= stats["scored"] <= misses + stats["pairs"] + stats["triples"] - rejected
                and (anchors > 0 or not any(stats.values())), "result.stats: inconsistent counters")
        Centre.parse(result["centre"])

        # C++ write_result emits these key orders, not lexicographic order
        # or whatever order the enclosing log uses for the decoded result.
        ordered = {k: result[k] for k in RESULT_ORDER}
        ordered["centre"] = {k: result["centre"][k] for k in CENTRE_ORDER}
        ordered["stats"] = {k: stats[k] for k in STATS_ORDER}
        stdout = compact(ordered) + b"\n"
        same(row["stdout"], dict(bytes=len(stdout), sha256=digest(stdout)), "trial.stdout")
        untimed = digest(compact({k: ordered[k] for k in RESULT_ORDER[:-2]}))
        witness = digest(compact({k: ordered[k] for k in WITNESS}))
        return untimed, witness
    except ValueError as exc:
        raise ValueError(f"{context}: {exc}") from exc


def same_distance(x, y):
    """Compare two squared distances with potentially different radicals."""
    a, b, q, d = x
    u, v, p, e = y
    a, b, c = a*e-u*d, b*e, -v*d
    left = sign(a, b, q)
    right = sign(0, c, p)
    if not left or not right:
        return left == right
    return left == -right and sign(a*a + b*b*q - c*c*p, 2*a*b, q) == 0


def metres6(distance2, scale):
    """Round sqrt(distance2)/scale via exact squared threshold signs, ties to even."""
    a, b, q, d = distance2
    a, b, d = a*10**12, b*10**12, d*scale**2  # squared micrometres
    lo, hi = 0, 1
    while sign(a - d*hi**2, b, q) >= 0:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if sign(a - d*mid**2, b, q) >= 0:
            lo = mid
        else:
            hi = mid
    # lo <= distance in micrometres < lo+1. Compare to lo+1/2.
    half = sign(4*a - d*(2*lo+1)**2, 4*b, q)
    units = lo + int(half > 0 or (half == 0 and lo % 2 == 1))
    return f"{units // 10**6}.{units % 10**6:06d}"


def median_ns(ordered):
    n = len(ordered)
    return Fraction(ordered[(n-1)//2] + ordered[n//2], 2)


def ms(ns):
    # The median is an integer or half integer in ns: up to 7 places in ms.
    units = int(10 * ns)
    return f"{units // 10**7}.{units % 10**7:07d}".rstrip("0").rstrip(".")


def audit_log(raw, cases, pins, artifacts, *, pilot=False, rounds=None):
    require(rounds in (None, 4, 8) and (not pilot or rounds is None), "invalid rounds for audit mode")
    same(list(cases), list(DEPTHS), "pinned cases")
    require({"source", "driver"} <= artifacts.keys(), "missing named artifact hashes")
    rounds = 1 if pilot else (rounds or 8)
    prepared = {name: prepare(case) for name, case in cases.items()}
    header, *trials, summary = read_log(raw)
    variants = check_header(header, prepared, pins, artifacts, pilot, rounds)
    total = len(cases)*len(variants)*rounds
    require(len(trials) == total, "wrong number of trials")
    same(summary, dict(type="summary", status="verified", planned_trials=total,
                       statuses={"ok": total}, errors=[]), "summary")
    first, batches, witnessed = {}, {}, {}
    for row, (r, name, variant) in zip(trials, schedule(cases, variants, rounds), strict=True):
        untimed, witness = check_trial(row, r, name, variant, prepared[name])
        key = name, variant
        require(first.setdefault(key, untimed) == untimed, f"{name}/{variant}: repeat differs")
        result = row["result"]
        batches.setdefault(key, []).append(result)
        witnessed.setdefault((name, witness), (variant, result))

    distances = {}
    proof_counts = dict.fromkeys(cases, 0)
    for (name, _), (variant, result) in witnessed.items():
        try:
            proof = verify_result(cases[name], result)
            dist = tuple(int(proof["scaled_distance2"][k]) for k in ("a", "b", "q", "d"))
            require(same_distance(dist, distances.setdefault(name, dist)),
                    "secondary objectives differ")
            proof_counts[name] += 1
        except ValueError as exc:
            raise ValueError(f"{name}/{variant}: objective proof failed: {exc}") from exc

    reports = {}
    for name, case in cases.items():
        p = prepared[name]
        by_variant, medians = {}, {}
        for variant in variants:
            batch = batches[name, variant]
            wall = sorted(x["wall_ns"] for x in batch)
            last = batch[-1]  # untimed fields already matched across all rounds
            medians[variant] = median_ns(wall)
            by_variant[variant] = dict(rows=last["rows"], seed_intersection=len(p.seed.intersection(last["ids"])),
                                       counters={k: last["stats"][k] for k in STATS_ORDER},
                                       wall_ms=dict(median=ms(medians[variant]), min=ms(wall[0]), max=ms(wall[-1])))
        ratios = {}
        for a, b in (("whole", "union"), ("plain", "whole"), ("full", "whole")):
            if a in medians and b in medians:
                ratios[f"{a}/{b}"] = str(medians[a]/medians[b]) if medians[b] else None
        reports[name] = dict(n=p.header["n"], count=case.optimum, seed_count=len(p.seed),
                             r=str(Fraction(case.radius, case.scale)), union_rows=len(p.union),
                             nearest_m=metres6(distances[name], case.scale),
                             distinct_witnesses=proof_counts[name], variants=by_variant,
                             wall_median_ratios=ratios)
    return dict(status="verified", timing_certified=False, log_sha256=digest(raw),
                binary_hash_checked="binary" in artifacts,
                cpu=header["environment"]["child_affinity"][0], rounds=rounds, trials=total,
                variant_order=variants, cases=reports)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input_dir", type=Path, metavar="INPUT_DIR")
    parser.add_argument("log", type=Path, metavar="LOG")
    parser.add_argument("--root", type=Path, required=True, help="max-cover-sphere project root")
    parser.add_argument("--nearest-dir", type=Path, required=True, help="directory with C++ source and driver")
    parser.add_argument("--pilot", action="store_true", help="one round, any nonempty distinct variant subset")
    parser.add_argument("--binary", type=Path, help="verify this executable's hash; never execute it")
    parser.add_argument("--rounds", type=int, choices=(4, 8), help="full run rounds (default: 8; 4 for smoke)")
    args = parser.parse_args(argv)
    try:
        pins = input_pins(args.root)
        artifacts = artifact_hashes(args.nearest_dir, args.binary)
        cases = load_cases(args.input_dir, args.root)
        report = audit_log(args.log.read_bytes(), cases, pins, artifacts, pilot=args.pilot, rounds=args.rounds)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
        parser.exit(1, f"nearest timing audit failed: {exc}\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
