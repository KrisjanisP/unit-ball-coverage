#!/usr/bin/env python3
"""Replay the pinned registration cases through the nearest pilot (Linux, stdlib)."""

import argparse
from bisect import bisect_right
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from time import perf_counter_ns
from types import ModuleType
from typing import NamedTuple


PINS = {
    "inputs.sha256": "ea08ef55056b04302c7f2165761ab7c0cd5dd6d7f1f3463e8d4b1c504631bc96",
    "depth.py": "dc877cc0149321f6bb98bfa0cbe97d7f621414b7ff549c110554c254a2cb7d13",
    "results/depth.json": "fcb38a1d64c727193dca30cd0a96768aa370b9f00bc6fffc0e7071cfb992dc13",
}
MODES = {"whole": [], "union": ["--union"], "plain": ["--no-normal"], "full": ["--no-miss"]}
TIMERS = {"wall_ns", "cpu_ns"}
COUNTERS = {"anchors", "pairs", "triples", "normal_rejected", "scored", "updates"}
SEED = {"d": "1", "b": ["0", "0", "0"], "q": "0"}
CHILD_ENV = {"LC_ALL": "C", "TZ": "UTC"}


class Case(NamedTuple):
    scale: int
    points: tuple
    radius: int
    seed: tuple
    seed_ids: frozenset
    optimum: int
    union: frozenset
    payload: bytes


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def pinned(path, expected):
    raw = path.read_bytes()
    require(digest(raw) == expected, f"{path}: SHA-256 mismatch")
    return raw


def selected_union(points, r, seed_count):
    labels = set()

    def visit(rows, axis):
        if len(rows) <= seed_count:
            return
        if axis == 4:
            labels.update(row[0] for row in rows)
            return
        ordered = sorted(rows, key=lambda row: row[axis])
        values = [row[axis] for row in ordered]
        start = 0
        while start < len(values):
            anchor = values[start]
            end = bisect_right(values, anchor + 4*r, lo=start)
            visit(ordered[start:end], axis + 1)
            start = bisect_right(values, anchor + 2*r, lo=start)

    visit(points, 1)
    return frozenset(labels)


def ordered_subset(requested, allowed, name):
    keys = list(allowed) if requested is None else requested
    require(len(keys) == len(set(keys)) and set(keys) <= set(allowed),
            f"{name} must be distinct members of: {' '.join(allowed)}")
    return keys


def prepare(reg_dir, inputs, requested):
    raw = {name: pinned(reg_dir / name, sha) for name, sha in PINS.items()}
    # Execute exactly the checked bytes, without consulting or creating a .pyc.
    depth = ModuleType("depth")
    depth.__file__ = str(reg_dir / "depth.py")
    exec(compile(raw["depth.py"], depth.__file__, "exec", dont_inherit=True), depth.__dict__)
    pins = {}
    for line in raw["inputs.sha256"].decode("ascii").splitlines():
        sha, name = line.split()
        pins[name] = sha
    manifest = json.loads(pinned(inputs / "manifest.json", pins["manifest.json"]))
    ids = [row["id"] for row in manifest]
    require(list(pins) == ["manifest.json", *(f"{id}.json" for id in ids)] and len(pins) == 8,
            "expected the pinned manifest and seven case files")
    for name in list(pins)[1:]:
        pinned(inputs / name, pins[name])
    report = json.loads(raw["results/depth.json"])
    require(report["script_sha256"] == PINS["depth.py"]
            and report["manifest_sha256"] == pins["manifest.json"]
            and [row["id"] for row in report["cases"]] == ids, "depth report binding mismatch")
    reports = {row["id"]: row for row in report["cases"]}

    cases = {}
    for id in ordered_subset(requested, ids, "--cases"):
        filename = f"{id}.json"
        reg = depth.load_registration(inputs / filename)
        scale, points, r, seed = depth.scale_registration(reg, extra_bits=0)
        expected = reports[id]
        require(reg.sha256 == pins[filename] == expected["data_sha256"]
                and len(points) == expected["n"] and len(points) < 2**31
                and r > 0 and str(reg.radius) == expected["radius"]
                and list(map(str, reg.supplied)) == expected["supplied_translation"],
                f"{id}: scaled input binding mismatch")
        labels = {row[0] for row in points}
        require(len(labels) == len(points) and all(-2**63 <= label < 2**63 for label in labels),
                f"{id}: invalid input labels")
        seed_ids = frozenset(label for label, *p in points
                             if sum((a-b)**2 for a, b in zip(p, seed)) <= r*r)
        require(sorted(seed_ids) == list(reg.reference_ids) == expected["supplied_covered_ids"]
                and len(seed_ids) == expected["supplied_count"], f"{id}: seed mismatch")
        optimum, bound = expected["maximum_depth"], expected["upper_bound_replay"]
        require(len(seed_ids) <= optimum <= len(points) and bound["unsettled_boxes"] == 0
                and bound["max_terminal_upper_bound"] <= optimum, f"{id}: invalid pinned bound")
        union = selected_union(points, r, len(seed_ids))
        lines = [(len(points), r, *seed), *points]
        payload = "".join(" ".join(map(str, row)) + "\n" for row in lines).encode("ascii")
        cases[id] = Case(scale, points, r, seed, seed_ids, optimum, union, payload)
    return pins, cases


def distinct_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def reject_constant(_):
    raise ValueError("non-JSON number")


def integer_list(value):
    return type(value) is list and all(type(x) is int for x in value)


def valid_count(value):
    return type(value) is int and value >= 0


def parse_result(raw):
    require(len(raw.splitlines()) == 1, "expected exactly one stdout line")
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=distinct_object,
                     parse_constant=reject_constant)
    counts = {"count", "seed_count", "rows"} | TIMERS
    require(type(obj) is dict and obj.keys() == counts | {"ids", "support", "centre", "stats"},
            "bad result keys")
    require(all(valid_count(obj[k]) for k in counts), "expected nonnegative integer counts/times")
    require(integer_list(obj["ids"]) and integer_list(obj["support"]), "bad label list")
    centre, stats = obj["centre"], obj["stats"]
    require(type(stats) is dict and COUNTERS <= stats.keys()
            and all(map(valid_count, stats.values())), "bad stats counters")
    require(type(centre) is dict and centre.keys() == {"a", "b", "d", "q"}, "bad centre keys")
    for k in ("a", "b"):
        require(type(centre[k]) is list and len(centre[k]) == 3, "bad centre vector")
    values = [centre["d"], centre["q"], *centre["a"], *centre["b"]]
    require(all(type(x) is str and re.fullmatch(r"-?[0-9]+", x) for x in values),
            "centre components must be decimal integer strings")
    return obj


def sign(n):
    return (n > 0) - (n < 0)


def radical_sign(a, b, q):
    """Sign of a + b*sqrt(q); square only after establishing opposite signs."""
    if q == 0 or b == 0:
        return sign(a)
    if a == 0 or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - b*b*q)


def validate(obj, case, variant):
    errors = []

    def check(condition, message):
        if not condition:
            errors.append(message)

    check(obj["seed_count"] == len(case.seed_ids), f"seed_count != {len(case.seed_ids)}")
    check(obj["count"] == case.optimum, f"count != pinned optimum {case.optimum}")
    check(obj["count"] == len(obj["ids"]), "count != len(ids)")
    rows = len(case.union) if variant == "union" else len(case.points)
    check(obj["rows"] == rows, f"rows != expected distinct selected count {rows}")
    support = obj["support"]
    check(len(support) == len(set(support)) <= 3, "invalid support size or repeated support")
    support_set = set(support)
    if not support or case.optimum == len(case.seed_ids):
        centre_seed = {**SEED, "a": list(map(str, case.seed))}
        check(not support and obj["centre"] == centre_seed and obj["count"] == len(case.seed_ids),
              "empty support or tied seed must return the canonical seed at seed count")

    centre = obj["centre"]
    d, q = int(centre["d"]), int(centre["q"])
    if not (d > 0 and q >= 0):
        return errors + ["centre requires d > 0 and q >= 0"]
    a, b = tuple(map(int, centre["a"])), tuple(map(int, centre["b"]))
    constant = q*sum(y*y for y in b) - (d*case.radius)**2
    hit, tight = [], []
    for label, *p in case.points:
        delta = [x-d*y for x, y in zip(a, p)]
        s = radical_sign(constant + sum(x*x for x in delta),
                         2*sum(x*y for x, y in zip(delta, b)), q)
        if s <= 0:
            hit.append(label)
        if s == 0 and label in support_set:
            tight.append(label)
    check(hit == obj["ids"], "ids disagree with exact radical rescan in original order")
    check(support == sorted(tight, key=case.seed_ids.__contains__),
          "support is not tight, known and in missed-first generator order")
    if support and support[0] in case.seed_ids:
        check(variant == "full" and len(support) > 1, "covered anchor is not eligible")
    if support and variant == "union":
        check(support_set <= case.union, "support includes a label outside the union")
    return errors


def untimed(value):
    if type(value) is dict:
        return {k: untimed(v) for k, v in value.items() if k not in TIMERS}
    if type(value) is list:
        return [untimed(v) for v in value]
    return value


def write(stream, record):
    print(json.dumps(record, separators=(",", ":"), allow_nan=False), file=stream, flush=True)


def attempt(command, case, variant, round_number, id, args, first):
    trial = dict(type="trial", id=id, round=round_number, variant=variant, scale=str(case.scale),
                 result=None, status="ok", errors=[], returncode=None, reproducible=None)
    stdout = stderr = b""
    start = perf_counter_ns()
    try:
        proc = subprocess.run(command, input=case.payload, capture_output=True, env=CHILD_ENV,
                              cwd=args.root, timeout=args.timeout)
    except subprocess.TimeoutExpired as exc:
        stdout, stderr = exc.stdout or b"", exc.stderr or b""
        trial.update(status="timeout", errors=[f"exceeded {args.timeout:g} s timeout"])
    except OSError as exc:
        trial.update(status="spawn_error", errors=[f"{type(exc).__name__}: {exc.strerror}"])
    except KeyboardInterrupt:
        trial.update(status="interrupted", errors=["interrupted by operator"])
    else:
        stdout, stderr = proc.stdout, proc.stderr
        trial["returncode"] = proc.returncode
        if proc.returncode != 0:
            trial.update(status="process_error", errors=[f"exit status {proc.returncode}"])
    trial["subprocess_wall_ns"] = perf_counter_ns() - start
    # Never log untrusted streams: they can contain echoed input coordinates.
    for name, data in (("stdout", stdout), ("stderr", stderr)):
        trial[name] = dict(bytes=len(data), sha256=digest(data))
    if trial["status"] != "ok":
        return trial
    try:
        trial["result"] = result = parse_result(stdout)
    except (ValueError, RecursionError) as exc:
        # A decoding exception can contain bytes from the stream.
        msg = "invalid UTF-8" if isinstance(exc, UnicodeError) else str(exc)
        trial.update(status="schema_error", errors=[msg])
        return trial

    key = id, variant
    deterministic = untimed(result)
    if key in first:
        trial["reproducible"] = deterministic == first[key]
        if not trial["reproducible"]:
            trial["errors"].append("untimed result differs from the first decoded result")
    else:
        first[key] = deterministic
    try:
        trial["errors"].extend(validate(result, case, variant))
    except ValueError:
        trial["errors"].append("centre integer conversion failed")
    if trial["errors"]:
        trial["status"] = "validation_error"
    return trial


def artifact(path):
    with path.open("rb") as stream:
        hasher = sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            hasher.update(chunk)
    return dict(path=str(path), sha256=hasher.hexdigest())


def cpu_model():
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            field, _, value = line.partition(":")
            if field.strip() in {"model name", "Hardware"} and value.strip():
                return value.strip()
    except (OSError, UnicodeError):
        pass
    return platform.processor() or None


def schedule(cases, variants, rounds):
    for r in range(rounds):
        for i, (id, case) in enumerate(cases.items()):
            shift = (r+i) % len(variants)
            for v in variants[shift:] + variants[:shift]:
                yield id, case, v, r + 1


def run(args, pins, cases, variants):
    source, binary = artifact(args.source.resolve()), artifact(args.binary.resolve())
    commands = {v: [binary["path"], *MODES[v]] for v in variants}
    affinity = sorted(os.sched_getaffinity(0))
    require(args.cpu in affinity, f"CPU {args.cpu} is not in allowed affinity {affinity}")
    header = dict(
        type="header", schema=1, started_utc=datetime.now(timezone.utc).isoformat(),
        root=str(args.root), input_dir=str(args.input_dir), inputs_sha256=pins,
        registration_pins=PINS, driver=artifact(Path(__file__).resolve()),
        source=source, binary=binary, compiler_flags=args.compiler_flags,
        build_command=args.build_command, commands=commands,
        invocation=getattr(sys, "orig_argv", sys.argv), case_order=list(cases),
        variant_order=variants, rounds=args.rounds, timeout_s=args.timeout,
        variant_schedule="left rotation by (zero-based round + case index) mod variant count",
        scale_policy=dict(extra_bits=0, denominator="LCM of exact vote, radius and seed denominators"),
        cases={id: dict(scale=str(c.scale), stdin_sha256=digest(c.payload), n=len(c.points),
                        seed_count=len(c.seed_ids), optimum=c.optimum, union_rows=len(c.union))
               for id, c in cases.items()},
        environment=dict(python=sys.version, child_env=CHILD_ENV, parent_affinity=affinity,
                         child_affinity=[args.cpu], child_cwd=str(args.root)),
        host=dict(uname=platform.uname()._asdict(), cpu_model=cpu_model(), logical_cpus=os.cpu_count()),
        timing_boundary=dict(
            result=("solver wall/cpu ns after input validation through final exact rescan, including "
                    "seed, row selection, search and hits/support; excludes parsing, startup, "
                    "validation, serialization and reporting"),
            subprocess_wall_ns="driver wall ns for whole child invocation including stdin/stdout I/O",
            comparison="raw trials only; do not pair ratios across separate runs"))
    statuses, first, errors = Counter(), {}, []
    with args.output.open("x", encoding="utf-8") as stream:
        write(stream, header)
        # This single-threaded driver's children inherit the one-CPU mask at exec.
        try:
            os.sched_setaffinity(0, {args.cpu})
            for id, case, v, r in schedule(cases, variants, args.rounds):
                trial = attempt(commands[v], case, v, r, id, args, first)
                statuses[trial["status"]] += 1
                write(stream, trial)
                if trial["status"] == "interrupted":
                    break
        except (OSError, KeyboardInterrupt) as exc:
            errors.append(f"run aborted: {exc}")
        finally:
            try:
                os.sched_setaffinity(0, affinity)
            except OSError as exc:
                errors.append(f"affinity restore failed: {exc}")
        for original in (source, binary):
            try:
                require(artifact(Path(original["path"])) == original, "artifact hash changed")
            except (OSError, ValueError):
                errors.append(f"artifact missing or changed: {original['path']}")
        total = len(cases)*len(variants)*args.rounds
        passed = statuses["ok"] == total and not errors
        write(stream, dict(type="summary", status="verified" if passed else "failed",
                           planned_trials=total, statuses=statuses, errors=errors))
    print(f"nearest: {statuses['ok']}/{total} trials validated; see {args.output}",
          file=sys.stdout if passed else sys.stderr)
    return 0 if passed else 1


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_dir", type=Path, help="directory with the eight pinned input JSON files")
    parser.add_argument("--root", required=True, type=Path, help="max-cover-sphere project root")
    parser.add_argument("--source", type=Path, help="nearest.cpp (hashed, not built by this driver)")
    parser.add_argument("--binary", type=Path, help="compiled nearest executable")
    parser.add_argument("--output", type=Path, help="new JSONL log (never overwrite)")
    parser.add_argument("--rounds", type=int, help="positive number of timed rounds")
    parser.add_argument("--timeout", type=float, default=120, help="per-process timeout in seconds")
    parser.add_argument("--cpu", type=int, default=6, help="single Linux CPU id (default: 6)")
    parser.add_argument("--cases", nargs="+", help="case ids in requested order (default: manifest)")
    parser.add_argument("--variants", nargs="+", choices=list(MODES), help="base variant order")
    parser.add_argument("--compiler-flags", help="exact build flags e.g. --compiler-flags='-O3' (metadata)")
    parser.add_argument("--build-command", help="build command for metadata only")
    parser.add_argument("--prepare-only", action="store_true", help="print case stdin digests only")
    args = parser.parse_args(argv)
    if not args.prepare_only and (
        None in (args.source, args.binary, args.output, args.rounds, args.compiler_flags)
        or args.rounds <= 0 or not math.isfinite(args.timeout) or args.timeout <= 0 or args.cpu < 0
    ):
        parser.error("benchmark needs --source, --binary, --output, --rounds R>0, "
                     "--compiler-flags, a positive finite timeout and a nonnegative CPU id")
    try:
        args.root, args.input_dir = args.root.resolve(), args.input_dir.resolve()
        variants = ordered_subset(args.variants, MODES, "--variants")
        pins, cases = prepare(args.root / "benchmarks/registration", args.input_dir, args.cases)
        if args.prepare_only:
            write(sys.stdout, [{"id": id, "stdin_sha256": digest(c.payload)} for id, c in cases.items()])
            return 0
        return run(args, pins, cases, variants)
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"nearest: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
