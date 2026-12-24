#!/usr/bin/env python3
"""Replay each pinned case once per profile variant (Linux, stdlib)."""

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import platform
import re
import selectors
import subprocess
import sys
from time import monotonic

import bench_nearest as bench


FLAGS = {"whole": ["--profile"], "union": ["--profile", "--union"]}
SCALE_POLICY = {"extra_bits": 0, "denominator": "LCM of exact vote, radius and seed denominators"}
STREAM_LIMIT = 8 * 1024 * 1024  # per stream, in memory; no raw output is written
CHUNK = 64 * 1024
DECIMAL = re.compile(r"-?[0-9]+")


def parse_result(raw):
    line = raw.removesuffix(b"\n").removesuffix(b"\r")
    bench.require(line and b"\n" not in line and b"\r" not in line,
                  "expected exactly one stdout line")
    try:
        obj = json.loads(line.decode("utf-8"), object_pairs_hook=bench.distinct_object,
                         parse_constant=bench.reject_constant)
    except (ValueError, RecursionError):
        raise ValueError("invalid or ambiguous UTF-8 JSON") from None
    counts = {"seed_count", "rows"} | bench.TIMERS
    bench.require(type(obj) is dict and obj.keys() == counts | {"frontier", "stats"},
                  "bad profile result keys")
    bench.require(all(bench.valid_count(obj[k]) for k in counts), "bad counts or times")
    stats = obj["stats"]
    bench.require(type(stats) is dict and bench.COUNTERS <= stats.keys()
                  and not bench.TIMERS & stats.keys() and all(map(bench.valid_count, stats.values())),
                  "bad stats counters")
    frontier = obj["frontier"]
    bench.require(type(frontier) is list and frontier, "expected a nonempty frontier")
    for record in frontier:
        bench.require(type(record) is dict and record.keys() == {"count", "support", "centre"}
                      and bench.valid_count(record["count"]), "bad frontier record")
        support = record["support"]
        bench.require(bench.integer_list(support) and len(support) == len(set(support)) <= 3,
                      "bad frontier support")
        centre = record["centre"]
        bench.require(type(centre) is dict and centre.keys() == {"a", "b", "d", "q"},
                      "bad frontier centre keys")
        for key in ("a", "b"):
            bench.require(type(centre[key]) is list and len(centre[key]) == 3,
                          "bad frontier centre vector")
        values = [centre["d"], centre["q"], *centre["a"], *centre["b"]]
        bench.require(all(type(x) is str and DECIMAL.fullmatch(x) for x in values),
                      "frontier centre components must be decimal integer strings")
        d, q = centre["d"], centre["q"]
        bench.require(not d.startswith("-") and d.strip("0")
                      and (not q.startswith("-") or not q[1:].strip("0")),
                      "frontier centre requires d > 0 and q >= 0")
    return obj


def validate(obj, case, variant):
    frontier = obj["frontier"]
    seed_count = len(case.seed_ids)
    labels = case.union if variant == "union" else {row[0] for row in case.points}
    checks = [
        (obj["seed_count"] == seed_count, f"seed_count != {seed_count}"),
        (obj["rows"] == len(labels), f"rows != expected selected row count {len(labels)}"),
        (frontier[0] == {"count": seed_count, "support": [],
                        "centre": {**bench.SEED, "a": list(map(str, case.seed))}},
         "frontier must start with the canonical seed"),
        (all(a["count"] < b["count"] for a, b in zip(frontier, frontier[1:])),
         "frontier counts must strictly increase"),
        (frontier[-1]["count"] == case.optimum,
         f"terminal count != pinned optimum {case.optimum}"),
        (all(row["support"] and labels.issuperset(row["support"]) for row in frontier[1:]),
         "nonseed support must be nonempty and contain only selected labels"),
    ]
    return [message for ok, message in checks if not ok]


def attempt(command, case, variant, args):
    """Hash both streams incrementally and never emit them as raw text."""
    meta = {"status": "ok", "errors": [], "returncode": None}
    channels = {name: {"bytes": 0, "complete": False} for name in ("stdout", "stderr")}
    digests = {name: sha256() for name in channels}
    stdout = bytearray()
    deadline = monotonic() + args.timeout
    proc = result = None
    try:
        proc = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, env=bench.CHILD_ENV, cwd=args.root)
        with selectors.DefaultSelector() as selector:
            for name in ("stdin", *channels):
                stream = getattr(proc, name)
                os.set_blocking(stream.fileno(), False)
                selector.register(stream, selectors.EVENT_WRITE if name == "stdin"
                                  else selectors.EVENT_READ, name)
            pending = memoryview(case.payload)
            while selector.get_map():
                remaining = deadline - monotonic()
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(command, args.timeout)
                for key, _ in selector.select(remaining):
                    stream, name = key.fileobj, key.data
                    try:
                        if name == "stdin":
                            try:
                                if pending:
                                    pending = pending[os.write(key.fd, pending[:CHUNK]):]
                            except BrokenPipeError:
                                pending = pending[:0]
                            if pending:
                                continue
                        else:
                            chunk = os.read(key.fd, CHUNK)
                            if chunk:
                                channel = channels[name]
                                channel["bytes"] += len(chunk)
                                digests[name].update(chunk)
                                if channel["bytes"] > STREAM_LIMIT:
                                    raise OverflowError(f"{name} exceeded {STREAM_LIMIT} bytes")
                                if name == "stdout":
                                    stdout.extend(chunk)
                                continue
                            channels[name]["complete"] = True
                    except BlockingIOError:
                        continue
                    selector.unregister(stream)
                    stream.close()
        proc.wait(timeout=max(0, deadline - monotonic()))
        if proc.returncode:
            meta.update(status="process_error", errors=[f"exit status {proc.returncode}"])
    except subprocess.TimeoutExpired:
        meta.update(status="timeout", errors=[f"exceeded {args.timeout:g} s timeout"])
    except OverflowError as exc:
        meta.update(status="output_limit", errors=[str(exc)])
    except OSError as exc:
        meta.update(status="spawn_error" if proc is None else "io_error",
                    errors=[f"{type(exc).__name__}: {exc.strerror}"])
    except KeyboardInterrupt:
        meta.update(status="interrupted", errors=["interrupted by operator"])
    finally:
        if proc is not None:
            if proc.poll() is None:
                proc.kill()
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                stream.close()
            meta["returncode"] = proc.wait()
        for name, channel in channels.items():
            meta[name] = {**channel, "sha256": digests[name].hexdigest()}
    # A nonzero child can still have emitted a complete, schema-valid profile.
    if meta["stdout"]["complete"]:
        try:
            result = parse_result(stdout)
        except ValueError as exc:
            if meta["status"] == "ok":
                meta.update(status="schema_error", errors=[str(exc)])
        else:
            errors = validate(result, case, variant)
            if errors:
                if meta["status"] == "ok":
                    meta["status"] = "validation_error"
                meta["errors"].extend(errors)
    return result, meta


def write_json(path, obj):
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        print(json.dumps(obj, sort_keys=True, indent=2, allow_nan=False), file=stream)


def run(args, pins, cases):
    bench.require(len(cases) == 7, "expected all seven pinned cases")
    source, binary = bench.artifact(args.source.resolve()), bench.artifact(args.binary.resolve())
    affinity = sorted(os.sched_getaffinity(0))
    bench.require(args.cpu in affinity, f"CPU {args.cpu} is not in allowed affinity {affinity}")
    commands = {mode: [binary["path"], *flags] for mode, flags in FLAGS.items()}
    out = args.output_dir.absolute()
    out.mkdir()  # No exist_ok: reject all reruns to the same directory.
    case_info = {
        id: {"scale": str(case.scale), "stdin_sha256": bench.digest(case.payload),
             "n": len(case.points), "seed_count": len(case.seed_ids), "optimum": case.optimum,
             "union_rows": len(case.union)}
        for id, case in cases.items()
    }
    provenance = {
        "schema": 1, "started_utc": datetime.now(timezone.utc).isoformat(),
        "root": str(args.root), "input_dir": str(args.input_dir), "case_order": list(cases),
        "inputs_sha256": pins, "registration_pins": bench.PINS, "cases": case_info,
        "scale_policy": SCALE_POLICY, "source": source, "binary": binary,
        "driver": bench.artifact(Path(__file__).resolve()),
        "prepare_driver": bench.artifact(Path(bench.__file__).resolve()),
        "variant_order": list(FLAGS), "flags": FLAGS, "commands": commands,
        "invocation": getattr(sys, "orig_argv", sys.argv), "timeout_s": args.timeout,
        "cpu": args.cpu, "parent_affinity": affinity, "child_affinity": [args.cpu],
        "child_env": bench.CHILD_ENV, "python": sys.version, "host": platform.uname()._asdict(),
        "cpu_model": bench.cpu_model(), "stream_limit_bytes": STREAM_LIMIT,
        "stream_hashes": "Hash of bytes read; complete means the stream reached EOF.",
        "timing": ("Untimed controls. Keep the emitted timing fields in the raw result logs only; "
                   "do not compare these times or use them as benchmark measurements."),
        "validation_scope": ("Structural replay against the pinned cases, including exact frontier "
                             "agreement between modes. Not an independent objective or witness check."),
    }
    trials = {mode: {id: (None, {"status": "not_run"}) for id in cases} for mode in FLAGS}
    errors = []
    try:
        # A fresh exec for each case inherits the single CPU selected on this thread.
        os.sched_setaffinity(0, {args.cpu})
        stopped = False
        for mode, command in commands.items():
            if stopped:
                break
            for id, case in cases.items():
                _, meta = trials[mode][id] = attempt(command, case, mode, args)
                if meta["status"] == "interrupted":
                    stopped = True
                    break
    except OSError as exc:
        errors.append(f"run aborted: {exc.strerror}")
    except KeyboardInterrupt:
        errors.append("interrupted by operator")
    finally:
        try:
            os.sched_setaffinity(0, affinity)
        except OSError as exc:
            errors.append(f"could not restore affinity: {exc.strerror}")

    for artifact in (source, binary, provenance["driver"], provenance["prepare_driver"]):
        try:
            unchanged = bench.artifact(Path(artifact["path"])) == artifact
        except OSError:
            unchanged = False
        if not unchanged:
            errors.append(f"artifact missing or changed: {artifact['path']}")

    records, comparisons = [], {}
    for id in cases:
        whole, wm = trials["whole"][id]
        union, um = trials["union"][id]
        if wm["status"] != "ok" or um["status"] != "ok":
            comparisons[id] = "not_compared"
        elif whole["frontier"] != union["frontier"]:
            comparisons[id] = "mismatch"
            errors.append(f"{id}: whole and union frontiers differ on pinned data")
        else:
            comparisons[id] = "equal"
            info = case_info[id]
            records.append({
                "id": id, "scale": info["scale"], "n": info["n"], "optimum": info["optimum"],
                "seed_count": info["seed_count"], "frontier": whole["frontier"],
                "variants": {mode: {"rows": obj["rows"], "stats": obj["stats"]}
                             for mode, obj in (("whole", whole), ("union", union))},
            })

    for mode, group in trials.items():
        with (out / f"{mode}.jsonl").open("x", encoding="utf-8", newline="\n") as stream:
            for id, (result, _) in group.items():
                bench.write(stream, {"id": id, "result": result})
    passed = len(records) == len(cases) and not errors
    if passed:
        write_json(out / "profiles.json",
                   {"schema": 1, "scale_policy": SCALE_POLICY, "cases": records})
    provenance.update(
        status="verified" if passed else "failed",
        finished_utc=datetime.now(timezone.utc).isoformat(),
        errors=errors, frontier_comparisons=comparisons,
        trials={mode: {id: meta for id, (_, meta) in group.items()}
                for mode, group in trials.items()},
    )
    write_json(out / "provenance.json", provenance)
    print(f"profiles: {len(records)}/{len(cases)} paired cases passed structural replay; see {out}",
          file=sys.stdout if passed else sys.stderr)
    return 0 if passed else 1


def main(argv=None):
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog=("To reproduce the deterministic artifact, rerun with the same pinned inputs and "
                "producer in a new scratch output directory. Compare profiles.json with cmp; only "
                "profiles.json need be copied into the project. Raw logs are untimed controls."),
    )
    parser.add_argument("input_dir", type=Path, help="directory with the eight pinned input JSON files")
    parser.add_argument("--root", required=True, type=Path, help="max-cover-sphere project root")
    parser.add_argument("--source", required=True, type=Path, help="nearest.cpp (hashed, not built)")
    parser.add_argument("--binary", required=True, type=Path, help="compiled nearest executable")
    parser.add_argument("--output-dir", required=True, type=Path, help="new directory (never overwrite)")
    parser.add_argument("--cpu", type=int, default=6, help="single Linux CPU id (default: 6)")
    parser.add_argument("--timeout", type=float, default=120, help="per-process timeout in seconds")
    args = parser.parse_args(argv)
    if not math.isfinite(args.timeout) or args.timeout <= 0 or args.cpu < 0:
        parser.error("timeout must be positive and finite; CPU id must be nonnegative")
    try:
        args.root, args.input_dir = args.root.resolve(), args.input_dir.resolve()
        pins, cases = bench.prepare(args.root / "benchmarks/registration", args.input_dir, None)
        return run(args, pins, cases)
    except (OSError, ValueError, KeyError) as exc:
        parser.exit(1, f"profiles: {exc}\n")


if __name__ == "__main__":
    sys.exit(main())
