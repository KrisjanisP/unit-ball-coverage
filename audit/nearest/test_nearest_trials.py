"""Synthetic log mutations: no experiment output or pinned exports needed."""

from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check_nearest import Case, DEPTHS, verify_result
from check_nearest_trials import (PINS, artifact_hashes, audit_log, digest, metres6,
                                  same_distance, selected_labels)


CASES = dict.fromkeys(DEPTHS, Case((20, 13, -1, 8),
                                  ((0, 0, 0), (9, 0, 0), (10, 0, 0), (10, 0, 0)),
                                  2, (0, 0, 0), 3, 10))
INPUT_PINS = {f"{name}.json": digest(name.encode()) for name in ("manifest", *CASES)}
ARTIFACTS = dict(source=digest(b"cpp"), driver=digest(b"python"), binary=digest(b"executable"))


def jsonl(rows):
    return "".join(json.dumps(row) + "\n" for row in rows).encode("ascii")


def stamp_trial(row):
    # Independent template, including the final newline and the C++ field order.
    x = row["result"]
    centre, s = x["centre"], x["stats"]
    raw = ('{"count":%d,"ids":%s,"seed_count":%d,"rows":%d,"support":%s,'
           '"centre":{"d":%s,"a":%s,"b":%s,"q":%s},"stats":{"anchors":%d,"pairs":%d,'
           '"triples":%d,"normal_rejected":%d,"scored":%d,"updates":%d},'
           '"wall_ns":%d,"cpu_ns":%d}\n') % (
               x["count"], json.dumps(x["ids"], separators=(",", ":")), x["seed_count"], x["rows"],
               json.dumps(x["support"], separators=(",", ":")),
               json.dumps(centre["d"]), json.dumps(centre["a"], separators=(",", ":")),
               json.dumps(centre["b"], separators=(",", ":")), json.dumps(centre["q"]),
               s["anchors"], s["pairs"], s["triples"], s["normal_rejected"], s["scored"], s["updates"],
               x["wall_ns"], x["cpu_ns"])
    row["stdout"] = dict(bytes=len(raw), sha256=digest(raw.encode("ascii")))


def fixture(variants=("whole", "union", "plain", "full"), rounds=8):
    variants = list(variants)
    binary = "/old/path/executable"
    commands = {"whole": [binary], "union": [binary, "--union"], "plain": [binary, "--no-normal"],
                "full": [binary, "--no-miss"]}
    payload = b"4 2 0 0 0\n20 0 0 0\n13 9 0 0\n-1 10 0 0\n8 10 0 0\n"
    header = dict(
        type="header", schema=1, started_utc="2026-12-22T12:10:22.530836+00:00",
        root="/old/root", input_dir="/old/inputs", inputs_sha256=INPUT_PINS, registration_pins=PINS,
        driver=dict(path="/old/bench_nearest.py", sha256=ARTIFACTS["driver"]),
        source=dict(path="/old/nearest.cpp", sha256=ARTIFACTS["source"]),
        binary=dict(path=binary, sha256=ARTIFACTS["binary"]), compiler_flags="-O3", build_command=None,
        commands={v: commands[v] for v in variants}, invocation=["python3", "-B", "bench_nearest.py"],
        case_order=list(CASES), variant_order=variants, rounds=rounds, timeout_s=120.0,
        variant_schedule="left rotation by (zero-based round + case index) mod variant count",
        scale_policy=dict(extra_bits=0, denominator="LCM of exact vote, radius and seed denominators"),
        cases={i: dict(scale="10", stdin_sha256=digest(payload), n=4, seed_count=1, optimum=3, union_rows=3)
               for i in CASES},
        environment=dict(python="3.14", child_env={"LC_ALL": "C", "TZ": "UTC"},
                         parent_affinity=[0, 3, 6, 8], child_affinity=[6], child_cwd="/old/root"),
        host=dict(uname=dict(system="Linux", node="host", release="1", version="1", machine="x86_64",
                             processor=""), cpu_model="synthetic", logical_cpus=9),
        timing_boundary=dict(
            result=("solver wall/cpu ns after input validation through final exact rescan, including "
                    "seed, row selection, search and hits/support; excludes parsing, startup, "
                    "validation, serialization and reporting"),
            subprocess_wall_ns="driver wall ns for whole child invocation including stdin/stdout I/O",
            comparison="raw trials only; do not pair ratios across separate runs"))
    rows = [header]
    for r in range(rounds):
        for i, name in enumerate(CASES):
            shift = (r+i) % len(variants)
            for v in variants[shift:] + variants[:shift]:
                base = {"whole": 1000, "union": 800, "plain": 1500, "full": 2000}[v]
                # Intentionally differs from C++ object-key order.
                result = dict(wall_ns=base + (3*r % 8), cpu_ns=base, rows=3 if v == "union" else 4,
                              centre=dict(a=["8", "0", "0"], b=["0", "0", "0"], d="1", q="0"),
                              stats=dict(scored=1, pairs=0, triples=0, updates=1, normal_rejected=0,
                                         anchors=4 if v == "full" else 3),
                              support=[-1], ids=[13, -1, 8], count=3, seed_count=1)
                row = dict(type="trial", id=name, round=r+1, variant=v, scale="10", result=result,
                           status="ok", errors=[], returncode=0, reproducible=True if r else None,
                           subprocess_wall_ns=base+100, stderr=dict(bytes=0, sha256=digest(b"")))
                stamp_trial(row)
                rows.append(row)
    total = len(rows)-1
    rows.append(dict(type="summary", status="verified", planned_trials=total,
                     statuses={"ok": total}, errors=[]))
    return rows


def audit(rows, **kwargs):
    return audit_log(jsonl(rows), CASES, INPUT_PINS, ARTIFACTS, **kwargs)


class NearestTrialTests(unittest.TestCase):
    def test_full_and_exact_statistics(self):
        with patch("check_nearest_trials.verify_result", wraps=verify_result) as certify:
            report = audit(fixture())
        self.assertEqual(certify.call_count, 7)
        self.assertEqual(report["trials"], 224)
        case = report["cases"]["studyroom"]
        self.assertEqual((case["count"], case["seed_count"], case["r"], case["nearest_m"]),
                         (3, 1, "1/5", "0.800000"))
        whole = case["variants"]["whole"]
        self.assertEqual(whole["seed_intersection"], 0)
        self.assertEqual(whole["counters"]["anchors"], 3)
        self.assertEqual(whole["wall_ms"], dict(min="0.001", median="0.0010035", max="0.001007"))
        self.assertEqual(case["wall_median_ratios"]["whole/union"], str(Fraction(2007, 1607)))

    def test_pilot_permutation_and_smoke(self):
        rows = fixture(("full", "union", "plain"), 1)
        rows[0]["environment"]["child_affinity"] = [3]
        self.assertEqual(audit(rows, pilot=True)["variant_order"], ["full", "union", "plain"])
        self.assertEqual(audit(fixture(rounds=4), rounds=4)["trials"], 112)
        with self.assertRaisesRegex(ValueError, "rounds"):
            audit(fixture(rounds=4))
        with self.assertRaisesRegex(ValueError, "variant_order"):
            audit(fixture(("union", "whole", "plain", "full")))

    def test_header_mutations(self):
        rows = fixture(("whole", "union", "plain"), 1)
        mutations = (
            (("schema",), True, "schema"), (("timeout_s",), 119.9, "timeout_s"),
            (("variant_order",), ["whole", "union", "whole"], "variant_order"),
            (("variant_order",), [], "variant_order"), (("case_order",), list(CASES)[1:], "case_order"),
            (("build_command",), [], "build"), (("invocation",), [], "invocation"),
            (("registration_pins", "depth.py"), "0"*64, "registration_pins"),
            (("inputs_sha256", "manifest.json"), "0"*64, "inputs_sha256"),
            (("source", "sha256"), digest(b"other cpp"), "source.sha256"),
            (("driver", "sha256"), digest(b"other driver"), "driver.sha256"),
            (("binary", "sha256"), digest(b"other binary"), "binary.sha256"),
            (("commands", "plain"), ["/old/path/executable"], "commands.plain"),
            (("commands", "whole"), ["/old/path/executable", "--no-normal"], "commands.whole"),
            (("cases", "resso", "stdin_sha256"), "0"*64, "stdin_sha256"),
            (("cases", "hotel", "n"), 5, "cases.hotel.n"),
            (("cases", "hotel", "scale"), "100", "scale"),
            (("cases", "hotel", "union_rows"), 4, "union_rows"),
            (("scale_policy", "extra_bits"), False, "extra_bits"),
            (("environment", "child_env", "LC_ALL"), "en_US", "child_env"),
            (("environment", "child_cwd"), "/different", "child_cwd"),
            (("environment", "child_affinity"), [True], "child_affinity"),
            (("environment", "parent_affinity"), [0, 6, 6], "parent_affinity"),
            (("environment", "child_affinity"), [7], "child_affinity"),
            (("host", "logical_cpus"), True, "logical_cpus"),
            (("timing_boundary", "comparison"), "pooled", "timing_boundary"),
        )
        for path, value, error in mutations:
            with self.subTest(path=path):
                copy = deepcopy(rows)
                obj = copy[0]
                for key in path[:-1]:
                    obj = obj[key]
                obj[path[-1]] = value
                with self.assertRaisesRegex(ValueError, error):
                    audit(copy, pilot=True)
        rows = fixture()
        rows[0]["environment"]["child_affinity"] = [3]
        with self.assertRaisesRegex(ValueError, "child_affinity"):
            audit(rows)

    def test_trial_and_summary_mutations(self):
        rows = fixture(("whole", "union", "plain"), 1)
        mutations = (
            (1, ("round",), True, "round"), (1, ("id",), "hotel", "trial.id"),
            (1, ("returncode",), False, "returncode"), (1, ("status",), "timeout", "status"),
            (1, ("reproducible",), True, "reproducible"), (1, ("scale",), "100", "scale"),
            (1, ("subprocess_wall_ns",), -1, "subprocess_wall_ns"),
            (1, ("result", "wall_ns"), 1000.0, "invalid time"), (1, ("result", "cpu_ns"), True, "invalid time"),
            (1, ("result", "count"), 2, "result.count"), (1, ("result", "seed_count"), True, "seed_count"),
            (1, ("result", "stats", "extra"), 0, "wrong fields"),
            (1, ("result", "stats", "updates"), False, "invalid counter"),
            (1, ("result", "stats", "anchors"), 4, "anchors"),
            (2, ("result", "rows"), 4, "rows"), (2, ("result", "support"), [20], "support"),
            (3, ("result", "stats", "normal_rejected"), 1, "plain"),
            (1, ("stderr", "sha256"), "a"*64, "stderr"), (1, ("stderr", "bytes"), 1, "stderr"),
            (1, ("stdout", "bytes"), 0, "stdout"), (1, ("stdout", "sha256"), "0"*64, "stdout"),
            (-1, ("statuses", "ok"), 7, "summary"), (-1, ("errors",), ["aborted"], "summary"),
        )
        for i, path, value, error in mutations:
            with self.subTest(i=i, path=path, value=value):
                copy = deepcopy(rows)
                obj = copy[i]
                for key in path[:-1]:
                    obj = obj[key]
                obj[path[-1]] = value
                with self.assertRaisesRegex(ValueError, error):
                    audit(copy, pilot=True)
        reordered = deepcopy(rows)
        reordered[4:6] = reordered[4:6][::-1]
        with self.assertRaisesRegex(ValueError, "trial.variant"):
            audit(reordered, pilot=True)
        with self.assertRaisesRegex(ValueError, "wrong number"):
            audit(rows[:1]+rows[2:], pilot=True)

    def test_rehashed_nondeterminism_rejected(self):
        rows = fixture()
        rows[29]["result"]["stats"]["scored"] += 1
        stamp_trial(rows[29])
        with self.assertRaisesRegex(ValueError, "repeat differs"):
            audit(rows)
        rows[29]["reproducible"] = 1
        with self.assertRaisesRegex(ValueError, "reproducible"):
            audit(rows)

    def test_rehashed_valid_distinct_witness_and_invalid_secondary(self):
        rows = fixture(("whole", "union"), 1)
        rows[2]["result"]["support"] = [8]  # coincident site
        stamp_trial(rows[2])
        with patch("check_nearest_trials.verify_result", wraps=verify_result) as certify:
            report = audit(rows, pilot=True)
        self.assertEqual(certify.call_count, 8)
        self.assertEqual(report["cases"]["studyroom"]["distinct_witnesses"], 2)
        result = rows[2]["result"]
        result["centre"]["a"][0] = "11"  # same count and hits; farther from seed
        result["support"] = [13]  # still tight
        stamp_trial(rows[2])
        with self.assertRaisesRegex(ValueError, "objective proof failed:.*negative multiplier"):
            audit(rows, pilot=True)

    def test_jsonl_integrity(self):
        raw = jsonl(fixture(("whole",), 1))
        for mutated, error in (
            (raw.replace(b'"schema": 1', b'"schema": 1, "schema": 1', 1), "duplicate"),
            (raw.replace(b"120.0", b"NaN", 1), "nonfinite"), (raw[:-1], "newline"),
            (raw.replace(b"\n", b"\n\n", 1), "line 2"),
        ):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                audit_log(mutated, CASES, INPUT_PINS, ARTIFACTS, pilot=True)

    def test_actual_named_artifacts_override_recorded_locations(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "src").mkdir()
            (path / "pilots").mkdir()
            (path / "src/nearest.cpp").write_bytes(b"cpp")
            (path / "pilots/bench_nearest.py").write_bytes(b"python")
            binary = path / "renamed"
            binary.write_bytes(b"executable")
            actual = artifact_hashes(path, binary)
            raw = jsonl(fixture(("whole",), 1))
            self.assertTrue(audit_log(raw, CASES, INPUT_PINS, actual, pilot=True)["binary_hash_checked"])
            unchecked = artifact_hashes(path, None)
            self.assertFalse(audit_log(raw, CASES, INPUT_PINS, unchecked, pilot=True)["binary_hash_checked"])
            (path / "nearest.cpp").write_bytes(b"wrong flat file")
            with self.assertRaisesRegex(ValueError, "source.sha256"):
                audit_log(raw, CASES, INPUT_PINS, artifact_hashes(path, binary), pilot=True)

    def test_closed_union_and_exact_distance_comparisons(self):
        case = Case((1, 2, 3, 4), ((0, 0, 0), (2, 0, 0), (4, 0, 0), (7, 0, 0)), 1, (0, 0, 0), 2)
        self.assertEqual(selected_labels(case, 1), {1, 2, 3, 4})
        self.assertTrue(same_distance((1, 2, 2, 3), (2, 2, 8, 6)))
        self.assertTrue(same_distance((1, 2, 9, 2), (7, 0, 0, 2)))
        self.assertFalse(same_distance((1, 2, 2, 3), (2, 2, 9, 6)))
        self.assertEqual(metres6((2, 0, 0, 1), 1), "1.414214")
        # 2.5 micrometres; perturb its square slightly on either side,
        # too little for a float to distinguish, with an irrational term.
        n = 10**80
        self.assertEqual(metres6((25*n, -1, 2, 4*n), 10**6), "0.000002")
        self.assertEqual(metres6((25*n, 1, 2, 4*n), 10**6), "0.000003")
        self.assertEqual(metres6((25, 0, 0, 4), 10**6), "0.000002")
        self.assertEqual(metres6((49, 0, 0, 4), 10**6), "0.000004")


if __name__ == "__main__":
    unittest.main()
