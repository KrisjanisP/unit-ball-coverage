import contextlib
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import depth
import paired
import replay


SEED = (0, 0, 0)
TANGENT = ((7, 0, 0, 0), (-3, 2, 0, 0), (20, 6, 0, 0))
ISOLATED = (TANGENT[0], TANGENT[2])


class VariantTests(unittest.TestCase):
    def test_tangent_pair_and_isolated_point(self):
        sizes = [(1, 3), (2, 3), (1, 2), (1, 2), (1, 2)]
        for variant, (solves, rows) in zip(paired.VARIANTS, sizes):
            with self.subTest(variant=variant), paired.instrument(variant) as counts:
                result = paired.measure(TANGENT, 1, SEED, variant, timed=False)
                self.assertEqual(result["solves"], solves)
                self.assertEqual(result["candidate_rows"], rows)
                self.assertEqual(result["supplied_covered_ids"], (7,))
                self.assertEqual(result["covered_ids"], (-3, 7))
                self.assertEqual(result["centre2"], (2, 0, 0))
                self.assertEqual(result["best_local_count"], 2)
                self.assertEqual(result["boxes_generated"], counts["box_candidate_calls"] + solves)
                self.assertGreaterEqual(counts["point_distance_tests"], 2*len(TANGENT))
                if variant == "core":
                    self.assertEqual(counts["graph_distance_tests"], 1)
                else:
                    self.assertNotIn("graph_distance_tests", counts)
                if variant == "whole":
                    self.assertEqual(counts["box_distance_tests"], 6)
                    self.assertEqual(counts["point_distance_tests"], 17)
                if variant == "union":
                    self.assertEqual(result["retained_labels"], (7, -3))

    def test_zero_seed_and_positive_tie(self):
        for variant in paired.VARIANTS:
            with self.subTest(variant=variant):
                result = paired.measure(ISOLATED, 1, (100, 0, 0), variant, timed=True)
                self.assertEqual((result["supplied_count"], result["count"]), (0, 1))
                self.assertGreater(result["solves"], 0)
                self.assertTrue(all(type(ns) is int and ns >= 0 for ns in result["timing"].values()))
                with paired.instrument(variant) as counts:
                    result = paired.measure(ISOLATED, 1, SEED, variant, timed=False)
                self.assertEqual(result["centre2"], SEED)
                self.assertEqual(result["covered_ids"], (7,))
                if variant in ("large", "union", "core"):
                    self.assertEqual(result["solves"], 0)
                    self.assertIsNone(result["best_local_count"])
                    self.assertEqual(counts["covered_calls"], 2)
                    self.assertEqual(counts["point_distance_tests"], 2*len(ISOLATED))

    def test_union_deduplicates_overlapping_leaves_in_original_order(self):
        points = ((-1, 7, 0, 0), (8, 0, 0, 0), (7, 3, 0, 0), (-3, 4, 0, 0),
                  (11, 12, 0, 0), (2, 6, 0, 0))
        large = list(paired.select_jobs(points, 1, 2, "large"))
        union, = paired.select_jobs(points, 1, 2, "union")
        self.assertEqual(list(map(len, large)), [3, 4])
        self.assertEqual(union, points[:4] + points[5:])

    def test_zero_radius_core_retains_coincident_labels_in_original_order(self):
        points = ((5, -2, 0, 0), (2, 2, 0, 0), (-3, -2, 0, 0))
        core, = paired.select_jobs(points, 0, 1, "core")
        self.assertEqual(core, (points[0], points[2]))

    def test_unsettled_search_propagates_and_instrumentation_restores(self):
        # This optimum is at the boundary, off all rational midpoint samples
        # made by this particular search with a unit integer grid.
        points = ((7, 0, 0, 0), (-3, 0, 0, 0), (20, 6, 0, 0))
        original = depth.covered_ids
        with self.assertRaisesRegex(ArithmeticError, "grid exhausted"):
            with paired.instrument("whole"):
                paired.measure(points, 0, (6, 0, 0), "whole", timed=False)
        self.assertIs(depth.covered_ids, original)


class DriverTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name)
        self.case = self.path / "tangent.json"
        self.case.write_text(json.dumps({
            "sets": [{"id": "reference", "pose": [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
                      "indices": [7]}],
            "evidence": {"diagnosticTolerance": 1},
            "proposals": [{"id": label, "source": [0, 0, 0], "target": [x, y, z]}
                          for label, x, y, z in TANGENT],
        }), encoding="utf-8")
        self.manifest = [{"id": "tangent", "voxelSize": 1, "epsilon": 2}]
        self.pins = {"manifest.json": replay.digest(json.dumps(self.manifest).encode()),
                     self.case.name: replay.digest(self.case.read_bytes())}
        self.expected = depth.solve(self.case)
        self.report = self.path / "depth.json"
        self.output = self.path / "trials.jsonl"

    def write_report(self):
        self.report.write_text(json.dumps({
            "script_sha256": replay.digest(Path(depth.__file__).read_bytes()),
            "manifest_sha256": self.pins["manifest.json"],
            "cases": [{"id": "tangent", **self.expected}],
        }), encoding="utf-8")

    def read_output(self):
        return [json.loads(line) for line in self.output.read_text(encoding="utf-8").splitlines()]

    def test_real_workers_five_rounds_then_verify(self):
        original = paired.run_worker
        launches = []

        def launch(command, timeout):
            self.assertFalse(self.report.exists(), "answer materialized during measured phase")
            result = original(command, timeout)
            launches.append(command)
            if len(launches) == 30:
                self.write_report()
            return result

        with patch.object(replay, "validate_inputs", return_value=(self.pins, self.manifest)) as validate, \
             patch.object(paired, "DEPTH_REPORT", self.report), \
             patch.object(paired, "run_worker", side_effect=launch):
            self.assertEqual(paired.run(self.path, 5, self.output, 10), 0)
            validate.assert_called_once_with(self.path, fetch=False)
            with self.assertRaises(FileExistsError):
                paired.run(self.path, 5, self.output, 10)

        metadata, *trials, summary = self.read_output()
        self.assertEqual(metadata["case_order"], ["tangent"])
        self.assertNotIn(str(self.path), json.dumps(metadata))
        self.assertEqual(metadata["python_hash_seed"], paired.HASH_SEED)
        self.assertEqual(summary["status"], "verified")
        self.assertEqual(summary["validated_trials"], 30)
        self.assertEqual(summary["verified_optima"], {"tangent": 2})
        for r in range(6):
            rows = trials[5*r:5*r+5]
            start = r % 5
            self.assertEqual(tuple(row["variant"] for row in rows),
                             paired.VARIANTS[start:] + paired.VARIANTS[:start])
            self.assertEqual({row["round"] for row in rows}, {r+1 if r < 5 else None})
            for row in rows:
                self.assertEqual(row["result"]["covered_ids"], [-3, 7])
                self.assertIs(row["reproducible"], True if r else None)
                self.assertEqual(row["instrumented"], r == 5)
                self.assertEqual(row["result"]["timing"] is None, r == 5)
                self.assertEqual(row["result"]["distance_metrics"] is None, r < 5)

    def test_rejects_bad_depth_seed_and_disagreeing_global_count(self):
        pin = self.pins[self.case.name]
        self.expected["supplied_covered_ids"] = [20]
        with self.assertRaisesRegex(ValueError, "supplied_covered_ids"):
            paired.bind_case(self.case, pin, self.manifest[0], self.expected)
        self.expected["supplied_covered_ids"] = [7]
        bound = paired.bind_case(self.case, pin, self.manifest[0], self.expected)
        result = json.loads(json.dumps(paired.worker(self.path, "tangent", "whole", False)))
        result["best_local_count"] = 1
        with self.assertRaisesRegex(ValueError, "global rescan disagrees"):
            paired.verify_trial(result, bound, pin)

    def test_all_failures_logged_and_return_nonzero(self):
        self.write_report()
        responses = [dict(status="timeout")] + [dict(status="error")] * 4
        with patch.object(replay, "validate_inputs", return_value=(self.pins, self.manifest)), \
             patch.object(paired, "DEPTH_REPORT", self.report), \
             patch.object(paired, "run_worker", side_effect=responses), \
             contextlib.redirect_stderr(StringIO()):
            self.assertEqual(paired.run(self.path, 0, self.output, 10), 1)
        _, *trials, summary = self.read_output()
        self.assertEqual([row["status"] for row in trials], ["timeout"] + ["error"] * 4)
        self.assertTrue(all(row["instrumented"] for row in trials))
        self.assertEqual(summary["status"], "failed")
        self.assertEqual(summary["worker_failures"], 5)

    def test_worker_timeout_nonzero_exit_and_fixed_seed(self):
        command = [sys.executable, "-B", "-c"]
        record = paired.run_worker(command + ["import time; time.sleep(5)"], 0.05)
        self.assertEqual(record["status"], "timeout")
        record = paired.run_worker(command + ["raise ArithmeticError('unsettled')"], 5)
        self.assertEqual(record["status"], "error")
        self.assertEqual(record["returncode"], 1)
        self.assertIn("ArithmeticError: unsettled", record["stderr"])
        record = paired.run_worker(command + [
            "import json, os; print(json.dumps({'seed': os.environ['PYTHONHASHSEED']}))"
        ], 5)
        self.assertEqual(record["result"], {"seed": paired.HASH_SEED})

    def test_cli_rejects_unpinned_input_offline(self):
        command = [sys.executable, "-B", paired.HERE / "paired.py",
                   self.path, "--rounds", "0", "--output", self.output]
        proc = subprocess.run(command, capture_output=True, text=True, timeout=5)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("missing input files", proc.stderr)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
