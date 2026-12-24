import json
from fractions import Fraction
import sys
import unittest

import depth
import paired
import replay
import threshold
import verify


SEED = (0, 0, 0)
TANGENT = ((7, 0, 0, 0), (-3, 2, 0, 0), (20, 6, 0, 0))
OVERLAP = tuple((i, x, 0, 0) for i, x in enumerate((0, 80, 330, 350, 360, 410, 800, 860, 900)))


class SearchTests(unittest.TestCase):
    def test_closed_tangency_and_original_trace(self):
        baseline = depth.maximum_depth(TANGENT, 1, SEED)
        got = threshold.maximum_depth(TANGENT, 1, SEED)
        self.assertEqual(got[:2], ((2, 0, 0), (-3, 7)))
        self.assertEqual(got[:2], baseline[:2])
        self.assertEqual({k: v for k, v in got[2].items() if k != "witness_rule"},
                         {k: v for k, v in baseline[2].items() if k != "witness_rule"})
        for variant in threshold.VARIANTS:
            with self.subTest(variant=variant):
                result = threshold.measure(TANGENT, 1, SEED, variant, timed=False)
                self.assertEqual(result["covered_ids"], (-3, 7))
                self.assertEqual(result["centre2"], (2, 0, 0))

    def test_floor_at_or_above_root_is_not_a_witness(self):
        for incoming in (len(TANGENT), 10):
            with self.subTest(incoming=incoming):
                centre, ids, summary = threshold.maximum_depth(
                    TANGENT, 1, (100, 0, 0), incoming_threshold=incoming,
                    max_boxes=1, max_tree_depth=0)
                self.assertEqual((centre, ids), ((200, 0, 0), ()))
                self.assertEqual(summary["boxes_generated"], 1)
                self.assertEqual(summary["midpoints_tested"], 0)
                self.assertEqual(summary["max_terminal_upper_bound"], len(TANGENT))
                self.assertNotEqual(summary["max_terminal_upper_bound"], len(ids))

    def test_local_sample_below_floor_can_improve(self):
        # At x=0 the root midpoint witnesses one hit. After splitting, the
        # endpoint clusters each have bound two and need not be sampled.
        points = ((0, -8, 0, 0), (1, -8, 0, 0), (2, 0, 0, 0),
                  (3, 8, 0, 0), (4, 8, 0, 0))
        centre, hits, stats = threshold.maximum_depth(points, 1, (99, 0, 0), incoming_threshold=3)
        self.assertEqual((centre, hits), (SEED, (2,)))
        self.assertEqual(stats["witness_improvements"], 1)
        self.assertEqual(len(depth.maximum_depth(points, 1, (99, 0, 0))[1]), 2)

    def test_finite_limits_raise_instead_of_returning_partial_bounds(self):
        for limits in (dict(max_boxes=1), dict(max_tree_depth=0)):
            with self.subTest(limits=limits), self.assertRaisesRegex(ArithmeticError, "search limit"):
                threshold.maximum_depth(TANGENT, 1, SEED, incoming_threshold=1, **limits)
        coincident = ((7, 0, 0, 0), (-3, 0, 0, 0), (20, 6, 0, 0))
        with self.assertRaisesRegex(ArithmeticError, "integer grid exhausted"):
            threshold.maximum_depth(coincident, 0, (6, 0, 0), incoming_threshold=1)
        for settings in (dict(incoming_threshold=-1), dict(incoming_threshold=True),
                         dict(max_boxes=0), dict(max_tree_depth=-1)):
            with self.subTest(settings=settings), self.assertRaises(ValueError):
                threshold.maximum_depth(TANGENT, 1, SEED, **settings)


class MeasureTests(unittest.TestCase):
    def test_overlapping_jobs_fixed_before_sharing_and_no_cross_seed(self):
        supplied = (-5, 0, 0)
        jobs = tuple(paired.select_jobs(OVERLAP, 100, 2, "large"))
        self.assertEqual([[r[0] for r in rows] for rows in jobs],
                         [[0, 1, 2, 3, 4], [2, 3, 4, 5], [6, 7, 8]])
        restart = threshold.measure(OVERLAP, 100, supplied, "restart", timed=False)
        share = threshold.measure(OVERLAP, 100, supplied, "share", timed=False)
        for result in (restart, share):
            self.assertEqual(result["solves"], 3)
            self.assertEqual(result["candidate_rows"], 12)
            self.assertEqual(result["covered_ids"], (2, 3, 4, 5))
            self.assertEqual([j["rows"] for j in result["jobs"]], [5, 4, 3])
            self.assertEqual([j["local_initial_score"] for j in result["jobs"]], [2, 0, 0])
        self.assertEqual([j["ordered_labels_sha256"] for j in restart["jobs"]],
                         [j["ordered_labels_sha256"] for j in share["jobs"]])
        self.assertEqual([j["incoming_threshold"] for j in restart["jobs"]], [0, 0, 0])
        self.assertEqual([j["incoming_threshold"] for j in share["jobs"]], [2, 3, 4])
        self.assertEqual([j["local_witness_score"] for j in share["jobs"]], [3, 4, 0])
        first_centre2 = share["jobs"][0]["local_witness_centre2"]
        # The first improvement has four hits globally, but only three in
        # the leaf; it neither triggers a global rescan nor seeds leaf two.
        self.assertEqual(len(depth.covered_ids(OVERLAP, 100, first_centre2)), 4)
        self.assertEqual(len(depth.covered_ids(jobs[1], 100, first_centre2)), 4)
        final_job = share["jobs"][-1]
        self.assertEqual(final_job["local_witness_centre2"], (-10, 0, 0))
        self.assertEqual(final_job["terminal_upper_bound"], 3)
        self.assertEqual(final_job["boxes_generated"], 1)

    def test_seed_already_optimal_but_selected_job_maximum_is_smaller(self):
        coords = ((0, 0), (0, 0), (0, 0), (20, 0), (20, 4), (24, 0), (24, 4))
        points = tuple((i, 4*x, 4*y, 0) for i, (x, y) in enumerate(coords))
        share = threshold.measure(points, 4, SEED, "share", timed=False)
        restart = threshold.measure(points, 4, SEED, "restart", timed=False)
        self.assertEqual(share["count"], 3)
        self.assertEqual(share["centre2"], SEED)
        self.assertEqual(share["covered_ids"], (0, 1, 2))
        job, = share["jobs"]
        self.assertEqual((job["rows"], job["incoming_threshold"], job["local_initial_score"]),
                         (4, 3, 0))
        self.assertEqual(restart["best_local_witness_count"], 1)
        self.assertEqual(share["best_local_witness_count"], 0)
        self.assertGreater(job["terminal_upper_bound"], job["local_witness_score"])
        self.assertLess(share["boxes_generated"], restart["boxes_generated"])

    def test_strict_local_and_global_ties(self):
        points = ((0, 0, 0, 0), (1, 6, 0, 0))
        centre, ids, stats = threshold.maximum_depth(points, 1, SEED, incoming_threshold=1)
        self.assertEqual((centre, ids), (SEED, (0,)))
        self.assertGreater(stats["midpoints_tested"], 0)
        self.assertEqual(stats["witness_improvements"], 0)
        # The first of two separated optimal leaves wins; the second is
        # still selected and solved in both localized variants.
        points = ((0, 0, 0, 0), (1, 1, 0, 0), (2, 100, 0, 0), (3, 101, 0, 0))
        for variant in ("restart", "share"):
            result = threshold.measure(points, 8, (1000, 0, 0), variant, timed=False)
            self.assertEqual(result["solves"], 2)
            self.assertEqual(result["centre2"], (1, 0, 0))
            self.assertEqual(result["covered_ids"], (0, 1))

    def test_no_selected_leaf_retains_seed(self):
        for variant in ("restart", "share"):
            result = threshold.measure(((42, 0, 0, 0),), 0, SEED, variant, timed=False)
            self.assertEqual(result["jobs"], [])
            self.assertIsNone(result["best_local_witness_count"])
            self.assertEqual(result["covered_ids"], (42,))
            self.assertEqual(result["boxes_generated"], 0)

    def test_baselines_match_paired(self):
        for variant in ("whole", "restart"):
            with self.subTest(variant=variant):
                got = threshold.measure(OVERLAP, 100, (-5, 0, 0), variant, timed=False)
                old = paired.measure(OVERLAP, 100, (-5, 0, 0),
                                     threshold.PRODUCER_VARIANT[variant], timed=False)
                self.assertEqual(got["best_local_witness_count"], old["best_local_count"])
                for key in old.keys() - {"best_local_count", "retained_labels"}:
                    self.assertEqual(got[key], old[key], key)


class VerificationTests(unittest.TestCase):
    def test_trial_rejects_bad_witnesses_job_order_and_thresholds(self):
        supplied = (-5, 0, 0)
        independent = verify.Registration(tuple(r[1:] for r in OVERLAP), 1, 100,
                                          tuple(map(Fraction, supplied)), (0, 1), "pin")
        seed2 = (-10, 0, 0)
        bound = 1, OVERLAP, 100, seed2, (0, 1), 4
        jobs = tuple(paired.select_jobs(OVERLAP, 100, 2, "large"))
        payload = dict(n=len(OVERLAP), scale_denominator="1", data_sha256="pin",
                       **threshold.measure(OVERLAP, 100, supplied, "share", timed=False))
        raw = json.dumps(payload)

        def verify_trial(row):
            threshold.verify_trial(row, bound, independent, jobs, "share", timed=False, elapsed_ns=1)

        verify_trial(json.loads(raw))
        for field, value in (("incoming_threshold", 4), ("local_initial_score", 4),
                             ("local_witness_score", 2), ("terminal_upper_bound", 5),
                             ("boxes_generated", 2), ("ordered_labels_sha256", "bad")):
            bad = json.loads(raw)
            bad["jobs"][1][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_trial(bad)
        bad = json.loads(raw)
        bad["jobs"].reverse()
        with self.assertRaises(ValueError):
            verify_trial(bad)
        bad = json.loads(raw)
        bad["centre2"] = list(seed2)
        with self.assertRaises(ValueError):
            verify_trial(bad)

    def test_six_round_schedule_balances_positions(self):
        rows = list(threshold.schedule(("one", "two"), 6))
        self.assertEqual(len(rows), 36)
        for r in range(6):
            offset = r % 3
            expected = threshold.VARIANTS[offset:] + threshold.VARIANTS[:offset]
            self.assertEqual(rows[6*r:6*(r+1)], [(case, variant, r + 1)
                                                 for case in ("one", "two") for variant in expected])
        self.assertEqual(list(threshold.schedule(("one",), 0)),
                         [("one", variant, None) for variant in threshold.VARIANTS])

    def test_worker_rejects_wrong_source_pin_before_opening_input(self):
        command = [sys.executable, "-B", str(threshold.SCRIPT), str(threshold.HERE / "absent"),
                   "--worker", "hotel", "whole", "0" * 64]
        result = paired.run_worker(command, 10)
        self.assertEqual(result["status"], "error")
        self.assertIn("threshold.py: SHA256 mismatch", result["stderr"])
        self.assertNotIn("FileNotFoundError", result["stderr"])
        command[-1] = replay.digest(threshold.SCRIPT.read_bytes())
        result = paired.run_worker(command, 10)
        self.assertEqual(result["status"], "error")
        self.assertIn("FileNotFoundError", result["stderr"])


if __name__ == "__main__":
    unittest.main()
