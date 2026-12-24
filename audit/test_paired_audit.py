"""Adversarial checks for the paired audit without the benchmark files."""

from copy import deepcopy
from fractions import Fraction
import unittest

from audit import check_paired as paired


CASES = ("alpha", "beta")


def fixture_case(shift=0):
    labels = [7 + shift, -3 + shift, 20 + shift]
    points = tuple((x + shift, 0, 0) for x in (0, 2, 6))
    reference = labels[:1]
    jobs, _ = paired.enumerate_jobs(labels, points, 1, len(reference))
    stats = {key: paired.job_stats(rows, labels, points, 1, reference, 2)
             for key, rows in jobs.items()}
    return paired.Case(labels, points, 1, 1, (2*shift, 0, 0), reference, str(shift), 2,
                       (2*shift + 2, 0, 0), sorted(labels[:2]), 3, 2, stats, labels[:2], 1)


def fixture_trial(case_id, case, variant, round_number):
    counted = round_number is None
    small = variant not in ("all", "whole")
    # Known hand counts on the three-row tangent fixture: whole has two
    # midpoint tests and one split; each other job stops at its root.
    metrics = dict(box_candidate_calls=2 if variant == "whole" else 0,
                   box_distance_tests=6 if variant == "whole" else 0,
                   covered_calls={"whole": 6, "all": 8}.get(variant, 5),
                   point_distance_tests={"whole": 17, "all": 15}.get(variant, 12))
    if variant == "core":
        metrics["graph_distance_tests"] = 1
    result = dict(n=3, data_sha256=case.checksum, scale_denominator="1",
                  timing=None if counted else dict(wall_ns=10, process_ns=9),
                  distance_metrics=metrics if counted else None, solves=2 if variant == "all" else 1,
                  candidate_rows=2 if small else 3,
                  boxes_generated={"whole": 3, "all": 2}.get(variant, 1),
                  best_local_count=2, supplied_count=1, supplied_covered_ids=case.reference[:],
                  centre2=list(case.depth_centre2), covered_ids=case.depth_ids[:], count=2,
                  retained_labels=case.union[:] if variant == "union" else None)
    return dict(kind="trial", case=case_id, variant=variant, round=round_number,
                instrumented=counted, status="completed", returncode=0, stderr="",
                reproducible=None if round_number == 1 else True, result=result, subprocess_wall_ns=12)


class TrialTests(unittest.TestCase):
    def setUp(self):
        self.cases = dict(zip(CASES, (fixture_case(), fixture_case(100))))
        # No reliance on the checker's schedule to construct the expected log.
        rotations = ("whole all large union core", "all large union core whole",
                     "large union core whole all", "union core whole all large",
                     "core whole all large union", "whole all large union core")
        self.trials = [fixture_trial(case, self.cases[case], variant, r)
                       for r, variants in zip((1, 2, 3, 4, 5, None), rotations)
                       for case in CASES for variant in variants.split()]

    def check(self, trials=None, timeout_ns=13):
        return paired.check_trials(self.trials if trials is None else trials, self.cases, timeout_ns)

    def test_complete_ordered_run_accepts_different_timings(self):
        self.trials[10]["result"]["timing"]["wall_ns"] += 1
        self.assertEqual(len(self.check()), 10)

    def test_wrong_order_missing_or_duplicate_trial(self):
        with self.assertRaisesRegex(ValueError, "trial 1 .*identity.variant"):
            self.check(self.trials[1:2] + self.trials[:1] + self.trials[2:])
        with self.assertRaisesRegex(ValueError, "serial trial count"):
            self.check(self.trials[:-1])
        with self.assertRaisesRegex(ValueError, "trial 2 .*identity.variant"):
            self.check(self.trials[:1] + self.trials[:-1])

    def test_corrupted_identity_case_payload_and_witness_ids(self):
        mutations = (
            (lambda row: row.update(case="beta"), r"identity.case"),
            (lambda row: row.update(round=True), r"identity.round"),
            (lambda row: row["result"].update(data_sha256=self.cases["beta"].checksum), r"data_sha256"),
            (lambda row: row["result"].update(covered_ids=[-3, 20]), r"covered_ids"),
            (lambda row: row["result"].update(supplied_covered_ids=[True]), r"supplied_covered_ids"),
        )
        for mutate, error in mutations:
            with self.subTest(error=error):
                trials = deepcopy(self.trials)
                mutate(trials[0])
                with self.assertRaisesRegex(ValueError, error):
                    self.check(trials)

    def test_failure_status_success_flags_and_bad_timeout(self):
        for change, error in (
            ({"status": "timeout"}, r"worker status.*timeout"),
            ({"status": "error"}, r"worker status.*error"),
            ({"returncode": 1}, r"returncode"),
            ({"returncode": False}, r"returncode"),
            ({"reproducible": True}, r"first-repeat flag"),
        ):
            with self.subTest(change=change):
                trials = deepcopy(self.trials)
                trials[0].update(change)
                with self.assertRaisesRegex(ValueError, error):
                    self.check(trials)
        with self.assertRaisesRegex(ValueError, "timeout budget"):
            self.check(timeout_ns=Fraction(23, 2))
        with self.assertRaisesRegex(ValueError, "process_ns"):
            self.trials[0]["result"]["timing"]["process_ns"] = 11
            self.check()

    def test_repeat_result_and_repeat_flag_both_required(self):
        trials = deepcopy(self.trials)
        trials[10]["result"]["boxes_generated"] += 2
        with self.assertRaisesRegex(ValueError, "deterministic repeat"):
            self.check(trials)
        self.trials[10]["reproducible"] = False
        with self.assertRaisesRegex(ValueError, "repeat flag"):
            self.check()

    def test_exact_union_order_and_instrumentation_checks(self):
        trials = deepcopy(self.trials)
        trials[3]["result"]["retained_labels"].reverse()
        with self.assertRaisesRegex(ValueError, "retained_labels"):
            self.check(trials)
        for variant, column, value, error in (
            ("core", "graph_distance_tests", 2, "graph_distance_tests"),
            ("whole", "box_distance_tests", 7, "box distance tests"),
            ("all", "covered_calls", 7, "midpoint calls"),
            ("large", "point_distance_tests", 11, "point distance tests"),
        ):
            with self.subTest(column=column):
                trials = deepcopy(self.trials)
                row = next(t for t in trials if t["instrumented"] and t["variant"] == variant)
                row["result"]["distance_metrics"][column] = value
                with self.assertRaisesRegex(ValueError, error):
                    self.check(trials)


class GeometryAndParsingTests(unittest.TestCase):
    def test_core_peels_a_cascade_and_counts_graph_tests_separately(self):
        points = ((0, 0, 0), (2, 0, 0), (4, 0, 0), (6, 0, 0))
        self.assertEqual(paired.peel_core(points, 2, 2), ((), 3))
        self.assertEqual(paired.peel_core(points, 2, 1), ((0, 1, 2, 3), 3))
        coincident = ((-1, 0, 0), (0, 0, 0), (-1, 0, 0))
        self.assertEqual(paired.peel_core(coincident, 0, 1), ((0, 2), 1))
        self.assertEqual(paired.graph_test_count(coincident, 0), 3)

    def test_empty_jobs_only_have_global_point_scans(self):
        jobs = paired.job_stats((), [7, 9], ((0, 0, 0), (6, 0, 0)), 1, [7], 1)
        result = dict(solves=0, candidate_rows=0, boxes_generated=0,
                      distance_metrics=dict(box_candidate_calls=0, box_distance_tests=0,
                                            covered_calls=2, point_distance_tests=4))
        paired.check_counters(result, jobs, 2, 1, None)
        result["distance_metrics"]["box_candidate_calls"] = False
        with self.assertRaisesRegex(ValueError, "box_candidate_calls"):
            paired.check_counters(result, jobs, 2, 1, None)

    def test_strict_json_and_summary(self):
        with self.assertRaisesRegex(ValueError, "line 2: duplicate"):
            paired.jsonl(b'{"kind":"metadata"}\n{"result":{"n":3,"n":4}}\n')
        with self.assertRaisesRegex(ValueError, "nonfinite"):
            paired.jsonl(b'{"time":NaN}')
        summary = dict(kind="summary", status="verified", trials=30, validated_trials=30,
                       worker_failures=0, repeat_failures=0, validation_errors=[],
                       verified_optima={"alpha": 2}, depth_report_sha256="hash")
        paired.check_summary(summary, 30, {"alpha": 2}, "hash")
        for key, value in (("status", "failed"), ("worker_failures", False), ("validated_trials", 29)):
            with self.subTest(key=key):
                with self.assertRaisesRegex(ValueError, f"summary.{key}"):
                    paired.check_summary(summary | {key: value}, 30, {"alpha": 2}, "hash")


if __name__ == "__main__":
    unittest.main()
