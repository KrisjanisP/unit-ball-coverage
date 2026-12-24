"""Independent fixtures and negative controls for the offline threshold audit."""

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import unittest

if __package__:
    from . import check_threshold as checker
else:
    import check_threshold as checker


ORIGIN = (0, 0, 0)
TANGENT = ((7, 0, 0, 0), (-3, 2, 0, 0), (20, 6, 0, 0))
SMALL = (TANGENT[1], TANGENT[0])


def hash_trace(text):
    return sha256(text.encode("ascii")).hexdigest()


def fixture_result(variant):
    whole = variant == "whole"
    boxes = 3 if whole else 1
    order = b"[7,-3,20]" if whole else b"[-3,7]"
    trace = "split 1 3 1\nafter_midpoint 2 2 2\non_pop 3 2 2\n" if whole else "after_midpoint 1 2 2\n"
    return dict(n=3, data_sha256="pin", scale_denominator="1", supplied_count=1,
                supplied_covered_ids=[7], count=2, centre2=[2, 0, 0], covered_ids=[-3, 7],
                solves=1, candidate_rows=3 if whole else 2, boxes_generated=boxes,
                best_local_witness_count=2, jobs=[
                    dict(rows=3 if whole else 2, ordered_labels_sha256=sha256(order).hexdigest(),
                         incoming_threshold=1 if variant == "share" else 0, local_initial_score=1,
                         local_witness_score=2, local_witness_centre2=[2, 0, 0],
                         terminal_upper_bound=2, boxes_generated=boxes, trace_sha256=hash_trace(trace)),
                ])


class ReplayTests(unittest.TestCase):
    def test_tangency_fifo_and_all_three_variant_projection(self):
        for variant in ("whole", "restart", "share"):
            with self.subTest(variant=variant):
                jobs = (TANGENT,) if variant == "whole" else (SMALL,)
                got = checker.replay_variant(TANGENT, 1, ORIGIN, jobs, variant == "share", 1, "pin", 2)
                self.assertEqual(got, fixture_result(variant))

    def test_generation_is_closed_and_floor_never_supplies_a_witness(self):
        rows = ((0, -8, 0, 0), (1, -8, 0, 0), (2, 0, 0, 0), (3, 8, 0, 0), (4, 8, 0, 0))
        shared = checker.replay_search(rows, 1, (198, 0, 0), 3)
        self.assertEqual(shared.centre2, ORIGIN)
        self.assertEqual(shared.labels, [2])
        self.assertEqual((shared.initial, shared.terminal_upper, shared.boxes), (0, 3, 3))
        self.assertEqual(shared.trace,
                         hash_trace("split 1 5 1\non_generation 2 3 1\non_generation 3 3 1\n"))
        skip = checker.replay_search(rows, 1, (198, 0, 0), 7, max_boxes=1, max_level=0)
        self.assertEqual((skip.centre2, skip.labels, skip.terminal_upper), ((198, 0, 0), [], 5))
        self.assertEqual(skip.trace, hash_trace("on_pop 1 5 0\n"))

    def test_do_not_silently_return_an_unsettled_search(self):
        for limits in (dict(max_boxes=1), dict(max_level=0)):
            with self.subTest(limits=limits), self.assertRaisesRegex(ArithmeticError, "search limit"):
                checker.replay_search(TANGENT, 1, ORIGIN, 0, **limits)
        coincident = ((7, 0, 0, 0), (-3, 0, 0, 0), (20, 6, 0, 0))
        with self.assertRaisesRegex(ArithmeticError, "integer grid exhausted"):
            checker.replay_search(coincident, 0, (12, 0, 0), 1)
        for threshold in (True, -1):
            with self.subTest(threshold=threshold), self.assertRaises(ValueError):
                checker.replay_search(TANGENT, 1, ORIGIN, threshold)

    def test_large_filter_order_local_seed_and_share_skip(self):
        rows = tuple((i, x, 0, 0) for i, x in enumerate((0, 80, 330, 350, 360, 410, 800, 860, 900)))
        # Two x windows, three retained leaves, unsorted indices within leaves.
        # A two-row leaf is excluded at the strict seed-score boundary.
        tree = [[[[4, 1, 0, 2, 3], [2, 4, 5, 3]]], [[[0, 1]], [[8, 6, 7]]]]
        jobs = checker.large_jobs(tree, rows, 2)
        self.assertEqual([[r[0] for r in j] for j in jobs], [[0, 1, 2, 3, 4], [2, 3, 4, 5], [6, 7, 8]])
        common = rows, 100, (-10, 0, 0), jobs
        share = checker.replay_variant(*common, True, 1, "pin", 4)
        restart = checker.replay_variant(*common, False, 1, "pin", 4)
        self.assertEqual([j["incoming_threshold"] for j in share["jobs"]], [2, 3, 4])
        self.assertEqual([j["local_initial_score"] for j in share["jobs"]], [2, 0, 0])
        self.assertEqual([j["local_witness_score"] for j in share["jobs"]], [3, 4, 0])
        self.assertEqual(share["covered_ids"], [2, 3, 4, 5])
        self.assertEqual(checker.share_counts(share, restart), (1, 1, 1, 1))

    def test_no_jobs_retain_seed(self):
        rows = ((8, 0, 0, 0),)
        self.assertEqual(checker.large_jobs([[[[0]]]], rows, 1), ())
        result = checker.replay_variant(rows, 0, ORIGIN, (), True, 1, "pin", 1)
        self.assertEqual(result["jobs"], [])
        self.assertIsNone(result["best_local_witness_count"])
        self.assertEqual(result["covered_ids"], [8])
        self.assertEqual(result["boxes_generated"], 0)

    def test_share_can_match_a_local_optimum_without_certifying_it(self):
        rows = ((0, 0, 0, 0), (1, 1, 0, 0), (2, 20, 0, 0), (3, 26, 0, 0))
        common = rows, 1, (40, 0, 0), (rows[:2], rows[2:])
        share = checker.replay_variant(*common, True, 1, "pin", 2)
        restart = checker.replay_variant(*common, False, 1, "pin", 2)
        self.assertEqual(checker.share_counts(share, restart), (1, 1, 1, 0))


class LogTests(unittest.TestCase):
    def setUp(self):
        self.expected = {(case, variant): fixture_result(variant)
                         for case in ("first", "second") for variant in ("whole", "restart", "share")}
        order = ["whole restart share", "restart share whole", "share whole restart"] * 2
        self.timed = [self.row(case, variant, r) for r, variants in enumerate(order, 1)
                      for case in ("first", "second") for variant in variants.split()]
        self.smoke = [self.row(case, variant, None) for case, variant in self.expected]

    def row(self, case, variant, number):
        timing = None if number is None else dict(wall_ns=number+10, process_ns=number+8)
        return dict(kind="trial", case=case, variant=variant, round=number, status="completed",
                    returncode=0, stderr="", subprocess_wall_ns=20,
                    reproducible=None if number in (None, 1) else True,
                    result=deepcopy(self.expected[case, variant]) | {"timing": timing})

    def test_only_exact_six_round_or_explicit_smoke_schedule(self):
        got = checker.check_trials(self.timed, self.expected, 20, smoke=False)
        self.assertEqual([t["wall_ns"] for t in got["second", "share"]], list(range(11, 17)))
        self.assertEqual(checker.check_trials(self.smoke, self.expected, 20, smoke=True)["first", "whole"], [None])
        for rows, smoke in ((self.smoke, False), (self.timed, True), (self.timed[:-1], False)):
            with self.subTest(n=len(rows), smoke=smoke), self.assertRaisesRegex(ValueError, "serial trial count"):
                checker.check_trials(rows, self.expected, 20, smoke=smoke)
        for bad in (self.timed[:6] + self.timed[7:8] + self.timed[6:7] + self.timed[8:],
                    self.timed[:1] + self.timed[:-1]):
            with self.assertRaisesRegex(ValueError, r"trial \d+ .*\.variant"):
                checker.check_trials(bad, self.expected, 20, smoke=False)

    def test_worker_boundary_and_repetition_tampering(self):
        for key, value in (("subprocess_wall_ns", 21), ("status", "timeout"),
                           ("returncode", False), ("stderr", "noise"), ("reproducible", False),
                           ("round", True), ("case", "unknown")):
            with self.subTest(key=key):
                bad = deepcopy(self.timed)
                bad[0][key] = value
                with self.assertRaisesRegex(ValueError, key):
                    checker.check_trials(bad, self.expected, 20, smoke=False)
        for field, invalid in (("wall_ns", 21), ("process_ns", 12), ("wall_ns", 0), ("process_ns", True)):
            with self.subTest(field=field, invalid=invalid):
                bad = deepcopy(self.timed)
                bad[0]["result"]["timing"][field] = invalid
                with self.assertRaisesRegex(ValueError, field):
                    checker.check_trials(bad, self.expected, 20, smoke=False)
        bad = deepcopy(self.timed)
        bad[-1]["reproducible"] = None
        with self.assertRaisesRegex(ValueError, "reproducible"):
            checker.check_trials(bad, self.expected, 20, smoke=False)
        bad = deepcopy(self.smoke)
        bad[0]["result"]["timing"] = dict(wall_ns=1, process_ns=1)
        with self.assertRaisesRegex(ValueError, "timing"):
            checker.check_trials(bad, self.expected, 20, smoke=True)

    def test_forged_hash_count_witness_and_threshold_rejected_even_on_repeat(self):
        changes = (
            ("trace_sha256", "0"*64), ("ordered_labels_sha256", "1"*64),
            ("boxes_generated", 3), ("incoming_threshold", 0),
            ("local_initial_score", True), ("local_witness_score", 1),
            ("terminal_upper_bound", 3), ("local_witness_centre2", [1, 0, 0]),
        )
        j = next(i for i, t in enumerate(self.timed) if t["round"] == 6 and t["variant"] == "share")
        for field, value in changes:
            with self.subTest(field=field):
                bad = deepcopy(self.timed)
                bad[j]["result"]["jobs"][0][field] = value
                with self.assertRaisesRegex(ValueError, rf"round 6.*jobs\[0\].{field}"):
                    checker.check_trials(bad, self.expected, 20, smoke=False)
        for field, value in (("centre2", [1, 0, 0]), ("covered_ids", [7, -3]),
                             ("supplied_covered_ids", [True]), ("data_sha256", "changed")):
            with self.subTest(field=field):
                bad = deepcopy(self.timed)
                bad[0]["result"][field] = value
                with self.assertRaisesRegex(ValueError, field):
                    checker.check_trials(bad, self.expected, 20, smoke=False)

    def test_old_controls_matched_for_all_records_not_their_timing(self):
        controls = {}
        for (case, variant), row in self.expected.items():
            if variant not in ("whole", "restart"):
                continue
            projected = {k: v for k, v in row.items() if k not in ("jobs", "best_local_witness_count")}
            projected["best_local_count"] = row["best_local_witness_count"]
            controls[case, "whole" if variant == "whole" else "large"] = [
                deepcopy(projected) | dict(timing={"wall_ns": t}, distance_metrics=None, retained_labels=None)
                for t in range(100, 105)
            ]
        checker.check_paired_controls(self.expected, controls)
        controls["second", "large"][-1]["candidate_rows"] += 1
        with self.assertRaisesRegex(ValueError, "second/restart vs archived paired large record 5.*candidate_rows"):
            checker.check_paired_controls(self.expected, controls)

    def test_summary_is_not_a_source_of_optima(self):
        correct = dict(kind="summary", status="verified", trials=36, worker_failures=0,
                       repeat_failures=0, validated_trials=36, validation_errors=[], verified_optima={"first": 2})
        checker.check_summary(correct, 36, {"first": 2})
        for change in (dict(verified_optima={"first": 1}), dict(validated_trials=35),
                       dict(repeat_failures=False), dict(validation_errors=["failure"]), dict(status="failed")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "summary"):
                checker.check_summary(correct | change, 36, {"first": 2})


class HeaderAndStatisticsTests(unittest.TestCase):
    def test_metadata_anchors_and_environment(self):
        pins, source = {"first.json": "pin"}, {"threshold.py": "source"}
        header = dict(kind="metadata", schema=1, started_utc="2026-12-22T12:00:00+00:00",
                      algorithm="exact rational Python box search with controlled Large thresholds",
                      case_order=["first"], variant_order=["whole", "restart", "share"], rounds=6,
                      worker_timeout_s=Fraction(5, 2), python_hash_seed="0",
                      source_hashes=source, pins=pins, frozen_report_hashes=checker.REPORT_PINS.copy(),
                      python_optimize=1, seed_policy="supplied translation on own rows",
                      thresholds=dict(whole="zero", restart="zero", share="running global lower bound"),
                      environment=dict(python="3.14.10", implementation="CPython", system="Linux",
                                       release="Linux", machine="x86_64", cpu_model="CPU",
                                       logical_cpus=8, affinity=[6]))

        def verify(row):
            return checker.check_header(row, ("first",), pins, source, smoke=False)

        self.assertEqual(verify(header), 2_500_000_000)
        for field, value in (("schema", True), ("rounds", 0), ("case_order", ["second"]),
                             ("variant_order", ["share", "whole", "restart"]), ("python_hash_seed", 0),
                             ("pins", {"first.json": "edited"}), ("source_hashes", {"threshold.py": "edited"}),
                             ("frozen_report_hashes", {}), ("python_optimize", -1),
                             ("started_utc", "2026-12-22T12:00:00+01:00"), ("worker_timeout_s", False)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                verify(header | {field: value})
        for affinity in ([], [6, 6], [6, 4], [True], [-1]):
            with self.subTest(affinity=affinity), self.assertRaisesRegex(ValueError, "affinity"):
                verify(header | {"environment": header["environment"] | {"affinity": affinity}})

    def test_exact_middle_mean_large_integers_and_overlap(self):
        offset = 2**53
        got = checker.Timing.from_samples(offset+t for t in (6, 2, 1, 4, 3, 5))
        self.assertEqual(got.median, Fraction(2*offset + 7, 2))
        self.assertEqual((got.lo, got.hi), (offset+1, offset+6))
        self.assertEqual(got.show(), f"{offset+3}.5 [{offset+1}..{offset+6}]")
        a = checker.Timing.from_samples([2, 3, 4, 5, 6, 7])
        b = checker.Timing.from_samples([7, 8, 9, 10, 11, 12])
        c = checker.Timing.from_samples([8]*6)
        self.assertEqual(a.ratio(b), "0.474")
        self.assertTrue(a.overlaps(b))
        self.assertFalse(a.overlaps(c))
        with self.assertRaisesRegex(ValueError, "sample count"):
            checker.Timing.from_samples([1]*5)


if __name__ == "__main__":
    unittest.main()
