"""Synthetic controls for the profile audit. No solver or public inputs."""

from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from check_nearest import COUNTERS, DEPTHS, Case
from check_profile import Distance2, PROFILE_LIMITS, main, read_profiles, verify_result


ZERO = (0, 0, 0)


def line(xs, optimum, radius=2, scale=1):
    return Case(tuple(range(1, len(xs)+1)), tuple((x, 0, 0) for x in xs),
                radius, ZERO, optimum, scale)


def mark(count, support, a, b=ZERO, q=0, d=1):
    if type(a) is int:
        a = (a, 0, 0)
    return dict(count=count, support=support,
                centre=dict(a=list(map(str, a)), b=list(map(str, b)), q=str(q), d=str(d)))


def profile(case, seed_count, *marks):
    return dict(seed_count=seed_count, rows=len(case.labels),
                frontier=[mark(seed_count, [], case.seed), *marks],
                stats=dict.fromkeys(COUNTERS, 0), wall_ns=0, cpu_ns=0)


class ProfileTests(unittest.TestCase):
    cluster = line((3, 4, 5), 3)
    pair = Case((30, -1), ((-2, 0, 0), (2, 0, 0)), 3, (1, 5, 0), 2)

    def cluster_profile(self):
        return profile(self.cluster, 0, mark(1, [1], 1), mark(2, [2], 2), mark(3, [3], 3))

    def pair_profile(self):
        return profile(self.pair, 0, mark(1, [-1], (52, 0, 0), (-3, 15, 0), 26, 26),
                       mark(2, [30, -1], ZERO, (0, 1, 0), 5))

    def test_empty_and_seed_only(self):
        cases = (Case((), (), 1, (4, -2, 0), 0), line((0, 1, 2), 3), line((0, 10), 1))
        for case in cases:
            row = profile(case, case.optimum)
            row["rows"] = 0
            got = verify_result(case, row)
            self.assertEqual(got["within_1r"], case.optimum)
            self.assertEqual(got["within_2r"], case.optimum)
            self.assertEqual(got["frontier"][0]["distance_m"], "0.000000")
            self.assertEqual(got["frontier"][0]["seed_intersection"], case.optimum)
            self.assertEqual(got["certificate"]["by_projection"], 0)

    def test_seed_only_still_needs_primary_bound(self):
        case = line((0, 10, 11), 1)
        with self.assertRaisesRegex(ValueError, "beats primary count"):
            verify_result(case, profile(case, 1))

    def test_full_reference_intersection_and_label_multiplicity(self):
        case = line((0, 3, 6, 6), 3, scale=10)
        result = profile(case, 1, mark(2, [2], 1), mark(3, [4], 4))
        got = verify_result(case, result)
        self.assertEqual(got["r"], "1/5")
        self.assertEqual((got["within_1r"], got["within_2r"]), (2, 3))
        self.assertEqual([(x["count"], x["seed_intersection"], x["distance_m"])
                          for x in got["frontier"]],
                         [(1, 1, "0.000000"), (2, 1, "0.100000"), (3, 0, "0.400000")])
        self.assertEqual(got["frontier"][-1]["support"], [4])

    def test_irrational_witnesses_and_closed_box_cover(self):
        got = verify_result(self.pair, self.pair_profile())
        last = got["frontier"][-1]
        self.assertEqual(last["scaled_distance2"], dict(a="31", b="-10", q="5", d="1"))
        self.assertEqual((got["within_1r"], got["within_2r"]), (2, 2))
        proof = got["certificate"]
        self.assertGreater(proof["by_projection"], 0)
        self.assertGreater(proof["by_distance"], 0)
        self.assertEqual(proof["boxes"], 2*(proof["by_projection"] + proof["by_distance"])-1)

    def test_triple_support_misses_first_then_original_order(self):
        case = Case((30, -1, 50), ((3, 0, 4), (0, 3, 4), (0, 0, -5)), 5, (-1, -1, 2), 3)
        result = profile(case, 2, mark(3, [50, 30, -1], ZERO))
        got = verify_result(case, result)
        self.assertEqual(got["certificate"]["by_projection"], 1)
        self.assertEqual(got["frontier"][-1]["seed_intersection"], 2)
        for bad in ([30, -1, 50], [50, -1, 30], [50, 50], [50, True], []):
            result["frontier"][-1]["support"] = bad
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "support"):
                verify_result(case, result)

    def test_thresholds_use_exact_closed_signs_not_rounded_display(self):
        r = 10**9
        xs = (2*r, 2*r+1, 3*r, 3*r+1)
        case = line(xs, 4, radius=r, scale=r)
        got = verify_result(case, profile(case, 0, *(mark(i, [i], x-r)
                                                    for i, x in enumerate(xs, 1))))
        self.assertEqual((got["within_1r"], got["within_2r"]), (1, 3))
        self.assertEqual([x["distance_m"] for x in got["frontier"]],
                         ["0.000000", "1.000000", "1.000000", "2.000000", "2.000000"])

    def test_guarded_radical_comparisons_and_rounding(self):
        n = 10**100
        equal = Distance2(1, -2, 2, 3)
        alt = Distance2(2, -2, 8, 6)
        self.assertEqual(equal.compare(alt), 0)
        for delta in (-1, 0, 1):
            left = Distance2(n+delta, -2*n, 2, 3*n)
            self.assertEqual(left.compare(alt), delta)
            self.assertEqual(alt.compare(left), -delta)
        self.assertEqual(Distance2(2, 1, 2, 1).compare(Distance2(2, -1, 2, 1)), 1)
        self.assertEqual(Distance2(2, 1, 2, 1).compare(Distance2(2, 1, 3, 1)), -1)
        self.assertEqual(Distance2(1, 1, 4, 1).compare(Distance2(3, 42, 0, 1)), 0)
        self.assertEqual(Distance2(2, 0, 0, 1).metres6(1), "1.414214")
        for b, expected in ((-1, "0.000002"), (0, "0.000002"), (1, "0.000003")):
            self.assertEqual(Distance2(25*n, b, 2, 4*n).metres6(10**6), expected)
        self.assertEqual(Distance2(49, 0, 0, 4).metres6(10**6), "0.000004")

    def test_missing_intermediate_despite_valid_final_and_its_support(self):
        # All three balls meet the root, including the final support. Its
        # projection must not close the root before lower quotas are proved.
        for missing in (1, 2):
            result = self.cluster_profile()
            del result["frontier"][missing]
            with self.subTest(missing=missing), self.assertRaisesRegex(
                    ValueError, f"witness improves quota {missing}"):
                verify_result(self.cluster, result)

    def test_suboptimal_intermediate_is_a_genuine_projection(self):
        case = line((3, -4, 6, 7), 3)
        result = profile(case, 0, mark(1, [1], 1), mark(2, [3], 4), mark(3, [4], 5))
        verify_result(case, result)
        result["frontier"][1] = mark(1, [2], -2)
        with self.assertRaisesRegex(ValueError, "witness improves quota 1"):
            verify_result(case, result)

    def test_projection_cannot_close_a_box_missing_the_support(self):
        # On [-1, 3] only label 2 is possible. Its projection at 2 beats
        # the claimed quota-one projection at -3 onto label 1.
        case = line((-5, 4, 10, 11), 2)
        result = profile(case, 0, mark(1, [1], -3), mark(2, [4], 9))
        with self.assertRaisesRegex(ValueError, "witness improves quota 1"):
            verify_result(case, result)

    def test_shifted_intermediate_still_hits_same_labels(self):
        result = self.cluster_profile()
        result["frontier"][1] = mark(1, [1], 3, d=2)
        with self.assertRaisesRegex(ValueError, "non-tight"):
            verify_result(self.cluster, result)

    def test_wrong_seed_counts_and_endpoint(self):
        for key, value, error in (
                ("seed_count", 1, "seed_count"), ("seed_count", False, "seed_count"),
                ("rows", 4, "rows"), ("cpu_ns", True, "time"), ("wall_ns", -1, "time"),
                ("stats", dict.fromkeys(COUNTERS, False), "counters"),
                ("stats", dict.fromkeys(COUNTERS | {"extra"}, 0), "counters"),
                ("frontier", [], "length")):
            result = self.cluster_profile()
            result[key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, error):
                verify_result(self.cluster, result)
        result = self.cluster_profile()
        result["frontier"].pop()
        with self.assertRaisesRegex(ValueError, "not known optimum"):
            verify_result(self.cluster, result)
        for bad, error in ((mark(0, [], -1), "must be the seed"),
                           (mark(1, [1], 1), "must be the seed"),
                           (mark(1, [], 0), "count disagrees")):
            result = self.cluster_profile()
            result["frontier"][0] = bad
            with self.assertRaisesRegex(ValueError, error):
                verify_result(self.cluster, result)
        for count in (2, True, 0):
            result = self.cluster_profile()
            result["frontier"][1]["count"] = count
            with self.assertRaisesRegex(ValueError, "count"):
                verify_result(self.cluster, result)

    def test_no_repeated_counts_or_tied_or_decreasing_distances(self):
        result = self.cluster_profile()
        result["frontier"][2] = mark(1, [1], 1)
        with self.assertRaisesRegex(ValueError, "counts must strictly increase"):
            verify_result(self.cluster, result)
        for x in (3, 4):
            case = line((x, -3, -3), 2)
            result = profile(case, 0, mark(1, [1], x-2), mark(2, [2], -1))
            with self.assertRaisesRegex(ValueError, "distances must strictly increase"):
                verify_result(case, result)

    def test_cramer_residual_sign_and_singular_failure(self):
        result = self.pair_profile()
        result["frontier"][-1]["support"] = [30]
        with self.assertRaisesRegex(ValueError, "nonzero normal residual"):
            verify_result(self.pair, result)
        result = self.pair_profile()
        result["frontier"][-1]["centre"]["b"][1] = "-1"
        with self.assertRaisesRegex(ValueError, "negative multiplier"):
            verify_result(self.pair, result)
        case = replace(self.pair, radius=2, seed=(0, 3, 0))
        with self.assertRaisesRegex(ValueError, "dependent normals"):
            verify_result(case, profile(case, 0, mark(2, [30, -1], ZERO)))

    def test_budget_exhaustion_never_certifies(self):
        result = self.cluster_profile()
        proof = verify_result(self.cluster, result)["certificate"]
        for field, measured in (("max_boxes", "boxes"), ("max_depth", "max_depth"),
                                ("max_ball_tests", "ball_tests")):
            limits = replace(PROFILE_LIMITS, **{field: proof[measured]-1})
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "exhausted budget"):
                verify_result(self.cluster, result, limits=limits)
        # The true 0 -> 2 jump can leave closed boxes unresolved indefinitely.
        case = line((4, 4), 2)
        with self.assertRaisesRegex(ValueError, "exhausted budget"):
            verify_result(case, profile(case, 0, mark(2, [1], 2)),
                          limits=replace(PROFILE_LIMITS, max_depth=12))

    def test_exact_jsonl_schema_and_id_set(self):
        rows = [json.dumps(dict(id=name, result=self.cluster_profile())) for name in DEPTHS]
        self.assertEqual(set(read_profiles(rows, DEPTHS)), set(DEPTHS))
        for bad, error in ((rows[:-1], "missing"), (rows+[rows[0]], "duplicate"),
                           (rows+[""], "line 8"), (['{"id":"other","result":{}}'], "unexpected"),
                           (['{"id":"hotel","result":{},"extra":1}'], "wrong row fields"),
                           (['{"id":"hotel","result":{"a":1,"a":2}}'], "duplicate JSON"),
                           (['{"id":"hotel","result":NaN}'], "nonfinite"),
                           (['{"id":"hotel","result":1.0}'], "expected integer")):
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                read_profiles(bad, DEPTHS)
        result = self.cluster_profile()
        result["frontier"][1]["ids"] = [1]
        with self.assertRaisesRegex(ValueError, "wrong breakpoint fields"):
            verify_result(self.cluster, result)

    def test_cli_synthetic_seven_reproducible_in_pinned_order(self):
        cases = dict.fromkeys(DEPTHS, self.cluster)
        reports = []
        for order in (list(cases), list(reversed(cases))):
            rows = "".join(json.dumps(dict(id=name, result=self.cluster_profile())) + "\n"
                           for name in order)
            out = StringIO()
            with patch("check_profile.load_cases", return_value=cases) as load, \
                    patch.object(Path, "open", return_value=StringIO(rows)), redirect_stdout(out):
                main(["inputs", "profiles.jsonl", "--root", "project"])
            load.assert_called_once_with(Path("inputs"), Path("project"))
            reports.append(out.getvalue())
        self.assertEqual(reports[0], reports[1])
        got = json.loads(reports[0])
        self.assertEqual(got["status"], "verified")
        self.assertEqual(list(got["cases"]), list(DEPTHS))


if __name__ == "__main__":
    unittest.main()
