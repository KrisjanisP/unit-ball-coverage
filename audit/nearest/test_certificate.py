"""Synthetic controls only; no pinned exports or nearest producer required."""

import unittest

from check_nearest import COUNTERS, Case, Limits, sign, verify_result


def result(ids, support, a, b=(0, 0, 0), q=0, d=1, seed_count=0, rows=0):
    return dict(count=len(ids), ids=ids, seed_count=seed_count, rows=rows, support=support,
                centre=dict(a=list(map(str, a)), b=list(map(str, b)), q=str(q), d=str(d)),
                stats=dict.fromkeys(COUNTERS, 0), wall_ns=0, cpu_ns=0)


class NearestTests(unittest.TestCase):
    pair = Case((30, -1, 50, 2), ((-1, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 10, 0)),
                2, (0, 3, 0), 3)
    clusters = Case((7, 9, 6, 8), ((-9, 0, 0), (-8, 0, 0), (4, 0, 0), (5, 0, 0)),
                    2, (0, 0, 0), 2)

    def pair_result(self, support=None):
        return result([30, -1, 50], [30, -1] if support is None else support,
                      (0, 0, 0), (0, 12, 0), 1728, 288, rows=4)

    def test_exact_signs(self):
        k = 10**500
        self.assertEqual(sign(-k, 1, k*k+1), 1)
        self.assertEqual(sign(k, -1, k*k+1), -1)
        self.assertEqual(sign(-k, 1, k*k), 0)
        self.assertEqual(sign(0, -1, 2), -1)
        self.assertEqual(sign(7, -99, 0), 1)

    def test_irrational_pair_closed_hits_and_duplicate_site(self):
        report = verify_result(self.pair, self.pair_result())
        proof = report["certificate"]
        self.assertEqual(report["count"], 3)
        self.assertGreater(proof["by_projection"], 0)
        self.assertEqual(proof["boxes"],
                         2*(proof["below_optimum"]+proof["by_distance"]+proof["by_projection"])-1)

    def test_irrational_triple(self):
        case = Case((3, 2, 1), ((2, 0, 0), (-1, 2, 0), (-1, -2, 0)), 3, (0, 0, 5), 3)
        got = verify_result(case, result([3, 2, 1], [3, 2, 1], (-1, 0, 0),
                                         (0, 0, 1), 155, 6, rows=3))
        self.assertEqual(got["certificate"]["by_projection"], 1)

    def test_perfect_square_radicand(self):
        # A true singleton (5 - 5*sqrt(400)/50 = 3).
        case = Case((6, 8), ((4, 0, 0), (5, 0, 0)), 2, (0, 0, 0), 2)
        self.assertEqual(verify_result(case, result([6, 8], [8], (250, 0, 0),
                                                    (-5, 0, 0), 400, 50, rows=2))
                         ["scaled_distance2"]["q"], "0")

    def test_wrong_centre_preserving_hits(self):
        row = result([6, 8], [8], (4, 0, 0), rows=4)
        with self.assertRaisesRegex(ValueError, "non-tight"):
            verify_result(self.clusters, row)

    def test_wrong_count(self):
        row = self.pair_result()
        row["count"] -= 1
        with self.assertRaisesRegex(ValueError, "count disagrees"):
            verify_result(self.pair, row)

    def test_wrong_hit_order(self):
        row = self.pair_result()
        row["ids"].sort()
        with self.assertRaisesRegex(ValueError, "original-order"):
            verify_result(self.pair, row)

    def test_wrong_seed_count(self):
        row = self.pair_result()
        row["seed_count"] = 1
        with self.assertRaisesRegex(ValueError, "seed_count disagrees"):
            verify_result(self.pair, row)

    def test_missing_support(self):
        with self.assertRaisesRegex(ValueError, "requires nonempty support"):
            verify_result(self.pair, self.pair_result([]))
        with self.assertRaisesRegex(ValueError, "nonzero normal residual"):
            verify_result(self.pair, self.pair_result([30]))

    def test_tight_support_at_farther_root_is_not_a_projection(self):
        row = self.pair_result()
        row["centre"]["b"][1] = "-12"
        with self.assertRaisesRegex(ValueError, "negative multiplier"):
            verify_result(self.pair, row)

    def test_equal_count_can_improve_and_earlier_winner_is_not_closest(self):
        earlier = result([7, 9], [7], (-7, 0, 0), rows=4)
        with self.assertRaisesRegex(ValueError, "attains OPT closer"):
            verify_result(self.clusters, earlier)
        nearest = result([6, 8], [8], (3, 0, 0), rows=4)
        self.assertEqual(verify_result(self.clusters, nearest)["count"], 2)

    def test_optimal_seed_wins_count_tie(self):
        case = Case((1, 2), ((0, 0, 0), (5, 0, 0)), 1, (0, 0, 0), 1)
        with self.assertRaisesRegex(ValueError, "optimal seed must win"):
            verify_result(case, result([2], [2], (4, 0, 0), seed_count=1, rows=2))
        verify_result(case, result([1], [], (0, 0, 0), seed_count=1, rows=2))

    def test_primary_upper_is_independent_of_zero_seed_distance(self):
        case = Case((1, 2, 3), ((0, 0, 0), (10, 0, 0), (11, 0, 0)), 2, (0, 0, 0), 1)
        with self.assertRaisesRegex(ValueError, "beats primary count"):
            verify_result(case, result([1], [], (0, 0, 0), seed_count=1, rows=3))

    def test_degenerate_singular_fails_closed(self):
        case = Case((2, 3), ((-2, 0, 0), (2, 0, 0)), 2, (0, 3, 0), 2)
        with self.assertRaisesRegex(ValueError, "dependent normals"):
            verify_result(case, result([2, 3], [2, 3], (0, 0, 0), rows=2))

    def test_exhausted_budget_fails_closed(self):
        nearest = result([6, 8], [8], (3, 0, 0), rows=4)
        with self.assertRaisesRegex(ValueError, "exhausted budget"):
            verify_result(self.clusters, nearest, limits=Limits(max_boxes=1))

    def test_empty_seed(self):
        case = Case((), (), 1, (3, -7, 0), 0)
        verify_result(case, result([], [], case.seed))


if __name__ == "__main__":
    unittest.main()
