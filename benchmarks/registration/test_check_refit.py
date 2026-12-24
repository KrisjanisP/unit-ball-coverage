import copy
import json
import subprocess
import sys
import tempfile
import unittest
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import check_refit
import verify


def line(xs, radius, scale=1):
    return verify.Registration(tuple((x, 0, 0) for x in xs), scale, radius,
                               (0, 0, 0), (), "")


class ArithmeticTests(unittest.TestCase):
    def test_closed_split_faces_keep_tangent_ball_in_both_children(self):
        balls = [(-1, 0, 0, 4), (1, 0, 0, 1)]
        for a, b in ((-1, 0), (0, 1), (0, 0)):
            self.assertEqual(check_refit.box_upper(balls, (a, 0, 0), (b, 0, 0), 1),
                             (balls, 5))

    def test_valid_expanded_upper_and_false_upper_at_exact_tangency(self):
        scale = 100_000_000
        nominal = line([0, 2 * (scale + 1)], scale, scale)
        row = {"witness": ["0", "0", "0"], "covered_ids": [0],
               "clique_count": 1, "total_count": 1}
        self.assertEqual(check_refit.check_witness(nominal, 1, {0}, row), (1, 1))
        upper = replace(nominal, radius=scale + 1)
        self.assertEqual(check_refit.certify_weighted_bound(upper, {0}, 5)["boxes"], 1)
        # 0 is optimal at the nominal radius, but not at the expanded radius.
        with self.assertRaisesRegex(ValueError, "unproved bound"):
            check_refit.certify_weighted_bound(upper, {0}, 4)

    def test_closed_contracted_witness_and_nominal_only_witness(self):
        row = {"witness": ["0", "0", "0"], "covered_ids": [0, 1],
               "clique_count": 1, "total_count": 2}
        self.assertEqual(check_refit.check_witness(line([-1, 1], 2), 1, {1}, row), (1, 2))
        with self.assertRaisesRegex(ValueError, "differs at nominal and contracted"):
            check_refit.check_witness(line([-2, 1], 2), 1, {1}, row)

    def test_primary_count_beats_even_a_larger_total_elsewhere(self):
        instance = line([0, 0, 10, 10, 10], 2)
        row = {"witness": ["0", "0", "0"], "covered_ids": [0, 1],
               "clique_count": 1, "total_count": 2}
        self.assertEqual(check_refit.check_witness(instance, 1, {0}, row), (1, 2))
        stats = check_refit.certify_weighted_bound(replace(instance, radius=3), {0}, 8)
        self.assertGreater(stats["boxes"], 1)
        self.assertEqual(stats["max_terminal_upper_bound"], 8)
        self.assertEqual(stats["boxes"], 2 * stats["leaves"] - 1)

    def test_depth_and_box_limits_fail_closed(self):
        instance = line([0, 10, 20], 2)
        self.assertGreater(check_refit.certify_weighted_bound(instance, {0}, 5)["boxes"], 1)
        for key, value in (("BOX_LIMIT", 1), ("LEVEL_LIMIT", 0)):
            with self.subTest(key=key), patch.object(check_refit, key, value):
                with self.assertRaisesRegex(ValueError, "limit reached with an unproved bound"):
                    check_refit.certify_weighted_bound(instance, {0}, 5)

    def test_degenerate_span_with_duplicate_votes(self):
        instance = line([3, 3, 3], 2)
        self.assertEqual(check_refit.certify_weighted_bound(instance, {0, 1}, 11),
                         {"boxes": 1, "leaves": 1, "max_level": 0, "max_terminal_upper_bound": 11})
        with self.assertRaisesRegex(ValueError, "exhausted exact subdivision"):
            check_refit.certify_weighted_bound(instance, {0, 1}, 10)

    def test_rescale_clears_delta_and_coordinate_denominators(self):
        scaled, step = check_refit.rescale(line([1, 2], 3, 3), check_refit.DELTA)
        self.assertEqual(scaled.scale, 300_000_000)
        self.assertEqual(scaled.radius, scaled.scale)
        self.assertEqual(Fraction(step, scaled.scale), check_refit.DELTA)
        self.assertEqual(scaled.points, ((100_000_000, 0, 0), (200_000_000, 0, 0)))


class ReportTests(unittest.TestCase):
    @staticmethod
    def write_json(path, value):
        path.write_text(json.dumps(value, sort_keys=True), encoding="utf-8")
        return verify.digest(path.read_bytes())

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.input_dir = Path(folder.name)
        self.means_path = self.input_dir / "means.json"
        self.report_path = self.input_dir / "refit.json"
        votes, maxima, refits = [], [], []

        # Clusters are > 2 apart. In the first two clusters the up triangle
        # cannot fit in a unit ball and the down one can. The last two
        # clusters each contain just one of these triangles.
        for cluster, (up, down) in enumerate(((True, True), (True, True),
                                               (True, False), (False, True))):
            x = 10 * cluster
            a, b, next_id = len(votes), len(votes) + 1, len(votes) + 2
            votes.extend([(x, 0, 0), (x + 1.9, 0, 0)])
            for present, y in ((up, 1.65), (down, -0.8)):
                if present:
                    c = len(votes)
                    votes.append((x + 0.95, y, 0))
                    maxima.append([a, b, c])
                    ids = [a, b]
                    if down:
                        ids.append(next_id + int(up))
                    refits.append({
                        "ids": [a, b, c],
                        "witness": [str(Fraction(20*x + 19, 20)), "0", "0"],
                        "covered_ids": ids,
                        "clique_count": 2 + int(y < 0),
                        "total_count": len(ids),
                        "search_stats": {"ignored": True},
                    })

        dataset = {
            "sets": [{
                "id": "reference",
                "pose": [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
                "indices": [0, 3],
            }],
            "evidence": {"diagnosticTolerance": 1},
            "proposals": [{"id": i, "source": [0, 0, 0], "target": point}
                          for i, point in enumerate(votes)],
        }
        manifest, means_cases, refit_cases = [], [], []
        for case in verify.CASES:
            data_path = self.input_dir / f"{case}.json"
            data_sha = self.write_json(data_path, dataset)
            meta = {"id": case, "epsilon": 2, "voxelSize": 1}
            manifest.append(meta)
            common = {"id": case, "n": len(votes), "data_sha256": data_sha, "radius": "1",
                      "clique_size": 3, "number_of_maxima": len(maxima)}
            instance = verify.registration(data_path, meta)
            mean_rows = []
            for ids in maxima:
                centre = tuple(Fraction(t, 3 * instance.scale)
                               for t in map(sum, zip(*(instance.points[i] for i in ids))))
                mean_rows.append({"ids": ids, "mean_translation": list(map(str, centre)),
                                  "covered_ids": verify.covered_ids(instance, centre)})
            means_cases.append({**common, "maxima": mean_rows})
            refit_cases.append({**common, "maxima": copy.deepcopy(refits)})

        manifest_sha = self.write_json(self.input_dir / "manifest.json", manifest)
        self.means = {"delta": "1/100000000", "manifest_sha256": manifest_sha, "cases": means_cases}
        self.report = {
            "delta": "0.00000001",  # Only witness coordinate strings must be canonical.
            "manifest_sha256": manifest_sha,
            "means_report_sha256": self.write_json(self.means_path, self.means),
            "script_sha256": "1" * 64,
            "depth_script_sha256": "2" * 64,
            "cases": refit_cases,
        }

    def check(self):
        self.write_json(self.report_path, self.report)
        return check_refit.check_refit(self.input_dir, self.means_path, self.report_path)

    def cli(self):
        return subprocess.run([sys.executable, "-B", check_refit.__file__, self.input_dir,
                               self.means_path, self.report_path],
                              text=True, capture_output=True, check=False)

    def test_full_cli_and_digest_binding(self):
        result = self.check()
        first = self.cli()
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertEqual(first.stderr, "")
        self.assertEqual(first.stdout, self.cli().stdout)
        self.assertEqual(json.loads(first.stdout), result)
        for key, path in (("script_sha256", Path(check_refit.__file__)),
                          ("verify_script_sha256", Path(verify.__file__)),
                          ("report_sha256", self.report_path), ("means_report_sha256", self.means_path),
                          ("manifest_sha256", self.input_dir / "manifest.json")):
            self.assertEqual(result[key], verify.digest(path.read_bytes()))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["delta"], "1/100000000")
        for row in result["cases"]:
            self.assertEqual(row["histogram"], [[2, 2, 1], [2, 3, 2], [3, 3, 3]])
            self.assertEqual((row["min_refit_count"], row["max_refit_count"]), (2, 3))
            self.assertEqual(row["dfs"]["boxes"], 2 * row["dfs"]["leaves"] - 6)
            self.assertGreater(row["dfs"]["max_level"], 0)

    def test_correctly_scored_witness_with_suboptimal_all_proposal_tiebreak(self):
        # Covers A and C instead of A and B. The first count is optimal, but
        # the secondary count loses because the down vote is not covered.
        self.report["cases"][0]["maxima"][0].update(
            witness=["19/40", "33/40", "0"], covered_ids=[0, 2], total_count=2)
        with self.assertRaisesRegex(ValueError, r"studyroom: maxima\[0\]: weighted DFS"):
            self.check()

    def test_wrong_report_types_values_and_order(self):
        original = self.report
        for path, replacement in (
            (("delta",), True),
            (("delta",), "0"),
            (("manifest_sha256",), "f" * 64),
            (("means_report_sha256",), "f" * 64),
            (("script_sha256",), False),
            (("depth_script_sha256",), "F" * 64),
            (("cases", 0), None),
            (("cases",), original["cases"][::-1]),
            (("cases", 0, "id"), 0),
            (("cases", 0, "n"), True),
            (("cases", 0, "radius"), 1),
            (("cases", 0, "number_of_maxima"), 5),
            (("cases", 0, "maxima"), original["cases"][0]["maxima"][::-1]),
            (("cases", 0, "maxima", 0, "ids"), [False, True, 2]),
            (("cases", 0, "maxima", 0, "witness"), ["19/20", "0"]),
            (("cases", 0, "maxima", 0, "witness", 0), "0"),
            (("cases", 0, "maxima", 0, "witness", 0), "38/40"),
            (("cases", 0, "maxima", 0, "witness", 1), "-0"),
            (("cases", 0, "maxima", 0, "witness", 1), False),
            (("cases", 0, "maxima", 0, "witness", 0), "1/0"),
            (("cases", 0, "maxima", 0, "covered_ids"), [1, 0, 3]),
            (("cases", 0, "maxima", 0, "covered_ids"), [0, 1, 2]),
            (("cases", 0, "maxima", 0, "covered_ids"), [False, True, 3]),
            (("cases", 0, "maxima", 0, "clique_count"), 3),
            (("cases", 0, "maxima", 0, "total_count"), True),
        ):
            with self.subTest(path=path, replacement=replacement):
                self.report = copy.deepcopy(original)
                node = self.report
                for key in path[:-1]:
                    node = node[key]
                node[path[-1]] = replacement
                with self.assertRaises(ValueError):
                    self.check()

    def test_true_in_one_count_field_and_decimal_in_another_fail(self):
        nominal = line([0], 2)
        row = {"witness": ["0", "0", "0"], "covered_ids": [0],
               "clique_count": True, "total_count": 1}
        with self.assertRaisesRegex(ValueError, "clique_count: mismatch"):
            check_refit.check_witness(nominal, 1, {0}, row)
        raw = json.dumps(self.report).replace('"number_of_maxima": 6',
                                               '"number_of_maxima": 6.0', 1)
        self.report_path.write_text(raw, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "number_of_maxima: mismatch"):
            check_refit.check_refit(self.input_dir, self.means_path, self.report_path)

    def test_cli_fails_closed_for_malformed_and_duplicate_keys(self):
        original = json.dumps(self.report)
        for raw in ('{"delta": null, ' + original[1:], "[]",
                    original.replace('"total_count": 3', '"total_count": NaN', 1)):
            with self.subTest(raw=raw[:80]):
                self.report_path.write_text(raw, encoding="utf-8")
                result = self.cli()
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, "")
                self.assertTrue(result.stderr.startswith("verification failed: "))

    def test_missing_means_clique_rejected_even_with_matching_digest(self):
        self.means["cases"][0]["maxima"].pop()
        self.report["means_report_sha256"] = self.write_json(self.means_path, self.means)
        with self.assertRaisesRegex(ValueError, "unexpected total number of means maxima"):
            self.check()


if __name__ == "__main__":
    unittest.main()
