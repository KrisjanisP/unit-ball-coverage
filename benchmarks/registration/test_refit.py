"""Exact refit tests: closed coverage, lexicographic ties, and fail-closed replay."""

import copy
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import clique
import depth
import means
import refit


def axis(*entries):
    return tuple((label, x, 0, 0) for label, x in entries)


class SearchTests(unittest.TestCase):
    def test_tangency_resolves_primary_tie_by_total_not_total_alone(self):
        # A primary-only search could stop at 0 with (1, 2). The lexicographic
        # winner at 2 has two exact tangencies (x=-2 and the x=6 duplicates).
        # Total-only would choose x=20, outside the positive-primary root.
        points = axis((50, 0), (11, 6), (-8, 6), (7, -2),
                      *((label, 20) for label in range(70, 75)))
        centre2, ids, stats = refit.maximum_score(points, 4, (50,), (0, 0, 0))
        self.assertEqual(centre2, (4, 0, 0))
        self.assertEqual(ids, (-8, 7, 11, 50))
        self.assertEqual(refit.score(ids, {50}), (1, 4))
        self.assertEqual(stats["initial_score"], (1, 2))
        self.assertEqual(stats["root_upper_bound"], (1, 4))
        self.assertEqual(stats["unsettled_boxes"], 0)
        self.assertEqual(stats["boxes_generated"], 2 * stats["boxes_split"] + 1)

    def test_root_boundary_contact_counts(self):
        points = axis((30, 0), (-1, 8), (2, 9))
        _, ids, stats = refit.maximum_score(points, 4, (30,), (8, 0, 0))
        self.assertEqual(ids, (-1, 30))
        self.assertEqual(stats["root_upper_bound"], (1, 2))
        self.assertEqual(stats["terminal_boxes"], 1)

    def test_matches_independent_collinear_endpoint_oracle(self):
        # Projection to the x-axis only improves coverage. On the axis an
        # optimal closed interval intersection contains an input endpoint.
        points = axis((8, 0), (1, 48), (-6, 96), (12, 144), (3, 144), (77, 240))
        for r in (32, 64, 80):
            for primary in combinations((8, 1, -6, 12, 3, 77), 2):
                with self.subTest(r=r, primary=primary):
                    expected = max(
                        refit.score([i for i, x, _, _ in points if abs(t - x) <= r], primary)
                        for _, a, _, _ in points for t in (a-r, a+r)
                    )
                    _, ids, _ = refit.maximum_score(points, r, primary, (999, 0, 0))
                    self.assertEqual(refit.score(ids, primary), expected)

    def test_box_and_depth_limits_fail_closed(self):
        points = axis((50, 0), (11, 6), (7, -2))
        for limits in ({"max_boxes": 1}, {"max_boxes": 2}, {"max_tree_depth": 0}):
            with self.subTest(limits=limits), self.assertRaisesRegex(ArithmeticError, "limit reached"):
                refit.maximum_score(points, 4, (50,), (0, 0, 0), **limits)
        with self.assertRaisesRegex(ValueError, "invalid scaled search"):
            refit.maximum_score(points, 4, (50,), (0, 0, 0), max_tree_depth=False)

    def test_integer_grid_exhaustion_is_not_a_proof(self):
        points = ((1, 0, 0, 0), (2, 1, 2, 0))
        with self.assertRaisesRegex(ArithmeticError, "integer grid exhausted"):
            refit.maximum_score(points, 1, (1,), (0, 0, 0))
        rescaled = ((1, 0, 0, 0), (2, 16, 32, 0))
        self.assertEqual(refit.maximum_score(rescaled, 16, (1,), (0, 0, 0))[1], (1,))

    def test_rejects_bad_search_labels(self):
        for points, primary in ((axis((1, 0), (1, 3)), (1,)),
                                (axis((1, 0)), ()), (axis((1, 0)), (2,)),
                                (axis((1, 0)), (True,)), (axis((1, 0)), (1, 1))):
            with self.subTest(points=points, primary=primary), self.assertRaises(ValueError):
                refit.maximum_score(points, 3, primary, (0, 0, 0))

    def test_rejects_contracted_and_expanded_score_discrepancies(self):
        # Both discrepancies affect only the second coordinate.
        with self.assertRaisesRegex(ValueError, "drops at r - delta"):
            refit.certify_refit(axis((50, 0), (11, 80)), 40, 4, (50,), (80, 0, 0))
        # The nominal witness at 0 keeps the same labels at both endpoints,
        # but another centre scores better at the expanded radius.
        with self.assertRaisesRegex(ValueError, r"increases at r \+ delta$"):
            refit.certify_refit(axis((50, 0), (11, 90)), 40, 10, (50,), (0, 0, 0))

    def test_contracting_may_need_another_tied_optimal_witness(self):
        points = axis((50, 0), (-8, 60), (11, 60))
        centre2, ids, score, stats = refit.certify_refit(points, 40, 1, (50,), (40, 0, 0))
        self.assertIsNotNone(stats["contracted"])
        self.assertEqual(ids, (-8, 11, 50))
        self.assertEqual(score, (1, 3))
        for radius in (39, 40, 41):
            self.assertEqual(depth.covered_ids(points, radius, centre2), ids)


class ReportTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name)
        self.manifest = b'[{"id":"fixture"},{"id":"other"}]\n'
        (self.path / "manifest.json").write_bytes(self.manifest)
        xs = [(15, 0), (-9, 0), (4, 1.8), (11, 10), (-3, 10.1), (12, 10.2), (0, 100)]
        data = {
            "sets": [{"id": "reference", "pose": [1, 0, 0, 0, 0, 1, 0, 0,
                                                  0, 0, 1, 0, 0, 0, 0, 1],
                      "indices": [-9, 15]}],
            "evidence": {"diagnosticTolerance": 1},
            "proposals": [{"id": label, "source": [0, 0, 0], "target": [x, 0, 0]}
                          for label, x in xs],
        }
        clique_rows = []
        for case in ("fixture", "other"):
            path = self.path / f"{case}.json"
            path.write_text(json.dumps(data))
            clique_rows.append(clique.solve(case, clique.load_instance(path)))
        clique_file = self.path / "clique.json"
        clique_file.write_text(json.dumps(clique_rows))
        self.upstream = means.run(self.path, clique_file)
        self.means_file = self.path / "means.json"
        self.script = Path(refit.__file__)

    def write_report(self, report):
        raw = json.dumps(report).encode()
        self.means_file.write_bytes(raw)
        return raw

    def test_cli_preserves_means_order_and_replays_identically_when_optimized(self):
        def digest(raw):
            return hashlib.sha256(raw).hexdigest()

        self.upstream["cases"].reverse()
        for row in self.upstream["cases"]:
            row["maxima"].reverse()
        source = self.write_report(self.upstream)
        command = ["-B", self.script, self.path, self.means_file]
        raw = subprocess.check_output([sys.executable, *command])
        self.assertEqual(raw, subprocess.check_output([sys.executable, "-O", *command]))
        output = json.loads(raw)
        self.assertEqual(raw, (json.dumps(output, sort_keys=True, separators=(",", ":"))
                               + "\n").encode())
        self.assertEqual({key: value for key, value in output.items() if key != "cases"}, {
            "script_sha256": digest(self.script.read_bytes()),
            "depth_script_sha256": digest(Path(depth.__file__).read_bytes()),
            "manifest_sha256": digest(self.manifest),
            "means_report_sha256": digest(source),
            "delta": str(refit.DELTA),
        })
        self.assertEqual([row["id"] for row in output["cases"]], ["other", "fixture"])
        for expected, case in zip(self.upstream["cases"], output["cases"], strict=True):
            for key, value in case.items():
                if key != "maxima":
                    self.assertIs(type(value), type(expected[key]))
                    self.assertEqual(value, expected[key])
            self.assertEqual([row["ids"] for row in case["maxima"]],
                             [row["ids"] for row in expected["maxima"]])
            registration = depth.load_registration(self.path / f"{case['id']}.json")
            for row in case["maxima"]:
                self.assertEqual(row["covered_ids"], row["ids"])
                self.assertEqual((row["clique_count"], row["total_count"]), (3, 3))
                centre = tuple(Fraction(x) for x in row["witness"])
                self.assertEqual(list(map(str, centre)), row["witness"])
                for r in (registration.radius - refit.DELTA, registration.radius,
                          registration.radius + refit.DELTA):
                    hit = sorted(label for label, *coords in registration.votes
                                 if sum((a-b)**2 for a, b in zip(coords, centre)) <= r*r)
                    self.assertEqual(hit, row["covered_ids"])
                for stage in ("nominal", "expanded"):
                    self.assertEqual(row["search_stats"][stage]["unsettled_boxes"], 0)
                    self.assertLessEqual(row["search_stats"][stage]["max_terminal_upper_bound"],
                                         [3, 3])

    def test_rejects_malformed_required_metadata_and_labels(self):
        mutations = (
            ((), "manifest_sha256", "0"*64, "manifest hash or delta mismatch"),
            ((), "delta", 1e-8, "manifest hash or delta mismatch"),
            (("cases", 0), "id", "../fixture", "distinct means report case ids"),
            (("cases", 0), "id", "other", "distinct means report case ids"),
            (("cases", 0), "id", "unlisted", "do not match manifest"),
            (("cases", 0), "n", 7.0, "metadata mismatch"),
            (("cases", 0), "radius", 1, "metadata mismatch"),
            (("cases", 0), "clique_size", True, "invalid clique size"),
            (("cases", 0), "number_of_maxima", 1, "list/count mismatch"),
            (("cases", 0, "maxima", 0), "ids", [-9, True, 15], "invalid clique labels"),
            (("cases", 0, "maxima", 0), "ids", [-9, -9, 15], "invalid clique labels"),
            (("cases", 0, "maxima", 0), "ids", [-9, 4, 99], "invalid clique labels"),
            (("cases", 0, "maxima", 0), "ids", [-9, 4, 12], "not a clique"),
            (("cases", 0, "maxima", 0), "covered_ids", [-9, 4, 15], "mean coverage labels"),
            (("cases", 0, "maxima", 0), "mean_translation", ["0", "0", "0"], "reported mean"),
            (("cases", 0), "histogram", [[2, True], [3, True]], "invalid mean-coverage"),
        )
        for path, key, value, message in mutations:
            with self.subTest(path=path, key=key, value=value):
                report = copy.deepcopy(self.upstream)
                target = report
                for element in path:
                    target = target[element]
                target[key] = value
                self.write_report(report)
                with self.assertRaisesRegex(ValueError, message):
                    refit.run(self.path, self.means_file)
        maxima = self.upstream["cases"][0]["maxima"]
        maxima[1] = maxima[0]
        self.write_report(self.upstream)
        with self.assertRaisesRegex(ValueError, "duplicate labelled maximum clique"):
            refit.run(self.path, self.means_file)

    def test_duplicate_json_key_gives_no_partial_report_even_when_optimized(self):
        raw = self.write_report(self.upstream)
        self.means_file.write_bytes(b'{"delta":null,' + raw[1:])
        proc = subprocess.run([sys.executable, "-O", "-B", self.script, self.path,
                               self.means_file], capture_output=True, check=False)
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(proc.stdout, b"")
        self.assertIn(b"duplicate JSON key: delta", proc.stderr)

    def test_rejects_malformed_input_proposal_label(self):
        self.write_report(self.upstream)
        path = self.path / "fixture.json"
        data = json.loads(path.read_bytes())
        data["proposals"][0]["id"] = True
        path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "fixture: expected a distinct integer proposal id"):
            refit.run(self.path, self.means_file)


if __name__ == "__main__":
    unittest.main()
