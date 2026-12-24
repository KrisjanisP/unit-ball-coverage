import copy
import json
import tempfile
import unittest
from itertools import combinations, product
from pathlib import Path
from unittest.mock import patch

import check_means
import verify


class EnumerationTests(unittest.TestCase):
    def test_all_graphs_through_five_vertices_against_brute_force(self):
        for n in range(6):
            labels = range(n)
            edges = list(combinations(labels, 2))
            for present in product((False, True), repeat=len(edges)):
                graph = [set() for _ in labels]
                for (i, j), edge in zip(edges, present):
                    if edge:
                        graph[i].add(j)
                        graph[j].add(i)
                for size in range(n + 1):
                    for subset in combinations(labels, size):
                        candidates = set(subset)
                        for k in range(size + 2):
                            brute = [ids for ids in combinations(subset, k)
                                     if all(j in graph[i] for i, j in combinations(ids, 2))]
                            self.assertEqual(
                                check_means.enumerate_cliques(graph, candidates, k), brute,
                                (n, present, candidates, k),
                            )

    def test_peeling_a_vertex_does_not_discard_its_node(self):
        graph = [{1}, {0, 2}, {1}, {4, 5}, {3, 5}, {3, 4}]
        self.assertEqual(check_means.enumerate_cliques(graph, set(range(6)), 3),
                         [(3, 4, 5)])


class PerturbationTests(unittest.TestCase):
    @staticmethod
    def instance(xs, scale):
        return verify.Registration(tuple((x, 0, 0) for x in xs), scale, scale,
                                   (0, 0, 0), (), "")

    def test_labelled_graph_change_is_rejected(self):
        instance, step = check_means.rescale_for_delta(self.instance([0, 6], 3))
        self.assertEqual(instance.scale, 300_000_000)
        self.assertEqual(step, 3)
        with self.assertRaisesRegex(ValueError, "labelled graphs differ"):
            check_means.stable_graph(instance, step)

    def test_stable_graph_but_unstable_mean_is_rejected(self):
        instance, step = check_means.rescale_for_delta(self.instance([0, 2, 7], 4))
        self.assertEqual(check_means.stable_graph(instance, step),
                         [{1, 2}, {0, 2}, {0, 1}])
        with self.assertRaisesRegex(ValueError, "labelled hits differ"):
            check_means.score_mean(instance, step, (0, 1, 2))

    def test_score_uses_every_vote_not_only_clique_members(self):
        instance, step = check_means.rescale_for_delta(self.instance([0, 2, 19, -2], 10))
        self.assertEqual(check_means.score_mean(instance, step, (0, 1, 2)), {
            "ids": [0, 1, 2],
            "mean_translation": ["7/10", "0", "0"],
            "covered_ids": [0, 1, 3],
        })


class ReportTests(unittest.TestCase):
    @staticmethod
    def write_json(path, value):
        path.write_text(json.dumps(value, sort_keys=True), encoding="utf-8")
        return verify.digest(path.read_bytes())

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.input_dir = Path(folder.name)
        self.clique_path = self.input_dir / "clique.json"
        self.means_path = self.input_dir / "means.json"
        # This fixture does not depend on either solver being available.
        self.scripts = {name: digit * 64 for name, digit in (
            ("means.py", "1"), ("clique.py", "2"), ("verify.py", "3"), ("check_means.py", "4"),
        )}
        mock_hashes = patch.object(check_means, "script_hashes", return_value=self.scripts)
        mock_hashes.start()
        self.addCleanup(mock_hashes.stop)

        dataset = {
            "sets": [{
                "id": "reference",
                "pose": [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
                "indices": [0, 2],
            }],
            "evidence": {"diagnosticTolerance": 1},
            "proposals": [{"id": i, "source": [0, 0, 0], "target": [x, 0, 0]}
                          for i, x in enumerate([0, 10, 0.2, 10.8, 1.9, 11.6])],
        }
        manifest, self.cliques, cases = [], [], []
        for case in verify.CASES:
            data_sha = self.write_json(self.input_dir / f"{case}.json", dataset)
            manifest.append({"id": case, "epsilon": 2, "voxelSize": 1})
            common = {"id": case, "data_sha256": data_sha, "n": 6, "radius": "1",
                      "clique_size": 3}
            self.cliques.append({
                **common,
                "edges": 6,
                "ids": [0, 2, 4],
                "mean_translation": ["7/10", "0", "0"],
                "mean_count": 2,
                "upper_bound_evidence": {
                    "bound": 3, "core_degree": 0, "core_ids": list(range(6)),
                    "proof": {"branches": [], "colors": [[0, 1], [2, 3], [4, 5]]},
                },
            })
            cases.append({
                **common,
                "number_of_maxima": 2,
                "min_mean_count": 2,
                "max_mean_count": 3,
                "histogram": [[2, 1], [3, 1]],
                "maxima": [
                    {"ids": [0, 2, 4], "mean_translation": ["7/10", "0", "0"],
                     "covered_ids": [0, 2]},
                    {"ids": [1, 3, 5], "mean_translation": ["54/5", "0", "0"],
                     "covered_ids": [1, 3, 5]},
                ],
            })
        self.expected = {
            "script_sha256": self.scripts["means.py"],
            "clique_script_sha256": self.scripts["clique.py"],
            "manifest_sha256": self.write_json(self.input_dir / "manifest.json", manifest),
            "clique_report_sha256": self.write_json(self.clique_path, self.cliques),
            "delta": "1/100000000",
            "cases": cases,
        }

    def check(self):
        return check_means.check_means(self.input_dir, self.clique_path, self.means_path)

    def test_exact_hand_constructed_report_passes(self):
        means_sha = self.write_json(self.means_path, self.expected)
        self.assertEqual(self.check(), {
            "status": "verified",
            "manifest_sha256": self.expected["manifest_sha256"],
            "report_sha256": {"clique": self.expected["clique_report_sha256"], "means": means_sha},
            "script_sha256": self.scripts,
            "delta": "1/100000000",
            "cases": [{key: value for key, value in row.items() if key != "maxima"}
                      for row in self.expected["cases"]],
        })

    def test_full_schema_negative_controls(self):
        for path, replacement in (
            (("script_sha256",), "f" * 64),
            (("clique_report_sha256",), "f" * 64),
            (("unexpected",), None),
            (("cases", 0, "number_of_maxima"), 1),
            (("cases", 0, "histogram", 0, 1), True),
            (("cases", 0, "maxima", 0, "ids", 0), False),
            (("cases", 0, "maxima", 0, "covered_ids"), [0, 4]),
            (("cases", 0, "maxima", 0, "mean_translation", 0), "14/20"),
            (("cases", 0, "maxima"), list(reversed(self.expected["cases"][0]["maxima"]))),
        ):
            with self.subTest(path=path):
                supplied = copy.deepcopy(self.expected)
                node = supplied
                for key in path[:-1]:
                    node = node[key]
                node[path[-1]] = replacement
                self.write_json(self.means_path, supplied)
                with self.assertRaises(ValueError):
                    self.check()

    def test_rejects_decimal_in_integer_field(self):
        supplied = json.dumps(self.expected).replace('"number_of_maxima": 2',
                                                    '"number_of_maxima": 2.0', 1)
        self.means_path.write_text(supplied, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "number_of_maxima: type mismatch"):
            self.check()

    def test_strict_json_rejects_duplicate_keys_and_nonfinite_numbers(self):
        original = json.dumps(self.expected)
        for supplied, message in (
            ('{"delta": "1/100000000", ' + original[1:], "duplicate JSON object key"),
            (original.replace('"number_of_maxima": 2', '"number_of_maxima": NaN', 1),
             "nonfinite JSON number"),
        ):
            with self.subTest(message=message):
                self.means_path.write_text(supplied, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    self.check()

    def test_invalid_clique_upper_bound_proof_is_rejected(self):
        self.cliques[0]["upper_bound_evidence"]["proof"]["colors"][0] = [0, 2]
        self.expected["clique_report_sha256"] = self.write_json(self.clique_path, self.cliques)
        self.write_json(self.means_path, self.expected)
        with self.assertRaisesRegex(ValueError, "clique color class contains an edge"):
            self.check()


if __name__ == "__main__":
    unittest.main()
