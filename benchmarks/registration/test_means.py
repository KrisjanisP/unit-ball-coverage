"""Exhaustive small-graph and exact-arithmetic tests for all clique means."""

import hashlib
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import clique
import means


def bit_graph(n, edges):
    graph = [0] * n
    for i, j in edges:
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return graph


def on_x_axis(labels, xs, scale=1):
    return clique.Instance(labels, tuple((x, 0, 0) for x in xs),
                           scale, scale, "synthetic")


class EnumerationTests(unittest.TestCase):
    def test_all_simple_graphs_through_five_vertices(self):
        for n in range(6):
            labels = (17, -2, 4, 101, -11)[:n]
            pairs = list(combinations(range(n), 2))
            for mask in range(1 << len(pairs)):
                edges = {pair for i, pair in enumerate(pairs) if mask & (1 << i)}
                graph = bit_graph(n, edges)
                for size in range(n + 1):
                    with self.subTest(n=n, mask=mask, size=size):
                        expected = sorted(tuple(sorted(labels[v] for v in group))
                                          for group in combinations(range(n), size)
                                          if all(e in edges for e in combinations(group, 2)))
                        self.assertEqual(sorted(means.size_k_cliques(graph, labels, size)),
                                         expected)

    def test_degree_and_color_equality_are_not_pruned(self):
        # Both triangles are exactly at the degree-2 threshold after the
        # three-vertex tail peels. The edgeless case needs the last color.
        edges = [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5),
                 (0, 6), (6, 7), (7, 8)]
        labels = (8, -9, 6, 9, 14, -5, 0, 1, 2)
        graph = bit_graph(len(labels), edges)
        self.assertEqual(sorted(means.size_k_cliques(graph, labels, 3)),
                         [(-9, 6, 8), (-5, 9, 14)])
        self.assertEqual(sorted(means.size_k_cliques([0, 0], (-8, 15), 1)),
                         [(-8,), (15,)])

    def test_empty_graph_and_invalid_target(self):
        self.assertEqual(list(means.size_k_cliques([], (), 0)), [()])
        self.assertEqual(list(means.size_k_cliques([], (), 1)), [])
        with self.assertRaisesRegex(ValueError, "invalid target size"):
            list(means.size_k_cliques([], (), -1))


class ScoringTests(unittest.TestCase):
    def test_exact_closed_boundaries_at_three_radii(self):
        scale = 50_000_000
        radius = 5 * scale
        ids = (100, 11, 13, 14, 12, 10)
        points = ((0, 0, 0), (0, -radius + 1, 0), (radius + 1, 0, 0),
                  (radius + 2, 0, 0), (0, 3*scale, -4*scale), (radius - 2, 0, 0))
        instance = clique.Instance(ids, points, scale, radius, "boundary")
        score = means.mean_scorer(instance, 1)
        self.assertEqual(score((100,)),
                         (["0", "0", "0"], ([10, 11, 100], [10, 11, 12, 100],
                                            [10, 11, 12, 13, 100])))

    def test_mean_scores_a_label_outside_the_core(self):
        instance = on_x_axis((-4, 0, 7, 18, 30, 99), (0, 0, 0, 40, 40, -3), 20)
        row = clique.solve("case", instance)
        self.assertEqual(row["ids"], [-4, 0, 7, 18, 30])
        report = means.check_case("case", instance, row)
        self.assertEqual(report["histogram"], [[4, 1]])
        self.assertEqual(report["maxima"], [{
            "ids": [-4, 0, 7, 18, 30],
            "mean_translation": ["4/5", "0", "0"],
            "covered_ids": [-4, 0, 7, 99],
        }])

    def test_empty_coverage_is_valid_but_empty_clique_is_not(self):
        with self.assertRaisesRegex(ValueError, "nonempty clique"):
            means.mean_scorer(on_x_axis((), ()), 0)
        points = ((3, 3, 3), (3, -3, -3), (-3, 3, -3), (-3, -3, 3))
        instance = clique.Instance((-2, 1, 3, 9), points, 3, 5, "tetrahedron")
        report = means.check_case("case", instance, clique.solve("case", instance))
        self.assertEqual(report["histogram"], [[0, 1]])
        self.assertEqual(report["maxima"][0]["covered_ids"], [])

    def test_unstable_labels_in_a_nonselected_maximum_are_rejected(self):
        scale = 100_000_000
        # The second clique's last vote lies at exactly r or r+2*delta from
        # its mean. The selected first clique is stable in either case.
        for offset in (150_000_000, 150_000_003):
            with self.subTest(offset=offset):
                xs = (0, 0, 0, 10*scale, 10*scale, 10*scale + offset)
                instance = on_x_axis((1, 2, 3, 4, 5, 6), xs, scale)
                row = clique.solve("case", instance)
                self.assertEqual(row["ids"], [1, 2, 3])
                with self.assertRaisesRegex(ValueError, r"unstable mean labels.*\(4, 5, 6\)"):
                    means.check_case("case", instance, row)

    def test_invalid_certificates_are_rejected_before_enumeration(self):
        instance = on_x_axis((1, 2), (0, 0))
        row = clique.solve("case", instance)
        invalid = (
            (dict(row, edges=0), "metadata mismatch"),
            (dict(row, clique_size=0), "witness mismatch"),
            (dict(row, upper_bound_evidence=dict(row["upper_bound_evidence"], bound=3)),
             "upper bound differs"),
        )
        for bad_row, message in invalid:
            with self.subTest(message=message), patch.object(means, "size_k_cliques") as enum:
                with self.assertRaisesRegex(ValueError, message):
                    means.check_case("case", instance, bad_row)
                enum.assert_not_called()

    def test_missing_witness_and_duplicate_maximum_are_rejected(self):
        instance = on_x_axis((1, 2), (0, 0))
        row = clique.solve("case", instance)
        for ids, message in (([], "missed certified witness"),
                             ([(1, 2), (1, 2)], "duplicate maximum clique")):
            with self.subTest(message=message), patch.object(means, "size_k_cliques",
                                                            return_value=ids):
                with self.assertRaisesRegex(ValueError, message):
                    means.check_case("case", instance, row)


class ReportTests(unittest.TestCase):
    def test_cli_writes_exact_schema_and_canonical_bytes(self):
        xs = [(15, 0), (-9, 0), (4, 1.8), (11, 10), (-3, 10.1), (12, 10.2), (0, 100)]
        data = {
            "sets": [{"id": "reference", "pose": [1, 0, 0, 0, 0, 1, 0, 0,
                                                  0, 0, 1, 0, 0, 0, 0, 1]}],
            "evidence": {"diagnosticTolerance": 1},
            "proposals": [{"id": label, "source": [0, 0, 0], "target": [x, 0, 0]}
                          for label, x in xs],
        }
        sha = lambda raw: hashlib.sha256(raw).hexdigest()
        data_raw = json.dumps(data).encode()
        manifest_raw = b'[{"id":"fixture"}]\n'
        script = Path(means.__file__)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / "manifest.json").write_bytes(manifest_raw)
            data_file = path / "fixture.json"
            data_file.write_bytes(data_raw)
            row = clique.solve("fixture", clique.load_instance(data_file))
            clique_raw = json.dumps([row]).encode()
            report_file = path / "clique.json"
            report_file.write_bytes(clique_raw)
            raw = subprocess.check_output([sys.executable, "-B", script, path, report_file])

        expected = {
            "script_sha256": sha(script.read_bytes()),
            "clique_script_sha256": sha(Path(clique.__file__).read_bytes()),
            "manifest_sha256": sha(manifest_raw),
            "clique_report_sha256": sha(clique_raw),
            "delta": "1/100000000",
            "cases": [{
                "id": "fixture",
                "data_sha256": sha(data_raw),
                "n": 7,
                "radius": "1",
                "clique_size": 3,
                "number_of_maxima": 2,
                "min_mean_count": 2,
                "max_mean_count": 3,
                "histogram": [[2, 1], [3, 1]],
                "maxima": [
                    {"ids": [-9, 4, 15], "mean_translation": ["3/5", "0", "0"],
                     "covered_ids": [-9, 15]},
                    {"ids": [-3, 11, 12], "mean_translation": ["101/10", "0", "0"],
                     "covered_ids": [-3, 11, 12]},
                ],
            }],
        }
        self.assertEqual(raw, (json.dumps(expected, sort_keys=True, separators=(",", ":"))
                               + "\n").encode())

    def test_empty_manifest_and_mismatched_cases(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            report = path / "clique.json"
            report.write_bytes(b"[]")
            for raw, message in ((b"[]", "nonempty manifest"),
                                 (b'[{"id":"fixture"}]', "do not match manifest")):
                with self.subTest(raw=raw):
                    (path / "manifest.json").write_bytes(raw)
                    with self.assertRaisesRegex(ValueError, message):
                        means.run(path, report)


if __name__ == "__main__":
    unittest.main()
