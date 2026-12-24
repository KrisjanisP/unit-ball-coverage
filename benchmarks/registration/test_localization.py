import itertools
import json
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

import depth
import localization as loc


def labelled(points):
    return tuple((i, *point) for i, point in enumerate(points))


def line(*xs):
    return labelled((x, 0, 0) for x in xs)


def leaves(tree):
    return [leaf for x in tree for y in x for leaf in y]


class TripleTests(unittest.TestCase):
    def test_radius_squared(self):
        fixtures = [
            ((0, 0, 0), 0),                    # coincident
            ((0, 4, 4), 1),                    # repeated point
            ((4, 4, 16), 4),                   # collinear
            ((4, 4, 8), 2),                    # right
            ((5, 5, 16), 4),                   # obtuse
            ((8, 8, 8), Fraction(8, 3)),       # acute
            ((80, 80, 64), 25),                # acute, tangent at r = 5
        ]
        for sides, expected in fixtures:
            with self.subTest(sides=sides):
                self.assertEqual(Fraction(*loc.min_radius2_terms(*sides[::-1])), expected)

    def test_exact_counts(self):
        fixtures = [
            (line(0, 0, 22), 10, 1, (1, 0, 0, 0, 1)),  # expanded graph adds edges
            (line(0, 0, 20), 10, 1, (3, 1, 0, 1, 1)),  # closed diameter
            (line(0, 10, 20), 10, 1, (3, 1, 0, 1, 1)),  # collinear
            (line(0, 0, 0, 0), 1, 1, (6, 4, 4, 4, 4)),  # distinct coincident labels
            (labelled([(0, 0, 0), (40, 40, 0), (40, 0, 40)]),
             30, 1, (3, 1, 0, 0, 0)),  # acute clique but no common ball
            (labelled([(50, 0, 0), (-30, 40, 0), (-30, -40, 0), (50, 0, 0), (1000, 0, 0)]),
             50, 1, (6, 4, 2, 4, 4)),  # acute circumradius tangency with a duplicate
            ((), 0, 0, (0, 0, 0, 0, 0)),
        ]
        fields = ("edges", "triangles", "Q3_minus", "Q3", "Q3_plus")
        for points, radius, step, expected in fixtures:
            with self.subTest(points=points, radius=radius):
                counts = loc.triple_counts(points, radius, step)
                self.assertEqual(tuple(counts[key] for key in fields), expected)
        with self.assertRaises(ValueError):
            loc.triple_counts(line(0), 0, 1)


class WindowTests(unittest.TestCase):
    def test_empty_zero_and_inclusive(self):
        fixtures = [
            ((), 1, [], (None, None)),
            (line(0, 0, 1, 2), 0, [(0, 1), (2,), (3,)], (0, 0)),
            (line(0, 2, 4, 6), 1, [(0, 1, 2), (2, 3)], (0, 0)),
            (line(-1, -6, -3, -5), 1, [(1, 2, 3), (0, 2)], (0, 1)),
            (line(0, 5), 1, [(0,), (1,)], (2, 1)),  # gap from beyond the emitted window
        ]
        for points, radius, expected, gaps in fixtures:
            with self.subTest(points=points, radius=radius):
                tree, actual_gaps = loc.window_tree(points, radius)
                self.assertEqual(leaves(tree), expected)
                self.assertEqual(actual_gaps, gaps)

    def test_minimum_label_can_swap(self):
        before, _ = loc.window_tree(line(0, 1, 12, 24), 4)
        after, _ = loc.window_tree(line(1, 0, 12, 24)[::-1], 4)
        tied, _ = loc.window_tree(line(0, 0, 12, 24), 4)
        self.assertEqual(before, after)
        self.assertEqual(before, tied)
        self.assertEqual(leaves(before), [(0, 1, 2), (2, 3), (3,)])

    def test_exact_gap_of_two_steps_is_not_a_strict_margin(self):
        before, gaps = loc.window_tree(line(0, 10), 4)
        after, _ = loc.window_tree(line(1, 9), 4)
        self.assertEqual(gaps[0], 2)
        self.assertEqual(leaves(before), [(0, 1), (1,)])
        self.assertEqual(leaves(after), [(0, 1)])

    def test_overlap_on_three_axes(self):
        points = labelled(itertools.product((0, 3, 4), repeat=3))
        counts = loc.leaf_counts(points, 1, 1, [13])
        self.assertEqual(counts["leaves"], 8)
        self.assertEqual(counts["total_leaf_records"], 125)
        self.assertEqual(counts["max_size"], 27)
        self.assertEqual(counts["H"], 27**3 + 3*18**3 + 3*12**3 + 8**3)
        self.assertEqual(counts["max_label_multiplicity"], 8)
        self.assertEqual(counts["leaves_containing_reported_joint_witness"], 8)


class ReportTests(unittest.TestCase):
    def test_delta_denominator(self):
        reg = depth.Registration(((31, Fraction(1, 7), 0, 0),), Fraction(1, 3),
                                 (0, 0, 0), (), "")
        scale, points, radius, _, step = loc.scale_with_delta(reg)
        self.assertEqual(Fraction(points[0][1], scale), Fraction(1, 7))
        self.assertEqual(Fraction(radius, scale), Fraction(1, 3))
        self.assertEqual(Fraction(step, scale), Fraction(1, 100_000_000))

    def test_manifest_and_depth_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            path = directory / "demo.json"
            manifest = directory / "manifest.json"
            report_path = directory / "depth.json"
            manifest.write_text('[{"id": "demo", "epsilon": 2, "voxelSize": 1}]')
            raw = json.dumps({
                "evidence": {"diagnosticTolerance": 1},
                "sets": [{"id": "reference", "indices": [-3, 9, 20],
                          "pose": [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]}],
                "proposals": [{"id": i, "source": [0, 0, 0], "target": [x, 0, 0]}
                              for i, x in [(9, 0), (-3, -1), (20, 1)]],
            })
            path.write_text(raw)
            result = depth.solve(path)
            report = dict(script_sha256=loc.digest(Path(depth.__file__).read_bytes()),
                          manifest_sha256=loc.digest(manifest.read_bytes()),
                          cases=[{"id": "demo", **result}])
            report_path.write_text(json.dumps(report))
            case, = loc.run(directory, report_path)["cases"]
            self.assertEqual((case["maximum_depth"], case["Q3"], case["H"]), (3, 1, 27))
            path.write_text(raw + "\n")
            with self.assertRaisesRegex(ValueError, "data_sha256"):
                loc.run(directory, report_path)
            path.write_text(raw)
            for key, bad in [("n", 3.0), ("radius", "3"), ("maximum_depth", True),
                             ("witness_covered_ids", [-3, 9, 99])]:
                with self.subTest(key=key):
                    report["cases"] = [{"id": "demo", **result, key: bad}]
                    report_path.write_text(json.dumps(report))
                    with self.assertRaisesRegex(ValueError, key):
                        loc.run(directory, report_path)
            manifest.write_text(manifest.read_text() + "\n")
            with self.assertRaisesRegex(ValueError, "manifest_sha256"):
                loc.run(directory, report_path)


if __name__ == "__main__":
    unittest.main()
