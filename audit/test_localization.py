"""Offline geometry and tamper controls for the independent localization audit."""

from contextlib import contextmanager
from itertools import permutations, product
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from audit import check_localization as loc


class TripleTests(unittest.TestCase):
    def test_radius_tangencies_in_every_base_order(self):
        examples = (
            # Acute, on the radius-5 circle in the x/z plane.
            (((-5, 0, 0), (3, 0, 4), (3, 0, -4)), 5),
            # Right, obtuse and collinear: the endpoints of the diameter.
            (((-5, 0, 0), (0, -5, 0), (5, 0, 0)), 5),
            (((-5, 0, 0), (2, 1, 0), (5, 0, 0)), 5),
            (((-5, 0, 0), (2, 0, 0), (5, 0, 0)), 5),
        )
        for points, radius in examples:
            for order in permutations(points):
                with self.subTest(order=order):
                    stats, _, edges_digest = loc.triple_counts(order, (7, -3, 2), radius, 1)
                    self.assertEqual(stats, dict(edges=3, triangles=1, Q3_minus=0,
                                                 Q3=1, Q3_plus=1))
                    self.assertEqual(edges_digest, loc.digest(b"-3 2\n-3 7\n2 7\n"))

    def test_acute_clique_has_no_common_ball_at_any_margin(self):
        points = ((0, 0, 0), (40, 40, 0), (40, 0, 40))
        stats, stable, _ = loc.triple_counts(points, (0, 1, 2), 30, 1)
        self.assertTrue(stable)
        self.assertEqual(stats, dict(edges=3, triangles=1, Q3_minus=0, Q3=0, Q3_plus=0))

    def test_expanded_only_and_coincident_records(self):
        stats, stable, _ = loc.triple_counts(((0, 0, 0), (0, 0, 0), (-6, 0, 0)), (1, 1, 2), 2, 1)
        self.assertFalse(stable)
        self.assertEqual(stats, dict(edges=1, triangles=0, Q3_minus=0, Q3=0, Q3_plus=1))
        stats, stable, _ = loc.triple_counts(((-2, -2, -2),)*4, (1, 1, 2, 3), 0, 0)
        self.assertTrue(stable)
        self.assertEqual(stats, dict(edges=6, triangles=4, Q3_minus=4, Q3=4, Q3_plus=4))
        with self.assertRaisesRegex(ValueError, "negative radius"):
            loc.triple_counts(((1, 2, 3),), (1,), 1, 2)


class WindowTests(unittest.TestCase):
    def test_strict_next_start_inclusive_end_and_active_suffix_gaps(self):
        points = ((6, 0, 0), (4, 0, 0), (0, 0, 0), (2, 0, 0))
        result = loc.window_counts(points, (10, 4, 8, 2), 1, 1, (4,))
        self.assertEqual(result["ordered_tree_sha256"], loc.digest(b"[[[[2,4,8]]],[[[4,10]]]]"))
        self.assertEqual(result["leaves_containing_reported_joint_witness"], 2)
        self.assertEqual(result["min_threshold_gap"], {"2r": "0", "4r": "0"})
        result = loc.window_counts(((5, 0, 0), (0, 0, 0)), (1, 2), 1, 2, (2,))
        self.assertEqual(result["min_threshold_gap"], {"2r": "1", "4r": "1/2"})

    def test_axis_order_zero_radius_and_empty_input(self):
        points = ((5, 1, 6), (0, 5, 0), (0, 0, 7), (0, 0, 0), (0, 1, 0))
        result = loc.window_counts(points, (1, 2, 3, 4, 5), 0, 1, (4,))
        self.assertEqual(result["ordered_tree_sha256"],
                         loc.digest(b"[[[[4],[3]],[[5]],[[2]]],[[[1]]]]"))
        empty = loc.window_counts((), (), 1, 1, ())
        self.assertEqual(empty["min_threshold_gap"], {"2r": None, "4r": None})
        self.assertEqual(empty["ordered_tree_sha256"], loc.digest(b"[]"))
        with self.assertRaisesRegex(ValueError, "absent"):
            loc.window_counts(points, (1, 2, 3, 4, 5), 0, 1, (4, 3))

    def test_repeated_labels_are_sets_in_digest_but_all_records_contribute(self):
        result = loc.window_counts(((0, 0, 0), (0, 0, 0), (3, 0, 0)), (42, 7, 42), 1, 1, (42, 42))
        self.assertEqual(result["ordered_tree_sha256"], loc.digest(b"[[[[7,42]]],[[[42]]]]"))
        self.assertEqual(result["max_label_multiplicity"], 2)
        self.assertEqual(result["leaves_containing_reported_joint_witness"], 2)
        self.assertEqual(result["total_leaf_records"], 4)
        self.assertEqual(result["max_size"], 3)
        self.assertEqual(result["H"], 28)
        self.assertEqual(result["N_cubed"], 27)

    def test_three_axis_multiplicity(self):
        points = tuple(product((0, 3, 4), repeat=3))
        result = loc.window_counts(points, tuple(range(27)), 1, 1, (13,))
        self.assertEqual(result["leaves"], 8)
        self.assertEqual(result["total_leaf_records"], 125)
        self.assertEqual(result["max_size"], 27)
        self.assertEqual(result["H"], 27**3 + 3*18**3 + 3*12**3 + 8**3)
        self.assertEqual(result["max_label_multiplicity"], 8)
        self.assertEqual(result["leaves_containing_reported_joint_witness"], 8)


# The 90 degree rotation is nonsymmetric and has a nonzero translation.
# All three votes equal (0.1, 0.2, 0.3) despite differing source/target rows.
EXPORT = b"""{
  "sets": [{"id": "ignore"}, {"id": "reference", "indices": [7, -2, 5],
            "pose": [0,-1,0,0.1, 1,0,0,0.2, 0,0,1,0.3, 0,0,0,1]}],
  "proposals": [{"id": 5, "source": [0.1,0.3,0.5], "target": [-0.2,0.3,0.8]},
                {"id": 7, "source": [0,0,0], "target": [0.1,0.2,0.3]},
                {"id": -2, "source": [0.3,0.2,0.1], "target": [-0.1,0.5,0.4]}],
  "evidence": {"diagnosticTolerance": 1e-1}
}"""
META = b"""[{"id":"first", "voxelSize":0.1, "epsilon":0.2},
            {"id":"second","voxelSize":0.1, "epsilon":0.2}]"""


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.scripts = tmp / "registration"
        self.inputs = tmp / "inputs"
        self.results = self.scripts / "results"
        self.results.mkdir(parents=True)
        self.inputs.mkdir()
        names = ("first", "second")
        self.enterContext(patch.object(loc, "CASES", names))
        exports = {"first.json": EXPORT, "second.json": EXPORT+b"\n", "manifest.json": META}
        pins = {}
        for file, raw in exports.items():
            (self.inputs / file).write_bytes(raw)
            pins[file] = loc.digest(raw)
        self.pin_path = self.scripts / "inputs.sha256"
        self.pin_path.write_text("".join(f"{h}  {f}\n" for f, h in pins.items()), encoding="ascii")

        script_hashes = {}
        for name in ("localization", "clique", "depth", "verify", "robustness"):
            raw = f'raise RuntimeError("{name} must not be executed")\n'.encode("ascii")
            (self.scripts / f"{name}.py").write_bytes(raw)
            script_hashes[name] = loc.digest(raw)

        manifest_hash = pins["manifest.json"]
        common = [dict(id=case, n=3, radius="1/10", data_sha256=pins[f"{case}.json"])
                  for case in names]
        t = ["1/10", "1/5", "3/10"]
        labels = [-2, 5, 7]
        labels_sha = loc.digest(b"[-2,5,7]")
        depth_rows = [dict(row, supplied_translation=t, supplied_count=3, reference_ids_match=True,
                           supplied_covered_ids=labels, witness_translation=t, maximum_depth=3,
                           witness_covered_ids=labels,
                           upper_bound_replay=dict(max_terminal_upper_bound=3, unsettled_boxes=0))
                      for row in common]
        self.write_report("depth", dict(script_sha256=script_hashes["depth"],
                                        manifest_sha256=manifest_hash, cases=depth_rows))
        self.write_report("clique", [dict(row, edges=3) for row in common])
        hashes = {name: loc.digest((self.results / f"{name}.json").read_bytes())
                  for name in ("depth", "clique")}
        verify_rows = [dict({k: v for k, v in row.items() if k != "radius"}, edges=3,
                            maximum_depth=3, supplied_count=3,
                            depth_certificate=dict(boxes=1, leaves=1, max_level=0,
                                                   max_terminal_upper_bound=3))
                       for row in common]
        self.write_report("verify", dict(status="verified", manifest_sha256=manifest_hash,
                                         script_sha256={f"{k}.py": script_hashes[k]
                                                        for k in ("depth", "clique", "verify")},
                                         report_sha256=hashes, cases=verify_rows))
        robust_rows = [dict(row, edges=3, maximum_depth=3, supplied_count=3, expanded_depth_bound=3,
                            supplied_label_set_stable=True, graph_edges_identical=True,
                            expanded_depth_replay={"radius": "10000001/100000000"},
                            depth_witness_ids_sha256=labels_sha, supplied_ids_sha256=labels_sha,
                            edges_sha256=loc.digest(b"-2 5\n-2 7\n5 7\n"))
                       for row in common]
        self.write_report("robustness", dict(
            manifest_sha256=manifest_hash, delta="1/100000000", failed_margins=[],
            script_sha256=script_hashes["robustness"], depth_script_sha256=script_hashes["depth"],
            clique_script_sha256=script_hashes["clique"], depth_report_sha256=hashes["depth"],
            clique_report_sha256=hashes["clique"],
            label_hash_encoding="compact JSON array of labels in ascending order",
            edge_hash_encoding="ASCII 'smaller-label larger-label\\n', lexicographic numeric order",
            cases=robust_rows))
        self.expected = [dict(row, maximum_depth=3, edges=3, triangles=1, Q3_minus=1,
                              Q3=1, Q3_plus=1, leaves=1, total_leaf_records=3, max_size=3,
                              H=27, N_cubed=27, max_label_multiplicity=1,
                              leaves_containing_reported_joint_witness=1,
                              min_threshold_gap={"2r": "1/5", "4r": "2/5"},
                              ordered_tree_sha256=loc.digest(b"[[[[-2,5,7]]]]"))
                         for row in common]
        self.write_report("localization", dict(
            script_sha256=script_hashes["localization"], depth_script_sha256=script_hashes["depth"],
            depth_report_sha256=hashes["depth"], manifest_sha256=manifest_hash,
            delta="1/100000000", cases=self.expected))

    def write_report(self, name, document):
        (self.results / f"{name}.json").write_text(json.dumps(document), encoding="ascii")

    @contextmanager
    def change_report(self, name, edit):
        path = self.results / f"{name}.json"
        raw = path.read_bytes()
        doc = json.loads(raw)
        edit(doc)
        self.write_report(name, doc)
        try:
            yield loc.digest(path.read_bytes())
        finally:
            path.write_bytes(raw)

    def check(self):
        return loc.audit(self.inputs, self.scripts)

    def test_full_fixture_and_exact_decimal_votes(self):
        result = self.check()
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["cases"], self.expected)
        self.assertEqual(result["localization_sha256"],
                         loc.digest((self.results / "localization.json").read_bytes()))

    def test_vote_parser_keeps_nonreference_rows_and_rejects_repeated_labels(self):
        data = loc.decode(EXPORT)
        outside = {"source": [0, 0, 0], "target": [10, 0, 0]}
        data["proposals"].extend((dict(outside, id=12), dict(outside, id=16)))
        labels, points, scale, radius, supplied, refs = loc.geometry(data, loc.decode(META)[0])
        self.assertEqual(labels, [5, 7, -2, 12, 16])
        self.assertEqual(len(points), 5)
        self.assertEqual(loc.hits(points, labels, scale, supplied, (radius*scale,)), [refs])
        data["proposals"][-1]["id"] = 5
        with self.assertRaisesRegex(ValueError, "duplicate proposal label"):
            loc.geometry(data, loc.decode(META)[0])
        data["proposals"].pop()
        data["sets"][1]["indices"].append(7)
        with self.assertRaisesRegex(ValueError, "invalid reference labels"):
            loc.geometry(data, loc.decode(META)[0])

    def test_endpoint_and_gap_checks_are_independent_of_report_agreement(self):
        counts = loc.triple_counts
        windows = loc.window_counts

        def changed_triples(*args):
            values, stable, edges = counts(*args)
            return {**values, "Q3_minus": 0}, stable, edges

        def tight_gap(*args):
            values = windows(*args)
            values["min_threshold_gap"]["4r"] = str(2 * loc.DELTA)
            return values

        with patch.object(loc, "triple_counts", changed_triples):
            with self.assertRaisesRegex(ValueError, "family of coverable triples"):
                self.check()
        with patch.object(loc, "window_counts", tight_gap):
            with self.assertRaisesRegex(ValueError, "insufficient window gap for 4r"):
                self.check()

    def test_reject_all_localization_row_value_tampering(self):
        for field, value in self.expected[0].items():
            if field == "min_threshold_gap":
                changes = [{"2r": "1", "4r": value["4r"]}, {"2r": value["2r"], "4r": "1"}]
            elif type(value) is int:
                # Check both numeric differences and equal-valued wrong types.
                changes = [value+1, float(value)] + ([True] if value == 1 else [])
            else:
                changes = ["altered"]
            for wrong in changes:
                with self.subTest(field=field, wrong=wrong), self.change_report(
                    "localization", lambda d: d["cases"][0].update({field: wrong})
                ), self.assertRaisesRegex(ValueError, field):
                    self.check()

    def test_reject_reordered_missing_duplicate_and_extra_results(self):
        for edit in (lambda rows: rows.reverse(), lambda rows: rows.pop(),
                     lambda rows: rows.__setitem__(1, rows[0]), lambda rows: rows.append(rows[0])):
            with self.change_report("localization", lambda d: edit(d["cases"])):
                with self.assertRaisesRegex(ValueError, "case ids/order"):
                    self.check()
        with self.change_report("localization", lambda d: d["cases"][0].update(extra=0)):
            with self.assertRaisesRegex(ValueError, "unexpected or missing fields"):
                self.check()

    def test_reject_provenance_tampering(self):
        for field in ("script_sha256", "depth_script_sha256", "depth_report_sha256",
                      "manifest_sha256", "delta"):
            with self.subTest(field=field), self.change_report(
                "localization", lambda d: d.update({field: "altered"})
            ), self.assertRaisesRegex(ValueError, field):
                self.check()
        with self.change_report("depth", lambda d: d["cases"][0].update(maximum_depth=99)) as h:
            with self.change_report("localization", lambda d: d.update(depth_report_sha256=h)):
                with self.assertRaisesRegex(ValueError, "verify report bindings"):
                    self.check()
        with self.change_report("robustness", lambda d: d["cases"][0].update(edges_sha256="bad")):
            with self.assertRaisesRegex(ValueError, "edges_sha256"):
                self.check()
        producer = self.scripts / "localization.py"
        producer.write_bytes(producer.read_bytes()+b"\n")
        with self.assertRaisesRegex(ValueError, "script_sha256"):
            self.check()

    def test_reject_depth_witness_even_when_all_report_hashes_rebound(self):
        with self.change_report("depth", lambda d: d["cases"][0].update(
                witness_translation=["9", "9", "9"])) as h:
            with self.change_report("localization", lambda d: d.update(depth_report_sha256=h)):
                with self.change_report("verify", lambda d: d["report_sha256"].update(depth=h)):
                    with self.change_report("robustness", lambda d: d.update(depth_report_sha256=h)):
                        with self.assertRaisesRegex(ValueError, "joint witness"):
                            self.check()

    def test_reject_bad_inputs_and_pins(self):
        case = self.inputs / "first.json"
        case.write_bytes(EXPORT+b" ")
        with self.assertRaisesRegex(ValueError, "first.json input SHA-256"):
            self.check()
        case.write_bytes(EXPORT)
        extra = self.inputs / "extra.json"
        extra.write_bytes(EXPORT)
        with self.assertRaisesRegex(ValueError, "input export coverage"):
            self.check()
        extra.unlink()
        pins = self.pin_path.read_text(encoding="ascii")
        self.pin_path.write_text(pins + pins.splitlines()[0] + "\n", encoding="ascii")
        with self.assertRaisesRegex(ValueError, "invalid pin"):
            self.check()

    def test_reject_duplicate_keys_and_invalid_json_numbers(self):
        for raw in (b'{"n":1, "n":2}', b'{"value":NaN}', b'{"value":Infinity}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                loc.decode(raw)


if __name__ == "__main__":
    unittest.main()
