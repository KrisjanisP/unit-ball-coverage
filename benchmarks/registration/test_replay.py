"""Offline tests for the pinned registration replay CLI."""

import hashlib
import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import replay


DEPENDENCIES = {
    "depth": (),
    "clique": (),
    "verify": ("depth", "clique"),
    "robustness": ("depth", "clique"),
    "means": ("clique",),
    "check_means": ("clique", "means"),
    "refit": ("means",),
    "check_refit": ("means", "refit"),
    "localization": ("depth",),
}
STRICT_GAP = Fraction(1, 50_000_000)
TINY_GAP_STEP = Fraction(1, 10**30)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def label_hash(ids):
    return sha256(json.dumps(ids, separators=(",", ":")).encode())


class ReplayTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.here = root / "project" / "benchmarks" / "registration"
        self.here.mkdir(parents=True)
        self.inputs = root / "inputs"
        self.inputs.mkdir()
        self.enterContext(patch.object(replay, "HERE", self.here))
        self.network = self.enterContext(patch.object(
            replay, "urlopen", side_effect=AssertionError("unexpected network request")))
        self.cases = [f"case-{i}" for i in range(7)]
        self.files = {"manifest.json": json.dumps(
            [{"id": case, "voxelSize": 1.25} for case in self.cases]).encode()}
        self.files.update((f"{case}.json", b"{}\n") for case in self.cases)
        (self.here / "inputs.sha256").write_text("".join(
            f"{sha256(data)}  {name}\n"
            for name, data in self.files.items()), encoding="ascii")
        for name, data in self.files.items():
            (self.inputs / name).write_bytes(data)

    def assert_cli_failure(self, message, *flags):
        with redirect_stderr(io.StringIO()) as errors, self.assertRaises(SystemExit) as exc:
            replay.main([str(self.inputs), *flags])
        self.assertEqual(exc.exception.code, 1)
        self.assertIn(message, errors.getvalue())

    def test_hash_mismatch_precedes_parsing_and_fetch(self):
        (self.inputs / "manifest.json").write_bytes(b"not JSON")
        (self.inputs / "case-0.json").unlink()
        self.assert_cli_failure("manifest.json: SHA256 mismatch", "--fetch")
        self.network.assert_not_called()
        self.assertEqual((self.inputs / "manifest.json").read_bytes(), b"not JSON")

    def test_missing_files_do_not_trigger_network_by_default(self):
        for name in ("manifest.json", "case-0.json"):
            (self.inputs / name).unlink()
        self.assert_cli_failure("manifest.json, case-0.json")
        self.network.assert_not_called()

    def test_fetch_only_missing_files(self):
        names = ("manifest.json", "case-0.json")
        for name in names:
            (self.inputs / name).unlink()
        self.network.side_effect = [io.BytesIO(self.files[name]) for name in names]
        replay.validate_inputs(self.inputs, fetch=True)
        self.assertEqual([call.args[0] for call in self.network.call_args_list], [
            f"{replay.DATA_URL}/manifest.json", f"{replay.DATA_URL}/case-0/study.json"])
        self.assertEqual({p.name: p.read_bytes() for p in self.inputs.iterdir()}, self.files)

    def test_bad_download_is_never_saved(self):
        missing = self.inputs / "case-0.json"
        missing.unlink()
        self.network.side_effect = None
        self.network.return_value = io.BytesIO(b"wrong bytes")
        self.assert_cli_failure("case-0.json: SHA256 mismatch", "--fetch")
        self.assertFalse(missing.exists())

    def fake_rows(self):
        rows = {stage: [] for stage in DEPENDENCIES}
        for i, case in enumerate(self.cases):
            common = dict(id=case, data_sha256=sha256(self.files[f"{case}.json"]), n=8 + i)
            radius, size, edges = "5/4", 5, 14
            supplied, witness = [0], [1, 2, 3, 4]
            counts = dict(supplied_count=1, maximum_depth=4)
            selected, other = [0, 1, 2, 3, 4], [0, 1, 2, 3, 5]
            third, fourth = [0, 1, 2, 3, 6], [0, 1, 2, 3, 7]
            selected_hits = [0, 1, 6, 7]
            translation = ["1", "1/2", "1/3"]
            rows["depth"].append(dict(common, **counts, radius=radius, reference_ids_match=True,
                                      supplied_covered_ids=supplied, witness_covered_ids=witness))
            rows["clique"].append(dict(common, radius=radius, edges=edges, clique_size=size,
                                       ids=selected, mean_translation=translation, mean_count=4))
            rows["verify"].append(dict(common, **counts, edges=edges, clique_size=size, mean_count=4))
            rows["robustness"].append(dict(
                common, **counts, radius=radius, edges=edges, clique_size=size,
                expanded_depth_bound=4, graph_edges_identical=True,
                supplied_label_set_stable=True, clique_mean_label_set_stable=True,
                supplied_ids_sha256=label_hash(supplied), depth_witness_ids_sha256=label_hash(witness),
                clique_mean_count=4, clique_mean_ids_sha256=label_hash(selected_hits)))
            metadata = dict(common, radius=radius, clique_size=size, number_of_maxima=4)
            summary = dict(metadata, min_mean_count=2, max_mean_count=4, histogram=[[2, 3], [4, 1]])
            rows["means"].append(dict(summary, maxima=[
                dict(ids=selected, mean_translation=translation, covered_ids=selected_hits),
                dict(ids=other, mean_translation=translation, covered_ids=[0, 3]),
                dict(ids=third, mean_translation=translation, covered_ids=[0, 3]),
                dict(ids=fourth, mean_translation=translation, covered_ids=[0, 3]),
            ]))
            rows["check_means"].append(summary)
            rows["refit"].append(dict(metadata, maxima=[
                # The primary count improves from 2 to 3, while the total drops from 4 to 3.
                dict(ids=selected, covered_ids=[0, 1, 2], clique_count=3, total_count=3),
                dict(ids=other, covered_ids=[0, 1, 2, 3], clique_count=4, total_count=4),
                dict(ids=third, covered_ids=[0, 1, 7], clique_count=2, total_count=3),
                dict(ids=fourth, covered_ids=[0, 1, 2], clique_count=3, total_count=3),
            ]))
            rows["check_refit"].append(dict(
                metadata, min_refit_count=3, max_refit_count=4,
                histogram=[[2, 3, 1], [3, 3, 2], [4, 4, 1]]))
            n = common["n"]
            # The first two leaves contain the depth witness; every other leaf is a singleton.
            rows["localization"].append(dict(
                common, radius=radius, maximum_depth=counts["maximum_depth"], edges=edges,
                triangles=11, Q3_minus=4, Q3=4, Q3_plus=4, leaves=n-4, total_leaf_records=n+4,
                max_size=6, H=6**3 + 4**3 + (n-6), N_cubed=n**3, max_label_multiplicity=2,
                leaves_containing_reported_joint_witness=2,
                min_threshold_gap={"2r": str(STRICT_GAP + TINY_GAP_STEP), "4r": "1/5"},
                ordered_tree_sha256=sha256(b"leaf tree")))
        return rows

    def install_stages(self, rows, mutate_header=None):
        self.results = self.here / "results"
        self.results.mkdir(exist_ok=True)
        planned = self.here / "planned"
        planned.mkdir(exist_ok=True)
        self.stage_log = self.here / "stages.log"
        self.stage_log.unlink(missing_ok=True)
        scripts = {}
        for stage, dependencies in DEPENDENCIES.items():
            script = (
                "from pathlib import Path\n"
                "import sys\n"
                "def check(condition):\n"
                "    if not condition: raise SystemExit('unexpected replay arguments or input')\n"
                f"check(Path.cwd() == Path({str(self.here)!r}))\n"
                f"with Path('stages.log').open('a') as log:\n    print({stage!r}, file=log)\n"
                f"check(Path(sys.argv[1]) == Path({str(self.inputs)!r}))\n"
                f"for arg, dependency in zip(sys.argv[2:], {dependencies!r}, strict=True):\n"
                "    path = Path(arg)\n"
                "    check(path.name == f'{dependency}.json')\n"
                "    check(path.is_absolute() and not path.is_relative_to(Path.cwd()))\n"
                "    check(path.read_bytes() == (Path('planned') / path.name).read_bytes())\n"
                f"sys.stdout.buffer.write(Path('planned/{stage}.json').read_bytes())\n"
            )
            scripts[stage] = sha256(script.encode())
            (self.here / f"{stage}.py").write_bytes(script.encode())

        hashes = {}
        for stage in DEPENDENCIES:
            if stage == "clique":
                report = rows[stage]
            else:
                report = dict(cases=rows[stage], script_sha256=scripts[stage],
                              manifest_sha256=sha256(self.files["manifest.json"]))
            if stage in ("verify", "check_means"):
                names = ("verify", "depth", "clique") if stage == "verify" else (
                    "check_means", "verify", "means", "clique")
                report["script_sha256"] = {f"{name}.py": scripts[name] for name in names}
                report["report_sha256"] = {name: hashes[name] for name in DEPENDENCIES[stage]}
                report["status"] = "verified"
            if stage in ("robustness", "means", "check_means", "refit", "check_refit", "localization"):
                report["delta"] = "1/100000000"
            if stage == "robustness":
                report.update(depth_script_sha256=scripts["depth"], clique_script_sha256=scripts["clique"],
                              depth_report_sha256=hashes["depth"], clique_report_sha256=hashes["clique"],
                              failed_margins=[], orthogonality_frobenius_strict_limit="1/10000000000000",
                              polar_vote_displacement_strict_limit="1/100000000000",
                              source_norm_strict_limit=100)
            if stage == "means":
                report.update(clique_script_sha256=scripts["clique"], clique_report_sha256=hashes["clique"])
            if stage == "refit":
                report.update(depth_script_sha256=scripts["depth"], means_report_sha256=hashes["means"])
            if stage == "check_refit":
                report.update(verify_script_sha256=scripts["verify"], means_report_sha256=hashes["means"],
                              report_sha256=hashes["refit"], status="verified")
            if stage == "localization":
                report.update(depth_script_sha256=scripts["depth"], depth_report_sha256=hashes["depth"])
            if mutate_header and stage == mutate_header[0]:
                report[mutate_header[1]] = mutate_header[2]
            data = (json.dumps(report) + "\n").encode()
            (planned / f"{stage}.json").write_bytes(data)
            (self.results / f"{stage}.json").write_bytes(data)
            hashes[stage] = sha256(data)

    def test_cli_replays_in_order_and_prints_combined_table(self):
        self.install_stages(self.fake_rows())
        with redirect_stdout(io.StringIO()) as output:
            replay.main([str(self.inputs)])
        *table, totals = output.getvalue().splitlines()
        self.assertEqual([line.split() for line in table], [
            ["case", "n", "r", "reference", "mean", "total", "refit", "total",
             "joint", "depth", "clique", "size", "losses"],
            *([case, str(i + 8), "5/4", "1", "2-4", "3-4", "4", "5", "3/4"]
              for i, case in enumerate(self.cases)),
        ])
        self.assertEqual(totals, "Totals: 28 maximum cliques; mean-optimal hits 7/28; "
                         "refit losses 21/28; 77 proposals")
        self.assertEqual(self.stage_log.read_text().splitlines(), list(DEPENDENCIES))
        self.network.assert_not_called()

    def test_cli_rejects_byte_drift_at_each_stage(self):
        for i, stage in enumerate(DEPENDENCIES):
            with self.subTest(stage=stage):
                self.install_stages(self.fake_rows())
                frozen = self.results / f"{stage}.json"
                frozen.write_bytes(frozen.read_bytes() + b"\n")
                self.assert_cli_failure(f"{stage} report drift")
                self.assertEqual(self.stage_log.read_text().splitlines(), list(DEPENDENCIES)[:i + 1])

    def test_cli_rejects_bad_bindings_even_when_bytes_match(self):
        bad_hash = "0" * 64
        for stage, field, changed in (
            ("depth", "script_sha256", bad_hash),
            ("verify", "report_sha256", {"depth": bad_hash, "clique": bad_hash}),
            ("robustness", "depth_report_sha256", bad_hash),
            ("robustness", "failed_margins", ["case-0"]),
            ("robustness", "orthogonality_frobenius_strict_limit", "1/1000000000000"),
            ("robustness", "polar_vote_displacement_strict_limit", "1/10000000000"),
            ("robustness", "source_norm_strict_limit", 101),
            ("means", "clique_report_sha256", bad_hash),
            ("check_means", "status", "unverified"),
            ("refit", "means_report_sha256", bad_hash),
            ("refit", "depth_script_sha256", bad_hash),
            ("check_refit", "manifest_sha256", bad_hash),
            ("check_refit", "verify_script_sha256", bad_hash),
            ("check_refit", "means_report_sha256", bad_hash),
            ("check_refit", "report_sha256", bad_hash),
            ("check_refit", "status", True),
            ("check_refit", "delta", "1/10000000"),
            ("localization", "script_sha256", bad_hash),
            ("localization", "depth_script_sha256", bad_hash),
            ("localization", "depth_report_sha256", bad_hash),
            ("localization", "manifest_sha256", bad_hash),
            ("localization", "delta", 1e-8),
        ):
            with self.subTest(stage=stage, field=field):
                self.install_stages(self.fake_rows(), (stage, field, changed))
                self.assert_cli_failure(f"{stage}: {field} mismatch")
                self.assertEqual(self.stage_log.read_text().splitlines(),
                                 list(DEPENDENCIES)[:list(DEPENDENCIES).index(stage) + 1])

    def test_cli_rejects_inconsistent_refit_summary_even_when_bytes_match(self):
        rows = self.fake_rows()
        rows["check_refit"][0]["histogram"][0][-1] = True
        self.install_stages(rows)
        self.assert_cli_failure("case-0: check_refit histogram inconsistent")

    def test_cli_rejects_bad_localization_data_pin_even_when_bytes_match(self):
        rows = self.fake_rows()
        rows["localization"][0]["data_sha256"] = "0" * 64
        self.install_stages(rows)
        self.assert_cli_failure("case-0: localization data_sha256 mismatch")

    def assert_row_mutation(self, stage, field, changed, message):
        rows = self.fake_rows()
        row = rows[stage][0]
        for key in field[:-1]:
            row = row[key]
        row[field[-1]] = changed
        pins, manifest = replay.validate_inputs(self.inputs, fetch=False)
        with self.assertRaisesRegex(ValueError, f"case-0: {message}"):
            replay.combine_rows(manifest, pins, rows)

    def test_rejects_inconsistent_metadata_counts_and_histograms(self):
        for stage, field, changed, message in (
            ("check_means", "data_sha256", "0" * 64, "data_sha256 mismatch"),
            ("refit", "n", 9, "n mismatch"),
            ("check_refit", "radius", "1", "radius mismatch"),
            ("check_refit", "clique_size", 4, "clique_size mismatch"),
            ("verify", "maximum_depth", 3, "maximum_depth mismatch"),
            ("depth", "supplied_count", True, "supplied_count mismatch"),
            ("robustness", "clique_mean_count", 1, "clique_mean_count mismatch"),
            ("robustness", "expanded_depth_bound", 3, "expanded_depth_bound mismatch"),
            ("check_means", "number_of_maxima", 3, "number_of_maxima inconsistent"),
            ("check_means", "min_mean_count", 1, "min_mean_count inconsistent"),
            ("check_means", "max_mean_count", 2, "max_mean_count inconsistent"),
            ("check_means", "histogram", [[2, 2], [4, 2]], "histogram inconsistent"),
            ("means", "histogram", [[2, 3], [3, 1]], "histogram inconsistent"),
            ("refit", "number_of_maxima", 3, "number_of_maxima inconsistent"),
            ("check_refit", "number_of_maxima", 3, "number_of_maxima inconsistent"),
            ("check_refit", "min_refit_count", 2, "min_refit_count inconsistent"),
            ("check_refit", "max_refit_count", 3, "max_refit_count inconsistent"),
            ("check_refit", "histogram", [[1, 3, 1], [3, 3, 2], [4, 4, 1]], "histogram inconsistent"),
            # Swapping the frequencies at total 3 preserves the histogram of totals alone.
            ("check_refit", "histogram", [[2, 3, 2], [3, 3, 1], [4, 4, 1]], "histogram inconsistent"),
            ("check_refit", "histogram", [[3, 3, 2], [2, 3, 1], [4, 4, 1]], "histogram inconsistent"),
        ):
            with self.subTest(stage=stage, field=field):
                self.assert_row_mutation(stage, (field,), changed, f"{stage} {message}")

    def test_combines_localization_statistics_under_their_own_key(self):
        pins, manifest = replay.validate_inputs(self.inputs, fetch=False)
        rows = self.fake_rows()
        combined = replay.combine_rows(manifest, pins, rows)
        for row, local in zip(combined, rows["localization"], strict=True):
            keys = ("triangles", "Q3_minus", "Q3", "Q3_plus", "leaves", "total_leaf_records",
                    "max_size", "H", "N_cubed", "max_label_multiplicity",
                    "leaves_containing_reported_joint_witness", "min_threshold_gap",
                    "ordered_tree_sha256")
            self.assertEqual(row["localization"], {key: local[key] for key in keys})
            self.assertNotIn("Q3", row)
            self.assertEqual(row["clique_size"], 5)

    def test_rejects_localization_metadata_and_count_mutations(self):
        for field, changed, message in (
            ("data_sha256", "0" * 64, "data_sha256 mismatch"),
            ("radius", "1", "radius mismatch"),
            ("n", 8.0, "n mismatch"),
            ("maximum_depth", 3, "maximum_depth mismatch"),
            ("edges", 14.0, "edges mismatch"),
            ("N_cubed", 512.0, "N_cubed mismatch"),
            ("N_cubed", 511, "N_cubed mismatch"),
            ("Q3", True, "Q3: expected an integer"),
            ("Q3_minus", 3, "inconsistent Q3"),
            ("Q3_plus", 5, "inconsistent Q3"),
            ("triangles", 3, "inconsistent Q3"),
            ("triangles", 57, "inconsistent Q3"),
            ("max_label_multiplicity", 0, "inconsistent max_label_multiplicity"),
            ("max_label_multiplicity", 9, "inconsistent max_label_multiplicity"),
            ("total_leaf_records", 7, "inconsistent total_leaf_records"),
            ("total_leaf_records", 11, "inconsistent total_leaf_records"),
            ("total_leaf_records", 17, "inconsistent total_leaf_records"),
            ("leaves", 4.0, "leaves: expected an integer"),
            ("leaves", 6, "inconsistent total_leaf_records or leaves"),
            ("max_size", 3, "inconsistent max_size"),
            ("max_size", 9, "inconsistent max_size"),
            ("H", True, "H: expected an integer"),
            ("H", 281, "inconsistent H"),
            ("H", 433, "inconsistent H"),
            ("leaves_containing_reported_joint_witness", 0,
             "inconsistent leaves_containing_reported_joint_witness"),
            ("leaves_containing_reported_joint_witness", 3,
             "inconsistent leaves_containing_reported_joint_witness"),
            ("ordered_tree_sha256", False, "ordered_tree_sha256: expected a SHA256 digest"),
        ):
            with self.subTest(field=field, changed=changed):
                self.assert_row_mutation("localization", (field,), changed, f"localization {message}")

    def test_rejects_equal_localization_triple_counts_below_witness_bound(self):
        pins, manifest = replay.validate_inputs(self.inputs, fetch=False)
        rows = self.fake_rows()
        rows["localization"][0].update(Q3_minus=3, Q3=3, Q3_plus=3)
        with self.assertRaisesRegex(ValueError, "case-0: localization inconsistent Q3"):
            replay.combine_rows(manifest, pins, rows)

    def test_rejects_invalid_or_nonstrict_localization_gaps(self):
        self.assert_row_mutation("localization", ("min_threshold_gap",), {"2r": "1"},
                                 "localization min_threshold_gap: expected 2r and 4r")
        for threshold in ("2r", "4r"):
            for gap, message in (
                (str(STRICT_GAP), "must be strictly greater than 2delta"),
                (str(STRICT_GAP - TINY_GAP_STEP), "must be strictly greater than 2delta"),
                (0.2, "expected a rational string"),
                (None, "expected a rational string"),
                ("1/0", "expected a rational string"),
            ):
                with self.subTest(threshold=threshold, gap=gap):
                    self.assert_row_mutation("localization", ("min_threshold_gap", threshold), gap,
                                             f"localization min_threshold_gap {threshold}: {message}")

    def test_rejects_reordered_case_ids_for_any_report(self):
        pins, manifest = replay.validate_inputs(self.inputs, fetch=False)
        for stage in DEPENDENCIES:
            with self.subTest(stage=stage):
                rows = self.fake_rows()
                rows[stage].reverse()
                with self.assertRaisesRegex(ValueError, f"{stage}: case IDs or order do not match"):
                    replay.combine_rows(manifest, pins, rows)

    def test_rejects_bad_or_inconsistent_labels(self):
        for stage, field, changed, message in (
            ("depth", ("supplied_covered_ids",), [True], "depth supplied_covered_ids"),
            ("depth", ("supplied_covered_ids",), [1], "robustness supplied_ids_sha256 mismatch"),
            ("depth", ("witness_covered_ids",), [0, 2, 3, 4], "robustness depth_witness_ids_sha256 mismatch"),
            ("means", ("maxima", 0, "covered_ids"), [0, 2, 6, 7],
             "maximum 1 selected mean label hash"),
            ("means", ("maxima", 0, "mean_translation"), ["0", "0", "0"],
             "maximum 1 selected mean mean_translation mismatch"),
            ("refit", ("maxima", 0, "ids"), [0, 1, 2, 3, 5], "maximum 1 refit ids mismatch"),
            ("refit", ("maxima", 0, "covered_ids"), [0, 1, 1], "maximum 1 refit covered_ids"),
            ("refit", ("maxima", 0, "covered_ids"), [0, 1, 8], "maximum 1 refit covered_ids"),
            ("refit", ("maxima", 0, "covered_ids"), [0, 1, 6], "maximum 1 refit clique_count mismatch"),
            ("refit", ("maxima", 0, "total_count"), 4, "maximum 1 refit total_count mismatch"),
        ):
            with self.subTest(stage=stage, field=field, changed=changed):
                self.assert_row_mutation(stage, field, changed, message)

    def test_rejects_refit_worse_than_its_mean_or_above_joint_depth(self):
        self.assert_row_mutation("refit", ("maxima", 0),
                                 dict(ids=[0, 1, 2, 3, 4], covered_ids=[0, 1, 6],
                                      clique_count=2, total_count=3),
                                 "maximum 1 refit is lexicographically worse than its mean")
        self.assert_row_mutation("refit", ("maxima", 0),
                                 dict(ids=[0, 1, 2, 3, 4], covered_ids=[0, 1, 2, 3, 4],
                                      clique_count=5, total_count=5),
                                 "maximum 1 total count exceeds joint depth")

    def test_refit_requires_a_result_for_each_mean_maximum_in_same_order(self):
        rows = self.fake_rows()
        fitted = rows["refit"][0]["maxima"]
        self.assert_row_mutation("refit", ("maxima",), fitted[1:],
                                 "missing or mismatched mean and refit maxima")
        self.assert_row_mutation("refit", ("maxima",), fitted[::-1],
                                 "maximum 1 refit ids mismatch")


if __name__ == "__main__":
    unittest.main()
