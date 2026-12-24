"""Synthetic proofs and negative controls on read-only copies of archival records."""

from copy import deepcopy
import os
from pathlib import Path
import unittest
from unittest.mock import patch

from check_nearest import COUNTERS, Case, load_cases
from check_nearest_trials import input_pins, prepare
from check_profile_archive import (ARCHIVE, FLAGS, NEAREST_DIR, artifact_hashes,
                                   certify_profiles, check_profiles, check_provenance, check_trial,
                                   decode, make_table, read_variant)


ROOT = Path(os.environ.get("SPHERE_ROOT", Path(__file__).resolve().parents[2]))
NAME = "loop-closure"


class ProfileProofTests(unittest.TestCase):
    def test_matching_logs_still_need_geometric_coverage(self):
        case = Case((10, 20, 30), ((0, 0, 0), (5, 0, 0), (6, 0, 0)),
                    3, (0, 0, 0), 3)

        def row(count, x, support):
            return dict(count=count, support=support,
                        centre=dict(a=[str(x), "0", "0"], b=["0"]*3, q="0", d="1"))

        result = dict(seed_count=1, rows=3, wall_ns=0, cpu_ns=0, stats=dict.fromkeys(COUNTERS, 0),
                      frontier=[row(1, 0, []), row(2, 2, [20]), row(3, 3, [30])])
        modes = {mode: {"toy": result} for mode in FLAGS}
        self.assertEqual(certify_profiles({"toy": case}, modes)["toy"]["within_1r"], 3)
        result["frontier"].pop(1)
        with self.assertRaisesRegex(ValueError, "box witness improves quota 2"):
            certify_profiles({"toy": case}, modes)

    def test_exact_tie_at_twice_radius_does_not_exceed(self):
        # A tie and a just-outside case round to the same six-place distance.
        scale = radius = 10**7
        for extra in (0, 1):
            with self.subTest(extra=extra):
                point = (3*radius + extra, 0, 0)
                case = Case((10,), (point,), radius, (0, 0, 0), 1, scale)
                seed = dict(a=["0"]*3, b=["0"]*3, q="0", d="1")
                final = dict(seed, a=[str(2*radius + extra), "0", "0"])
                result = dict(seed_count=0, rows=1, wall_ns=0, cpu_ns=0,
                              stats=dict.fromkeys(COUNTERS, 0),
                              frontier=[dict(count=0, support=[], centre=seed),
                                        dict(count=1, support=[10], centre=final)])
                reports = certify_profiles({NAME: case}, {"whole": {NAME: result}})
                table = make_table(reports, binary_checked=False)
                summary = table["cases"][NAME]
                self.assertEqual(summary["min_distance_at_max_m"], "2.000000")
                self.assertIs(summary["minimum_at_max_exceeds_twice_radius"], bool(extra))
                self.assertEqual(summary["within_2r"], 1 - extra)
                self.assertEqual(table["totals"], dict(breakpoints=2, feasible_quotas_including_zero=2))


class ProfileArchiveTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        exports = os.environ.get("SPHERE_INPUTS")
        if not exports:
            raise unittest.SkipTest("SPHERE_INPUTS is unset; these archive tests require the pinned exports")
        cls.input_dir = Path(exports).resolve()
        nearest = ROOT / NEAREST_DIR
        archive = nearest / "results" / ARCHIVE
        cls.pins = input_pins(ROOT)
        cls.cases = load_cases(cls.input_dir, ROOT)
        cls.prepared = {name: prepare(case) for name, case in cls.cases.items()}
        cls.artifacts = artifact_hashes(nearest, None)
        cls.provenance = decode((archive / "provenance.json").read_bytes())
        cls.profiles = decode((archive / "profiles.json").read_bytes())
        cls.raw = {mode: (archive / f"{mode}.jsonl").read_bytes() for mode in FLAGS}
        cls.results = {mode: read_variant(raw, cls.cases, mode) for mode, raw in cls.raw.items()}

    def check_meta(self, provenance, **kwargs):
        check_provenance(provenance, self.prepared, self.pins,
                         kwargs.get("artifacts", self.artifacts))

    def check_one(self, meta=None, result=None, mode="union"):
        check_trial(meta if meta is not None else self.provenance["trials"][mode][NAME],
                    result if result is not None else self.results[mode][NAME],
                    mode, NAME, self.prepared[NAME])

    def test_installed_shape(self):
        self.check_meta(self.provenance)
        check_profiles(self.profiles, self.results, self.prepared)
        for mode in FLAGS:
            self.check_one(mode=mode)

    def test_mismatched_breakpoints(self):
        profiles = deepcopy(self.profiles)
        profiles["cases"][2]["frontier"].pop(1)
        with self.assertRaisesRegex(ValueError, r"profiles\.json.*frontier"):
            check_profiles(profiles, self.results, self.prepared)
        results = deepcopy(self.results)
        results["union"][NAME]["frontier"][1]["count"] += 1
        with self.assertRaisesRegex(ValueError, "whole/union frontier"):
            check_profiles(self.profiles, results, self.prepared)

    def test_wrong_variant_or_command(self):
        provenance = deepcopy(self.provenance)
        provenance["variant_order"].reverse()
        with self.assertRaisesRegex(ValueError, "variant_order"):
            self.check_meta(provenance)
        provenance["variant_order"].reverse()
        provenance["commands"]["union"].pop()
        with self.assertRaisesRegex(ValueError, "commands.union"):
            self.check_meta(provenance)
        with self.assertRaisesRegex(ValueError, "union/loop-closure.rows"):
            self.check_one(result=self.results["whole"][NAME])

    def test_omitted_case_and_witness_geometry(self):
        lines = self.raw["whole"].splitlines(keepends=True)
        with self.assertRaisesRegex(ValueError, "missing results.*loop-closure"):
            read_variant(b"".join(lines[:2] + lines[3:]), self.cases, "whole")
        result = deepcopy(self.results["union"][NAME])
        del result["frontier"][1]["centre"]
        with self.assertRaisesRegex(ValueError, r"frontier\[1\]: wrong fields"):
            self.check_one(result=result)

    def test_hash_and_output_length_mismatch(self):
        for key in ("source", "driver", "prepare_driver"):
            with self.subTest(key=key):
                provenance = deepcopy(self.provenance)
                provenance[key]["sha256"] = "0"*64
                with self.assertRaisesRegex(ValueError, rf"{key}\.sha256"):
                    self.check_meta(provenance)
        with self.assertRaisesRegex(ValueError, r"binary\.sha256"):
            self.check_meta(self.provenance, artifacts=dict(self.artifacts, binary="0"*64))
        for key, altered in (("bytes", 1), ("sha256", "0"*64), ("complete", False)):
            with self.subTest(key=key):
                trial = deepcopy(self.provenance["trials"]["union"][NAME])
                trial["stdout"][key] = altered
                with self.assertRaisesRegex(ValueError, rf"stdout\.{key}"):
                    self.check_one(meta=trial)

    def test_wrong_pinned_input_claim_or_bytes(self):
        provenance = deepcopy(self.provenance)
        provenance["cases"][NAME]["stdin_sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "stdin_sha256"):
            self.check_meta(provenance)
        provenance = deepcopy(self.provenance)
        provenance["inputs_sha256"][NAME + ".json"] = "0"*64
        with self.assertRaisesRegex(ValueError, "inputs_sha256"):
            self.check_meta(provenance)

        original_read = Path.read_bytes

        def altered_read(path):
            raw = original_read(path)
            return raw + b" " if path == self.input_dir / (NAME + ".json") else raw

        with patch.object(Path, "read_bytes", altered_read):
            with self.assertRaisesRegex(ValueError, r"loop-closure\.json input SHA-256"):
                load_cases(self.input_dir, ROOT)


if __name__ == "__main__":
    unittest.main()
