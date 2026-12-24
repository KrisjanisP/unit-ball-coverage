"""Isolated subprocess tests; no registration data or nearest binary."""

import argparse
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import run_profiles as profiles


MOCK = """\
import json
import os
import sys
from time import time_ns

n, radius, s, y, z = map(int, sys.stdin.readline().split())
assert (n, radius, y, z) == (2, 1, 0, 0)
labels = [int(sys.stdin.readline().split()[0]) for _ in range(n)]
assert sys.stdin.read() == ""
assert sys.argv[1:] in [["--profile"], ["--profile", "--union"]]
assert os.sched_getaffinity(0) == {CPU}
union = "--union" in sys.argv
seed = {"d": "1", "a": [str(s), "0", "0"], "b": ["0", "0", "0"], "q": "0"}
seed_count = int(s == 6)
frontier = [{"count": seed_count, "support": [], "centre": seed}]
if seed_count == 0:
    witness = {**seed, "a": [str(s + 1 + int(MISMATCH and union and s == 0)), "0", "0"]}
    frontier.append({"count": 1, "support": labels[:1], "centre": witness})
stats = dict(anchors=n-int(union), pairs=0, triples=0, normal_rejected=0, scored=1, updates=1)
print(json.dumps(dict(seed_count=seed_count, rows=n-int(union), frontier=frontier,
                      stats=stats, wall_ns=time_ns(), cpu_ns=0)))
"""


class DriverTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(temp.cleanup)
        self.tmp = Path(temp.name)
        self.cpu = min(os.sched_getaffinity(0))
        self.source = self.tmp / "nearest.cpp"
        self.source.write_text("// mock only\n")
        self.binary = self.tmp / "mock_nearest"
        points = ((11, 0, 0, 0), (12, 0, 0, 0))
        self.cases = {}
        for i in range(7):
            payload = f"2 1 {i} 0 0\n11 0 0 0\n12 0 0 0\n".encode("ascii")
            seed_ids = frozenset({11} if i == 6 else ())
            self.cases[f"case{i}"] = profiles.bench.Case(
                32, points, 1, (i, 0, 0), seed_ids, 1, frozenset({11}), payload)

    def mock_binary(self, body):
        self.binary.write_text(f"#!{sys.executable}\n{body}", encoding="utf-8")
        self.binary.chmod(0o700)

    def run_mock(self, out, *, mismatch=False):
        self.mock_binary(MOCK.replace("{CPU}", repr({self.cpu})).replace("MISMATCH", str(mismatch)))
        args = [str(self.tmp), "--root", str(self.tmp), "--source", str(self.source),
                "--binary", str(self.binary), "--output-dir", str(out), "--cpu", str(self.cpu)]
        pins = {"manifest.json": "mock"}
        with patch.object(profiles.bench, "prepare", return_value=(pins, self.cases)) as prepare:
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                code = profiles.main(args)
            prepare.assert_called_once_with(self.tmp / "benchmarks/registration", self.tmp, None)
        return code

    def test_runs_and_reproduces_without_times(self):
        out = self.tmp / "pilot"
        self.assertEqual(self.run_mock(out), 0)
        provenance = json.loads((out / "provenance.json").read_text())
        self.assertEqual(provenance["status"], "verified")
        self.assertEqual(provenance["child_affinity"], [self.cpu])
        for mode, flags in profiles.FLAGS.items():
            lines = (out / f"{mode}.jsonl").read_text().splitlines()
            self.assertEqual(len(lines), 7)
            self.assertEqual(provenance["flags"][mode], flags)
            for id, line in zip(self.cases, lines):
                row = json.loads(line)
                self.assertEqual(row.keys(), {"id", "result"})
                self.assertEqual(row["id"], id)
                raw = (json.dumps(row["result"]) + "\n").encode()
                captured = provenance["trials"][mode][id]["stdout"]
                self.assertEqual(captured, {"bytes": len(raw), "complete": True,
                                            "sha256": sha256(raw).hexdigest()})
        artifact = (out / "profiles.json").read_bytes()
        self.assertNotIn(b"_ns", artifact)
        self.assertEqual(json.loads(artifact)["cases"][0]["frontier"][0]["count"], 0)
        second = self.tmp / "repeat"
        self.assertEqual(self.run_mock(second), 0)
        self.assertEqual((second / "profiles.json").read_bytes(), artifact)
        self.assertNotEqual((out / "whole.jsonl").read_bytes(), (second / "whole.jsonl").read_bytes())
        with self.assertRaises(SystemExit) as exc:
            self.run_mock(out)
        self.assertEqual(exc.exception.code, 1)
        self.assertEqual((out / "profiles.json").read_bytes(), artifact)

    def test_frontier_mismatch_is_failed_but_logged(self):
        out = self.tmp / "mismatch"
        self.assertEqual(self.run_mock(out, mismatch=True), 1)
        self.assertFalse((out / "profiles.json").exists())
        self.assertEqual(len((out / "whole.jsonl").read_text().splitlines()), 7)
        self.assertEqual(len((out / "union.jsonl").read_text().splitlines()), 7)
        provenance = json.loads((out / "provenance.json").read_text())
        self.assertEqual(provenance["status"], "failed")
        self.assertEqual(provenance["frontier_comparisons"]["case0"], "mismatch")

    def test_seed_rows_terminal_and_strict_increases(self):
        case = self.cases["case0"]
        self.mock_binary(MOCK.replace("{CPU}", repr(os.sched_getaffinity(0)))
                         .replace("MISMATCH", "False"))
        args = argparse.Namespace(root=self.tmp, timeout=1)
        obj, meta = profiles.attempt([str(self.binary), "--profile"], case, "whole", args)
        self.assertEqual(meta["status"], "ok")
        obj["seed_count"] = 1
        obj["rows"] = 1
        obj["frontier"][-1]["count"] = 0
        errors = profiles.validate(obj, case, "whole")
        self.assertEqual(len(errors), 4)
        obj["seed_count"] = True
        with self.assertRaisesRegex(ValueError, "bad counts or times"):
            profiles.parse_result(json.dumps(obj).encode())
        with self.assertRaisesRegex(ValueError, "one stdout line"):
            profiles.parse_result(b"{}\n{}\n")

    def test_capture_is_bounded_and_timeout_is_recorded(self):
        case = self.cases["case0"]
        args = argparse.Namespace(root=self.tmp, timeout=1)
        self.mock_binary("import os\nwhile True: os.write(1, b'x' * 4096)\n")
        with patch.object(profiles, "STREAM_LIMIT", 8192):
            result, meta = profiles.attempt([str(self.binary)], case, "whole", args)
        self.assertIsNone(result)
        self.assertEqual(meta["status"], "output_limit")
        observed = meta["stdout"]
        self.assertFalse(observed["complete"])
        self.assertLessEqual(observed["bytes"], 8192 + profiles.CHUNK)
        self.assertEqual(observed["sha256"], sha256(b"x" * observed["bytes"]).hexdigest())
        self.mock_binary("from time import sleep\nsleep(10)\n")
        args.timeout = 0.1
        result, meta = profiles.attempt([str(self.binary)], case, "whole", args)
        self.assertIsNone(result)
        self.assertEqual(meta["status"], "timeout")
        self.assertEqual(meta["stdout"]["bytes"], 0)


if __name__ == "__main__":
    unittest.main()
