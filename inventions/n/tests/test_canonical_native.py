"""Compile canonical N source and run the resulting native executable."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]


class CanonicalNativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cc = shutil.which(os.environ.get("CC") or "cc")
        if cls.cc is None:
            raise unittest.SkipTest("A native C compiler is required.")

    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="n-native-test-")
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.source = self.directory / "input.n"
        self.binary = self.directory / "example"

    def compile(self, source, *options, cc=None):
        self.source.write_text(source, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(ROOT / "inventions/n/bin/n.py"), "native", str(self.source),
             "-o", str(self.binary), "--cc", cc or self.cc, *options],
            cwd=self.directory, capture_output=True, text=True, timeout=120,
        )

    def build(self, source, *options):
        result = self.compile(source, *options)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(os.access(self.binary, os.X_OK))
        self.source.unlink()

    def execute(self, *values):
        return subprocess.run(
            [str(self.binary), *values], cwd=self.directory,
            env={"PATH": "", "LC_ALL": "C"}, capture_output=True, text=True, timeout=10,
        )

    def result(self, *values, status=0):
        result = self.execute(*values)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def test_real_comparison_and_observation(self):
        self.build("A↑(x·τ) ≅ ε↑u\nA↓x\n", "--bind", "A=2")
        if platform.system() == "Darwin" and platform.machine() == "arm64":
            with self.binary.open("rb") as binary:
                magic, cpu, _, filetype = struct.unpack("<IIII", binary.read(16))
            self.assertEqual((magic, cpu, filetype), (0xFEEDFACF, 0x0100000C, 2))

        payload = self.result("x=2", f"u={math.log(4)}")
        self.assertEqual(payload["interpretation"], "real")
        scope, = payload["scopes"]
        comparison, observation = scope["statements"]
        self.assertEqual((scope["scope"], comparison["line"], observation["line"]), (1, 1, 2))
        self.assertTrue(comparison["matches"])
        self.assertAlmostEqual(comparison["residual"], 0)
        self.assertAlmostEqual(observation["value"], 0.25)

        comparison = self.result("x=2", "u=0", status=1)["scopes"][0]["statements"][0]
        self.assertFalse(comparison["matches"])
        self.assertAlmostEqual(comparison["residual"], math.log(4))
        override = self.execute("A=3", "x=2", "u=0")
        self.assertEqual(override.returncode, 2)
        self.assertIn("fixed assignment", override.stderr)

    def test_amount_scopes_keep_independent_unicode_symbols(self):
        source = "A↑τ ≅ A↑π A↑π\nA↑π\n\nA↑π\n"
        self.build(source, "--interpretation", "amount")
        first, second = self.result("1:π=1/2", "2:π=5/4")["scopes"]
        self.assertEqual(first, {"scope": 1, "statements": [
            {"line": 1, "residual": 0, "matches": True}, {"line": 2, "value": 0.5},
        ]})
        self.assertEqual(second, {"scope": 2, "statements": [{"line": 4, "value": 1.25}]})
        missing = self.execute("1:π=1/2")
        self.assertEqual(missing.returncode, 2)
        self.assertIn("Missing assignment: 2:π", missing.stderr)

        self.build(source, "--interpretation", "amount", "--scope", "2")
        self.assertEqual(self.result("π=5/4")["scopes"], [second])

    def test_circle_compares_endpoints_and_preserves_fractional_turns(self):
        source = "ε↑τ ≅ ε↓τ\nε↑x ε↑(t·τ)\n"
        self.build(source, "--interpretation", "circle")
        comparison, observation = self.result("x=9007199254740992", "t=1/4")["scopes"][0]["statements"]
        self.assertEqual(comparison, {"line": 1, "residual": 0, "matches": True})
        self.assertAlmostEqual(observation["value"]["real"], 0)
        self.assertAlmostEqual(observation["value"]["imaginary"], 1)

        self.build(source, "--interpretation", "amount")
        comparison = self.result("x=0", "t=1/4", status=1)["scopes"][0]["statements"][0]
        self.assertEqual(comparison, {"line": 1, "residual": 2, "matches": False})

    def test_comparison_retains_a_small_residual_after_large_terms_cancel(self):
        self.build("ε↑x ε↑y ≅ ε↑z\n")
        comparison = self.result("x=1e16", "y=1", "z=1e16", status=1)["scopes"][0]["statements"][0]
        self.assertEqual(comparison, {"line": 1, "residual": 1, "matches": False})

    def test_domain_checks_apply_at_runtime(self):
        self.build("P↑τ\nx↑τ\n", "--prime", "P")
        statements = self.result("P=7", "x=2")["scopes"][0]["statements"]
        self.assertAlmostEqual(statements[0]["value"], 7)
        for bad in (["P=9", "x=2"], ["P=7", "x=0"], ["P=7", "x=nan"]):
            with self.subTest(values=bad):
                result = self.execute(*bad)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertEqual(result.stdout, "")

    def test_failed_compile_keeps_existing_executable(self):
        self.build("ε↑τ\n")
        before = self.binary.read_bytes()
        for source, options, cc, message in [
            ("ε↑τ ≅\n", [], None, "N source rejected"),
            ("A↑τ ≅ ε↑τ\n", ["--interpretation", "amount"], None, "common base"),
            ("ε↑τ\n", [], str(self.directory / "missing-cc"), "C compiler not found"),
        ]:
            with self.subTest(source=source, options=options, cc=cc):
                result = self.compile(source, *options, cc=cc)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
                self.assertEqual(self.binary.read_bytes(), before)
        self.assertAlmostEqual(self.result()["scopes"][0]["statements"][0]["value"], math.e)


if __name__ == "__main__":
    unittest.main()
