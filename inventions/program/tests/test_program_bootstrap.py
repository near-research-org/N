"""Compile N's compiler with the seed and with two native generations."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from inventions.n.canonical.compiler import CompilerUnavailable, compile_file, find_bend
from inventions.n.canonical.native import build_native
from inventions.program.seed import DIRECTORY, compile_ir, emit_program


ROOT = Path(__file__).resolve().parents[3]


class NativeBootstrapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not shutil.which(os.environ.get("CC") or "cc"):
            raise unittest.SkipTest("The bootstrap requires a C compiler.")
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        cls.source = DIRECTORY / "compiler.n"
        cls.stage1 = cls.root / "n-stage1"
        cls.stage2 = cls.root / "n-stage2"
        cls.seed = emit_program(cls.source)
        build_native(cls.seed, cls.stage1, include=DIRECTORY)
        cls.native = cls.compile_without_path(cls.stage1, cls.source)
        build_native(cls.native, cls.stage2, include=DIRECTORY)

    @classmethod
    def compile_without_path(cls, compiler, source, *, mode=(), options=()):
        with tempfile.TemporaryDirectory(dir=cls.root) as scratch:
            target = Path(scratch) / "output"
            subprocess.run([str(compiler), *mode, str(source), str(target), *options],
                           cwd=scratch, env={"PATH": ""}, check=True, timeout=15)
            return target.read_text(encoding="utf-8")

    def test_compiler_reaches_a_byte_identical_fixed_point(self):
        result = self.compile_without_path(self.stage2, self.source)
        self.assertEqual(self.seed, self.native)
        self.assertEqual(self.native, result)

    def test_stage2_compiles_relations_to_executable_code(self):
        source = self.root / "half.n"
        artifact = self.root / "half"
        source.write_text("ε↑τ ≅ ε↑π ε↑π\nε↑(π·τ)\n", encoding="utf-8")
        seed = emit_program(source, options=["amount", "--bind", "π=1/2"])
        native = self.compile_without_path(self.stage2, source, mode=["--native"],
                                           options=["amount", "--bind", "π=1/2"])
        self.assertEqual(seed, native)
        build_native(native, artifact, include=ROOT / "inventions/n/canonical")
        result = subprocess.run([str(artifact)], cwd=self.root, env={"PATH": ""}, text=True,
                                capture_output=True, check=True, timeout=10)
        self.assertEqual(json.loads(result.stdout)["scopes"][0]["statements"], [
            {"line": 1, "residual": 0, "matches": True}, {"line": 2, "value": 0.5},
        ])

    def test_native_ir_matches_bend_on_the_published_corpus(self):
        try:
            find_bend()
        except CompilerUnavailable as exc:
            self.skipTest(str(exc))
        specification = ROOT / "inventions/n/EXAMPLES.md"
        examples = re.findall(r"```text\n(.*?)\n```", specification.read_text(encoding="utf-8"), re.S)
        self.assertGreaterEqual(len(examples), 32)
        source = self.root / "published.n"
        source.write_text("\n\n".join(examples) + "\n", encoding="utf-8")
        expected = compile_file(source)
        self.assertEqual(compile_ir(source), expected)
        self.assertEqual(json.loads(self.compile_without_path(self.stage2, source, mode=["--ir"])),
                         expected)

    def test_built_compiler_can_supply_the_lean_frontend(self):
        source = self.root / "lean.n"
        source.write_text("ε↑τ ≅ ε↑h ε↑h\n", encoding="utf-8")
        result = subprocess.run([sys.executable, str(ROOT / "inventions/n/bin/n.py"), "lean", str(source),
                                 "--compiler", str(self.stage2)], capture_output=True, text=True,
                                timeout=20)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Scope1.Consistent", result.stdout)
        self.assertIn("theorem Scope1.amounts", result.stdout)

    def test_bad_n_program_fails_without_touching_output(self):
        source = self.root / "bad.n"
        target = self.root / "untouched"
        target.write_text("keep")
        source.write_text('(program (fn main int ((tree args)) (return "-1")))', encoding="utf-8")
        result = subprocess.run([sys.executable, str(ROOT / "inventions/n/bin/n.py"), "program", str(source),
                                 "--compiler", str(self.stage2), "-o", str(target)],
                                capture_output=True, text=True, timeout=20)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(target.read_text(), "keep")


if __name__ == "__main__":
    unittest.main()
