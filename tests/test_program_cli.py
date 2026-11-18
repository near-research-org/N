"""Exercise the standalone native N command and its binary program inputs."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

from src.program.seed import OBJECT_HEADER, compiler_source, emit_arm64
from src.program.standalone import build_cli


ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(
    sys.platform == "darwin" and platform.machine() == "arm64" and shutil.which(os.environ.get("CC") or "cc"),
    "requires an Apple Silicon Mac with its system assembler and linker",
)
class StandaloneCLITests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.executable = Path(directory.name) / "N"
        build_cli(cls.executable, cc=None)

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.blob = self.root / "hello.n"

    def cli(self, *args, input=None, check=True):
        return subprocess.run(
            [str(self.executable), *map(str, args)], cwd=self.root, input=input,
            text=True, capture_output=True, check=check, timeout=30,
        )

    def pack_hello(self):
        self.cli("pack", "-", "-o", self.blob, input='(program (fn main int ((tree args)) (return (print "hello"))))')
        return json.loads(self.cli("inspect", self.blob).stdout)

    def test_portable_object_can_be_edited_compiled_and_run(self):
        obj = self.pack_hello()
        encoded = self.blob.read_bytes()
        self.assertTrue(encoded.startswith(OBJECT_HEADER))
        self.assertEqual(obj["kind"], "program")
        self.assertEqual(obj["revision"], hashlib.sha256(encoded).hexdigest())
        self.assertEqual(obj["tree"][1][4][1][1], {"text": "hello"})
        self.assertEqual(self.cli("run", self.blob).stdout, "hello\n")

        self.cli("edit", self.blob, "/1/4/1/1", "--text", "hello from N", "--expect", obj["revision"])
        updated = self.blob.read_bytes()
        self.assertNotEqual(encoded, updated)
        executable = self.root / "hello"
        self.cli("build", self.blob, "-o", executable)
        result = subprocess.check_output([str(executable)], cwd=self.root, env={"PATH": ""}, text=True)
        self.assertEqual(result, "hello from N\n")
        self.assertNotEqual(self.cli(
            "edit", self.blob, "/1/4/1/1", "--text", "stale", "--expect", obj["revision"], check=False,
        ).returncode, 0)
        self.assertNotEqual(self.cli("edit", self.blob, "/1/4/1", "--text", "not an integer", check=False).returncode, 0)
        self.assertEqual(self.blob.read_bytes(), updated)

    def test_deterministic_objects_and_rejected_corruption(self):
        self.pack_hello()
        copy = self.root / "copy.n"
        self.cli("pack", "-", "-o", copy,
                 input='; annotation\n(program\n (fn main int ((tree args)) (return (print "hello"))))\n')
        self.assertEqual(copy.read_bytes(), self.blob.read_bytes())
        good = copy.read_bytes()
        for damaged in (good[:-1], good + b"x", good[:7] + b"\x02" + good[8:]):
            with self.subTest(damaged=damaged[:12]):
                copy.write_bytes(damaged)
                self.assertNotEqual(self.cli("inspect", copy, check=False).returncode, 0)
                self.assertEqual(copy.read_bytes(), damaged)

    def test_multi_tier_outputs_and_binary_compiler_fixed_point(self):
        self.pack_hello()
        compiler_blob = self.root / "compiler.n"
        shutil.copyfile(compiler_source(), compiler_blob)
        compiler = self.root / "compiler"
        self.cli("build", compiler_blob, "-o", compiler)
        assembly = self.root / "compiler-next.s"
        subprocess.run([str(compiler), "--arm64", str(compiler_blob), str(assembly)], check=True, timeout=30)
        self.assertEqual(assembly.read_text(encoding="utf-8"), emit_arm64(compiler_blob))
        self.assertEqual(compiler.read_bytes()[:8], bytes.fromhex("cffaedfe0c000001"))

        for target, filename, root_field in (
            ("model", "workspace.n", "screens"),
            ("manifest", "workspace-project.n", "worker"),
        ):
            blob = self.root / filename
            intermediate = self.root / f"{target}.json"
            self.cli("pack", ROOT / "examples" / filename, "-o", blob)
            self.cli("build", blob, "--target", target, "-o", intermediate)
            self.assertIn(root_field, json.loads(intermediate.read_text(encoding="utf-8")))


if __name__ == "__main__":
    unittest.main()
