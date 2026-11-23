"""Exercise the standalone native N command and its binary program inputs."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import platform
import selectors
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

from inventions.program.seed import OBJECT_HEADER, compiler_source, emit_arm64
from inventions.program.standalone import build_cli


ROOT = Path(__file__).resolve().parents[3]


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

    def test_tagged_data_can_be_inspected_without_becoming_a_program(self):
        def atom(value):
            raw = value.encode("utf-8")
            return struct.pack("<BI", 0, len(raw)) + raw

        encoded = OBJECT_HEADER + struct.pack("<BI", 2, 3) + b"".join(
            map(atom, ("release-state", "1", "reviewed"))
        )
        self.blob.write_bytes(encoded)
        modal = self.cli(input="open hello.n\ninspect\nquit\n")
        expected = {
            "kind": "release-state",
            "revision": hashlib.sha256(encoded).hexdigest(),
            "tree": [{"atom": "release-state"}, {"atom": "1"}, {"atom": "reviewed"}],
        }
        self.assertEqual([json.loads(line) for line in modal.stdout.splitlines()], [expected, expected])
        self.assertNotEqual(self.cli("edit", self.blob, "/2", "--atom", "pending", check=False).returncode, 0)
        self.assertNotEqual(self.cli("run", self.blob, check=False).returncode, 0)
        self.assertNotEqual(self.cli(
            "pack", "-", "-o", self.root / "data.n", input="(release-state 1 reviewed)", check=False,
        ).returncode, 0)
        self.assertEqual(self.blob.read_bytes(), encoded)

    def test_modal_session_uses_selected_object_and_keeps_command_failures_local(self):
        source = self.root / "hello source"
        source.write_text('(program (fn main int ((tree args)) (return (print "hello"))))')
        result = self.cli(input=(
            'help\n'
            'pack "hello source" -o "hello object.n"\n'
            ':o "hello object.n"\n'
            'help\n'
            'open missing.n\n'
            'edit /1/4/1/1 --text "missing close quote\n'
            'edit /1/4/1/1 --text "hello from one session"\n'
            'build -o "hello app"\n'
            'run\n'
            'close\n'
            'inspect\n'
            ':q\n'
        ), check=False)
        self.assertEqual(result.returncode, 2, result.stderr)
        start, opened, _, opened_help, *_ = result.stdout.splitlines()
        self.assertNotIn("inspect", start)
        self.assertEqual(json.loads(opened)["kind"], "program")
        self.assertIn("inspect", opened_help)
        self.assertIn("run", opened_help)
        self.assertEqual(result.stdout.splitlines()[-1], "hello from one session")
        self.assertEqual(subprocess.check_output([str(self.root / "hello app")], text=True, timeout=5),
                         "hello from one session\n")
        self.assertIn("unclosed quote", result.stderr)
        self.assertIn("N [object open] status=2\n", result.stderr)
        self.assertIn("N [no object] status=2\n", result.stderr)

    def test_modal_session_flushes_status_between_turns_with_piped_input(self):
        self.pack_hello()

        def read_line(stream):
            with selectors.DefaultSelector() as selector:
                selector.register(stream, selectors.EVENT_READ)
                self.assertTrue(selector.select(timeout=10), "the session did not flush its response")
                return stream.readline()

        with subprocess.Popen(
            [str(self.executable)], cwd=self.root, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, text=True,
        ) as process:
            try:
                self.assertEqual(read_line(process.stderr), "N [no object] status=0\n")
                process.stdin.write("open hello.n\n")
                process.stdin.flush()
                self.assertEqual(json.loads(read_line(process.stdout))["kind"], "program")
                self.assertEqual(read_line(process.stderr), "N [object open] status=0\n")
                process.stdin.write("run\n")
                process.stdin.flush()
                self.assertEqual(read_line(process.stdout), "hello\n")
                self.assertEqual(read_line(process.stderr), "N [object open] status=0\n")
                process.stdin.close()
                self.assertEqual(process.wait(timeout=10), 0)
            finally:
                if process.poll() is None:
                    process.kill()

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
            self.cli("pack", ROOT / "inventions/n/examples" / filename, "-o", blob)
            self.cli("build", blob, "--target", target, "-o", intermediate)
            self.assertIn(root_field, json.loads(intermediate.read_text(encoding="utf-8")))


if __name__ == "__main__":
    unittest.main()
