"""Check the project build across the compiler, proof, web and cloud boundaries."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from inventions.program.seed import compiler_source


ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "inventions/n/examples"


@unittest.skipUnless(shutil.which("cc") and shutil.which("lean"), "requires C compiler and Lean")
class ProjectBuildTests(unittest.TestCase):
    def setUp(self):
        location = tempfile.TemporaryDirectory()
        self.addCleanup(location.cleanup)
        self.directory = Path(location.name)
        self.manifest = self.directory / "workspace-project.n"
        shutil.copyfile(EXAMPLES / self.manifest.name, self.manifest)
        shutil.copyfile(EXAMPLES / "workspace.n", self.directory / "workspace.n")
        self.output = self.directory / "product"

    def project(self):
        return subprocess.run(
            [sys.executable, str(ROOT / "inventions/n/bin/n.py"), "project", str(self.manifest),
             "--only", "web", "--only", "cloud", "-o", str(self.output)],
            cwd=ROOT, text=True, capture_output=True, timeout=60,
        )

    def test_web_and_worker_are_built_from_one_checked_project(self):
        result = self.project()
        self.assertEqual(result.returncode, 0, result.stderr)
        receipt = json.loads((self.output / "n-project.json").read_text(encoding="utf-8"))
        self.assertEqual(receipt["selection"], ["web", "cloud"])
        self.assertIn("theorem project_checked", (self.output / "Project.lean").read_text(encoding="utf-8"))

        html = (self.output / "web/index.html").read_text(encoding="utf-8")
        self.assertIn("Engineering workspace", html)
        self.assertIn("Mark reviewed", html)
        lock = json.loads((self.output / "image/flake.lock").read_text(encoding="utf-8"))
        resolved = lock["nodes"]["nixpkgs"]["locked"]
        self.assertEqual(resolved["rev"], receipt["pins"]["nixpkgsRev"])
        self.assertEqual(resolved["narHash"], receipt["pins"]["nixpkgsNarHash"])
        image = self.output / "image/source"
        self.assertEqual(hashlib.sha256((image / "model.c").read_bytes()).hexdigest(),
                         receipt["applicationModelSha256"])
        self.assertEqual(hashlib.sha256((image / "compiler.n").read_bytes()).hexdigest(),
                         receipt["pins"]["compilerSha256"])
        self.assertEqual((image.parent / "repository-flake.nix").read_bytes(),
                         (ROOT / "flake.nix").read_bytes())
        self.assertEqual({path.name for path in image.parent.glob("*.nix")},
                         {"flake.nix", "repository-flake.nix"})
        for name in ("hypertui-codex.swift", "n-hypertui-mcp.py"):
            template = ROOT / "inventions/program/cloud/image" / name
            self.assertEqual((image.parent / name).read_bytes(), template.read_bytes())
        plan = json.loads((self.output / "aws/main.tf.json").read_text(encoding="utf-8"))
        instance = plan["resource"]["aws_instance"]["worker"]
        self.assertEqual(instance["root_block_device"]["volume_size"], receipt["worker"]["rootGiB"])
        self.assertEqual(plan["terraform"]["required_providers"]["aws"]["version"],
                         "= " + receipt["pins"]["awsProviderVersion"])

        tracked = ("web/index.html", "image/flake.lock", "aws/main.tf.json", "n-project.json")
        before = {path: (self.output / path).read_bytes() for path in tracked}
        result = self.project()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual({path: (self.output / path).read_bytes() for path in tracked}, before)

        self.manifest.write_text(
            self.manifest.read_text(encoding="utf-8").replace("(targets macos", "(targets macos macos"),
            encoding="utf-8",
        )
        result = self.project()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Project proof failed", result.stderr)
        self.assertEqual({path: (self.output / path).read_bytes() for path in tracked}, before)

    def test_mismatched_compiler_pin_fails_before_publishing(self):
        manifest = self.manifest.read_text(encoding="utf-8")
        sha256 = hashlib.sha256(compiler_source().read_bytes()).hexdigest()
        self.assertIn(sha256, manifest)
        self.manifest.write_text(manifest.replace(sha256, "0" * 64, 1), encoding="utf-8")
        result = self.project()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("N compiler pin mismatch", result.stderr)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main()
