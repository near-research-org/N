"""End-to-end minimum-step search over a closed typed N replay rule set."""

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import n
from src.canonical import lean
from src.canonical.compiler import find_bend


class ShortestProofSearch(unittest.TestCase):
    def test_shorten_checked_chain_without_reusing_its_proof(self):
        try:
            find_bend()
            executable, paths = lean.lean_environment(ROOT)
        except (lean.CompilerUnavailable, lean.LeanUnavailable) as exc:
            self.skipTest(str(exc))

        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            module = directory / "ShortestFixture.lean"
            module.write_text(
                "module\n\n"
                "public theorem ShortestTarget (a b c : Nat) (first : a = b) (second : b = c) : a = c :=\n"
                "  first.trans second\n\n"
                "private theorem innerAlias (a b c : Nat) (first : a = b) (second : b = c) : a = c :=\n"
                "  ShortestTarget a b c first second\n\n"
                "public theorem ShortestAlias (a b c : Nat) (first : a = b) (second : b = c) : a = c :=\n"
                "  innerAlias a b c first second\n"
            )
            subprocess.run(
                [executable, "-R", directory, "-o", module.with_suffix(".olean"), module],
                cwd=ROOT,
                check=True,
            )
            goal = directory / "Chain.n"
            body, reading, metadata = lean.lean_to_n_bundle("ShortestTarget", source=module, conjecture=True)
            self.assertEqual(reading, "typed")
            self.assertIn("≅?", body)
            n.write_lean_import(body, metadata, goal)
            incumbent = directory / "Incumbent.json"
            incumbent.write_text(json.dumps(["localRewrite:3", "localRewrite:4", "refl:"]))
            certificate = directory / "Proof.lean"

            def cli(*flags, seconds=180):
                out, err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    code = n.main([
                        "search", str(goal), "--shortest", "--module", "ShortestFixture",
                        "--seconds", str(seconds), "-o", str(certificate), *flags,
                    ])
                return code, json.loads(out.getvalue()) if out.getvalue() else err.getvalue()

            search_path = os.pathsep.join(map(str, [directory, *paths]))
            with patch.dict(os.environ, {"LEAN_PATH": search_path}):
                code, minimized = cli("--incumbent", str(incumbent))
                self.assertEqual(code, 0, minimized)
                self.assertEqual(minimized["optimality"], "minimal", minimized)
                self.assertEqual(minimized["step_count"], 2, minimized)
                self.assertEqual(minimized["exhausted_through"], 1, minimized)
                self.assertEqual(minimized["excluded_declarations"], ["ShortestTarget"])
                before = certificate.read_bytes()
                self.assertNotIn(b"Scope1.proves_equality", before)
                subprocess.run([executable, certificate], cwd=ROOT, check=True, timeout=180)

                code, bounded = cli("--max-steps", "1")
                self.assertEqual(code, 1, bounded)
                self.assertEqual(bounded["status"], "unresolved", bounded)
                self.assertEqual(bounded["exhausted_through"], 1, bounded)

                code, refused = cli("--rule", "ShortestAlias", "--max-steps", "1")
                self.assertNotEqual(code, 0, refused)
                self.assertIn("uses an excluded declaration", refused)

                code, timeout = cli("--incumbent", str(incumbent), seconds=0.000001)
                self.assertEqual(code, 1, timeout)
                self.assertEqual(timeout["optimality"], "unresolved", timeout)
                self.assertIsNone(timeout["exhausted_through"])
                self.assertEqual(certificate.read_bytes(), before)
