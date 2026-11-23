"""Exercise native and resumable typed proof search through the public entry points."""

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from inventions.n.bin import n
from inventions.n.canonical import lean
from inventions.n.canonical.compiler import find_bend


class NativeSearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            find_bend()
            cls.executable, cls.paths = lean.lean_environment(ROOT)
        except (lean.CompilerUnavailable, lean.LeanUnavailable) as exc:
            raise unittest.SkipTest(str(exc))

    def test_marked_native_goal_only_publishes_a_checked_certificate(self):
        from inventions.n.canonical.proof_search import search
        with tempfile.TemporaryDirectory() as temp:
            goal = Path(temp) / "Goal.n"
            certificate = Path(temp) / "Proof.lean"
            goal.write_text("ε↑a ≅? ε↑a\n")
            proved = search(goal, seconds=180, output=certificate)
            self.assertEqual(proved["status"], "proved", proved)
            before = certificate.read_bytes()
            self.assertIn(b"Scope1.proves_line1", before)
            goal.write_text("ε↑τ ≅? ε↑τ ε↑τ\n")
            failed = search(goal, seconds=180, output=certificate)
            self.assertEqual(failed["status"], "unresolved", failed)
            self.assertEqual(certificate.read_bytes(), before)

    def test_scoped_aliases_replay_from_givens_without_renaming_the_goal(self):
        from inventions.n.canonical.proof_search import search

        with tempfile.TemporaryDirectory() as temp:
            goal = Path(temp) / "Goal.n"
            certificate = Path(temp) / "Proof.lean"
            goal.write_text(
                "ε↑τ ε↑τ ≅ P↑τ\n"
                "P↑τ ≅ Q↑τ\n"
                "ε↑τ ≅ ε↑a ε↑a\n"
                "ε↑a ≅ ε↑b\n"
                "P↑a ≅? Q↑b\n"
                "\n"
                "ε↑a ε↑a ≅ ε↑c ε↑c\n"
                "P↑a ≅? P↑c\n",
                encoding="utf-8",
            )
            result = search(goal, seconds=180, output=certificate)
            self.assertEqual(result["status"], "proved", result)
            self.assertEqual(result["symbol_sharing"], [{
                "scope": 1,
                "before": 7,
                "after": 4,
                "aliases": [
                    {"role": "base", "label": "Q", "representative": "P", "given_lines": [2]},
                    {"role": "amount", "label": "b", "representative": "a", "given_lines": [4]},
                ],
            }, {
                "scope": 2,
                "before": 4,
                "after": 2,
                "aliases": [
                    {"role": "amount", "label": "c", "representative": "a", "given_lines": [7]},
                ],
            }])
            checked = certificate.read_text(encoding="utf-8")
            self.assertIn("P ^ a = Q ^ b := by", checked)
            self.assertIn("linear_combination ((-1) : ℝ) * line2", checked)
            self.assertIn("linear_combination ((-1) : ℝ) * line4", checked)
            self.assertIn("linear_combination ((-1/2) : ℝ) * line7", checked)

            # These exponent labels can differ when P = 1. The first scope's
            # exponent equality and the second scope's conjecture are unavailable.
            goal.write_text(
                "ε↑a ≅ ε↑b\n"
                "ε↑a ≅? ε↑b\n"
                "\n"
                "P↑τ ≅ ε↑τ ε↓τ\n"
                "P↑a ≅ P↑b\n"
                "ε↑a ≅? ε↑b\n",
                encoding="utf-8",
            )
            result = search(goal, seconds=180, output=certificate)
            self.assertEqual(result["status"], "unresolved", result)
            self.assertEqual(certificate.read_text(encoding="utf-8"), checked)

    def test_resume_chain_with_cycle_and_reject_unrelated_goal(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            module = directory / "SearchFixture.lean"
            module.write_text(
                "import Mathlib\n"
                "def ChainGoal : Prop := ∀ a b c : Nat, (a = 0 → b = 0) → "
                "(b = 0 → c = 0) → (c = 0 → b = 0) → a = 0 → c = 0\n"
                "def UnrelatedGoal : Prop := (1 : Nat) = 3\n"
            )
            search_path = os.pathsep.join(map(str, [directory, *self.paths]))
            with patch.dict(os.environ, {"LEAN_PATH": search_path}):
                subprocess.run(
                    [
                        self.executable,
                        "-R",
                        directory,
                        "-o",
                        directory / "SearchFixture.olean",
                        module,
                    ],
                    cwd=ROOT,
                    check=True,
                )
                goals = {}
                for decl in ("ChainGoal", "UnrelatedGoal"):
                    body, _, metadata = lean.lean_to_n_bundle(decl, source=module)
                    scope_dir = directory / decl
                    scope_dir.mkdir()
                    path = scope_dir / (decl + ".conjecture.n")
                    n.write_lean_import(body, metadata, path)
                    goals[decl] = path

                def search(decl, seconds, output):
                    log = io.StringIO()
                    with contextlib.redirect_stdout(log):
                        code = n.main(
                            [
                                "search",
                                str(goals[decl]),
                                "--module",
                                "SearchFixture",
                                "--seconds",
                                str(seconds),
                                "--checkpoint",
                                str(directory / (decl + ".db")),
                                "-o",
                                str(output),
                            ]
                        )
                    return code, json.loads(log.getvalue())

                proof = directory / "Proof.lean"
                code, start = search("ChainGoal", 0.000001, proof)
                self.assertEqual((code, start["status"]), (1, "unresolved"))
                self.assertGreater(start["pending_branches"], 0)
                self.assertFalse(proof.exists())
                code, result = search("ChainGoal", 60, proof)
                self.assertEqual((code, result["status"]), (0, "proved"), result)
                self.assertGreaterEqual(len(result["steps"]), 3)
                certificate = proof.read_bytes()
                self.assertIn(b"#print axioms", certificate)
                code, missed = search("UnrelatedGoal", 20, proof)
                self.assertEqual((code, missed["status"]), (1, "unresolved"))
                self.assertEqual(proof.read_bytes(), certificate)
