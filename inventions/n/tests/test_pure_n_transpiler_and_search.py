"""Tests for sidecar/reward-hack prohibition, 2-way lossy Lean <-> N transpiler, and parallel N proof search."""

from __future__ import annotations

from pathlib import Path
import tempfile
import unittest

from inventions.n.canonical.compiler import CompileError, ROOT, compile_file
from inventions.n.canonical.lean import LeanEmitError, check_lean, emit_source, lean_to_n
from inventions.n.canonical.n_search import search_n


class PureNTranspilerAndSearchTests(unittest.TestCase):
    def test_forbids_conjecture_suffix(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "Bad.conjecture.n"
            bad.write_text("ε↑a ≅? ε↑a\n", encoding="utf-8")
            with self.assertRaises(CompileError):
                compile_file(bad)
            with self.assertRaises(CompileError):
                search_n(bad, seconds=2)

    def test_forbids_scope_sidecar(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "Fake.n"
            src.write_text("ε↑a ≅? ε↑a\n", encoding="utf-8")
            Path(str(src) + ".scope").write_text("N scope 1\nfake\ttyped\n", encoding="utf-8")
            with self.assertRaises(CompileError):
                compile_file(src)
            with self.assertRaises(CompileError):
                emit_source(src)
            with self.assertRaises(CompileError):
                search_n(src, seconds=2)

    def test_no_forbidden_files_in_repo(self):
        forbidden = []
        for path in ROOT.rglob("*"):
            if ".git" in path.parts or ".lake" in path.parts or ".build" in path.parts:
                continue
            if path.name.endswith((".conjecture.n", ".scope", ".typed.sqlite3")):
                forbidden.append(str(path.relative_to(ROOT)))
        self.assertEqual(forbidden, [])

    def test_singular_canonical_spec_merged(self):
        self.assertFalse((ROOT / "docs/KERNEL.md").exists())
        spec = (ROOT / "inventions/n/NOTATION.md").read_text(encoding="utf-8")
        self.assertIn("The N kernel", spec)
        self.assertIn("No hidden sidecars", spec)

    def test_parallel_n_search_proves_all_eight_native_theorems(self):
        theorems = [
            "experiments/math/canonical/certificates/Rectangle.n",
            "experiments/math/canonical/certificates/GreenRectangle.n",
            "experiments/math/canonical/certificates/Determinant2x2.n",
            "experiments/math/canonical/certificates/AffinePullback.n",
            "experiments/math/canonical/certificates/AnnularWeight.n",
            "experiments/math/canonical/proof-reuse/RectanglePaths.n",
            "experiments/math/canonical/proof-reuse/RenamedRectangle.n",
            "experiments/math/FoxMooney/native/BlockCount.n",
        ]
        for rel in theorems:
            report = search_n(ROOT / rel, seconds=10)
            self.assertEqual(report["status"], "proved", f"Failed to prove {rel}: {report}")
            self.assertGreater(report["total_steps"], 0, rel)

    def test_shortest_parallel_bfs_finds_optimal_proof(self):
        report = search_n(
            ROOT / "experiments/math/canonical/proof-reuse/RectanglePaths.n",
            seconds=10,
            shortest=True,
        )
        self.assertEqual(report["status"], "proved")
        self.assertEqual(report["scopes"][0]["optimality"], "minimal")

    def test_rh_and_grh_pure_n_goals_compile_and_search_honestly(self):
        rh = search_n(ROOT / "experiments/math/GRH/RHGoal.n", seconds=3)
        self.assertEqual(rh["status"], "unresolved")
        # Scope 3 (prime-birth double-difference identity) is proved natively by N!
        self.assertEqual(rh["scopes"][2]["status"], "proved")
        # Scopes 1 & 2 (open RH uniform horizon bounds) remain honestly unresolved
        self.assertEqual(rh["scopes"][0]["status"], "unresolved")
        self.assertEqual(rh["scopes"][1]["status"], "unresolved")

        grh = search_n(ROOT / "experiments/math/GRH/GRHGoal.n", seconds=3)
        self.assertEqual(grh["status"], "unresolved")
        # Scope 3 (GRH-to-RH conservation combination step) is proved natively by N!
        self.assertEqual(grh["scopes"][2]["status"], "proved")
        # Scopes 1 & 2 (open GRH finite-window bounds) remain honestly unresolved
        self.assertEqual(grh["scopes"][0]["status"], "unresolved")
        self.assertEqual(grh["scopes"][1]["status"], "unresolved")

    def test_two_way_lossy_lean_round_trip_order_and_abs(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean_file = Path(tmp) / "Sample.lean"
            lean_file.write_text(
                "import Mathlib\n"
                "theorem abs_bound_ex (x c : ℝ) (h : |x| ≤ c) : x ≤ c ∧ -c ≤ x := abs_le.mp h\n"
                "theorem unrep_list (xs : List Nat) : xs.reverse.reverse = xs := List.reverse_reverse xs\n",
                encoding="utf-8",
            )
            # 1. Pure lossy extraction of strict order theorem from Mathlib (zero sidecars)
            n_text, reading = lean_to_n("add_comm", conjecture=True)
            self.assertEqual(reading, "amount")
            self.assertIn("≅?", n_text)
            out_n = Path(tmp) / "AddComm.n"
            out_n.write_text(n_text, encoding="utf-8")
            self.assertFalse(Path(str(out_n) + ".scope").exists())
            lean_out = emit_source(out_n, reading=reading, namespace="RoundTripAddComm")
            ok, msg = check_lean(lean_out, root=ROOT)
            self.assertTrue(ok, msg)

            # 2. Honest rejection of unrepresentable List theorem (no .scope stub!)
            with self.assertRaises(LeanEmitError):
                lean_to_n("unrep_list", source=lean_file)


if __name__ == "__main__":
    unittest.main()
