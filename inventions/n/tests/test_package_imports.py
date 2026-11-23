import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from inventions.n.bin import n
from inventions.n.canonical.compiler import CompileError, ROOT, compile_file
from inventions.n.canonical.packages import package_build


class PackageImports(unittest.TestCase):
    def test_standard_module_and_transitive_import(self):
        ir = compile_file(ROOT / "experiments/math/canonical/modules/Eighths.n")
        self.assertEqual([s["amount"] for s in ir["sources"]], ["half", "quarter", "eighth"])
        self.assertEqual(set(ir["imports"]), {"Arithmetic.Turns.half", "Arithmetic.Turns.quarter"})

    def test_explicit_amount_preserves_unrelated_sibling_discovery(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            (project / "OtherHalf.n").write_text("ε↑τ ≅ ε ↑ half ε ↑ half ε ↑ half\n")
            (project / "Third.n").write_text("ε↑τ ≅ ε ↑ third ε ↑ third ε ↑ third\n")
            source = project / "Mixed.n"
            source.write_text("from Arithmetic.Turns import half\n"
                              "ε ↑ half ε ↑ third ≅ ε ↑ mixed ε ↑ mixed\n")
            files = {s["file"] for s in compile_file(source)["sources"]}
            self.assertEqual(files, {"Arithmetic.Turns.half.n", "Third.n", "Mixed.n"})

    def test_external_lemma_discovery_save_and_replay(self):
        example = ROOT / "experiments/math/canonical/proof-reuse"
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            package = project / "vendor" / "Geometry" / "Paths"
            package.mkdir(parents=True)
            provider = package / "rectangle.n"
            provider.write_bytes((example / "RectanglePaths.conjecture.n").read_bytes())
            goal = project / "Client.conjecture.n"
            goal.write_bytes((example / "RenamedRectangle.conjecture.n").read_bytes())
            lean = project / "Proof.lean"
            with patch.dict(os.environ, {"N_PATH": str(project / "vendor")}):
                self.assertEqual(n.main(["lean", str(goal), "--save-imports", "-o", str(lean)]), 0)
                self.assertIn("-- N applied Geometry.Paths.rectangle.conjecture.n", lean.read_text())
                self.assertEqual(goal.read_text().splitlines()[0], "from Geometry.Paths import rectangle")
                self.assertEqual(list(json.loads((project / "n.lock").read_bytes())), ["Geometry.Paths.rectangle"])
                self.assertEqual(n.main(["lean", str(goal), "-o", str(lean)]), 0)
                provider.write_bytes(provider.read_bytes() + b"\n")
                with self.assertRaisesRegex(CompileError, "Locked N import changed"):
                    compile_file(goal)

    def test_typed_package_search_records_its_origin(self):
        from inventions.n.canonical.lean import lean_to_n_bundle
        from inventions.n.canonical.proof_search import search
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp)
            vendor = project / "vendor"
            lists = vendor / "Lists"
            lists.mkdir(parents=True)
            body, _, meta = lean_to_n_bundle("List.reverse_reverse")
            n.write_lean_import(body, meta, lists / "reverseTwice.n")
            statement = project / "Statement.lean"
            statement.write_text("import Mathlib\n"
                                 "def Goal : Prop := ∀ xs : List Nat, xs.reverse.reverse = xs\n")
            body, _, meta = lean_to_n_bundle("Goal", source=statement, conjecture=True)
            self.assertIn("≅?", body)
            goal = project / "Goal.n"
            n.write_lean_import(body, meta, goal)
            with patch.dict(os.environ, {"N_PATH": str(vendor)}):
                result = search(goal, seconds=180, save=True, checkpoint=project / "search.db")
                self.assertEqual(result["status"], "proved", result)
                self.assertEqual(result["imports"]["Lists.reverseTwice"]["origin"], "List.reverse_reverse")
                self.assertTrue(goal.read_text().startswith("from Lists import reverseTwice\n"))
                self.assertEqual(n.main(["lean", str(goal), "-o", str(project / "Replay.lean")]), 0)

    def test_ambiguous_missing_and_cyclic_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            package = work / "Amounts"
            package.mkdir()
            goal = work / "Client.n"
            goal.write_text("from Amounts import half\nε ↑ half\n")
            with patch.dict(os.environ, {"N_PATH": str(work)}):
                def rejected(message):
                    with self.assertRaisesRegex(CompileError, message), package_build(goal):
                        pass
                rejected("Unknown N import")
                half = package / "half.n"
                half.write_text("from Amounts import half\nε↑τ ≅ ε ↑ half ε ↑ half\n")
                rejected("Cyclic import")
                (package / "half.conjecture.n").write_bytes(half.read_bytes())
                rejected("Ambiguous N import")
                (package / "half.conjecture.n").unlink()
                half.write_text("ε↑τ ≅ ε ↑ third ε ↑ third\n")
                rejected("does not export")
