import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from inventions.n.canonical.compiler import ROOT, CompileError
from inventions.n.canonical.packages import package_build
from inventions.n.canonical.search_scope import program


def operands(packed):
    *rows, root = packed.removeprefix("~").split("|")
    nodes = []
    for row in rows:
        term, = program(row, nodes)
        nodes.append(term)
    _, _, equality = program(root, nodes)
    return equality[1][2], equality[2]


class TypedValueImports(unittest.TestCase):
    def test_body_is_linked_from_its_two_imports(self):
        source = ROOT / "experiments/math/FoxMooney/native/Conjecture43.n"
        with package_build(source) as build:
            self.assertEqual(len(build.direct), 2)
            program = Path(str(build.source) + ".scope").read_text().splitlines()[1].split("\t")[4]
            left, right = operands(program)
            inputs = []
            for key in build.direct:
                path = ROOT / "inventions/n/stdlib" / Path(*key.module.split(".")) / (key.name + ".n.scope")
                row = path.read_text().splitlines()[1].split("\t")
                self.assertEqual(row[3], key.name)
                inputs.append(operands(row[4])[1])
            self.assertEqual([left, right], inputs)
            self.assertNotEqual(left, right)

    def test_reflexive_comparison_references_one_value(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Reflexive.n"
            source.write_text("from Arithmetic.Primes import PrimePairs\n"
                              "ε ↑ PrimePairs ≅? ε ↑ PrimePairs\n")
            with package_build(source) as build:
                final = Path(str(build.source) + ".scope").read_text().rstrip().rsplit("|", 1)[1].split()
                self.assertEqual(final[-3], final[-2])

    def test_replacing_an_import_changes_the_goal(self):
        source = ROOT / "inventions/n/stdlib/Arithmetic/Primes/PrimePairs.n"
        original = ROOT / "experiments/math/FoxMooney/native/Conjecture43.n"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            exported = work / "Alternative/PrimeLabelablePrimePairs.n"
            exported.parent.mkdir()
            for suffix in ("", ".scope"):
                old = Path(str(source) + suffix)
                Path(str(exported) + suffix).write_text(old.read_text().replace(
                    "PrimePairs", "PrimeLabelablePrimePairs"))
            goal = work / "Goal.n"
            goal.write_text(original.read_text().replace("FoxMooney.ThreeFields", "Alternative"))
            with patch.dict(os.environ, {"N_PATH": str(work)}), package_build(goal) as build:
                stored = Path(str(build.source) + ".scope").read_text().splitlines()[1]
            left, right = operands(stored.split("\t")[4])
            self.assertEqual(left, right)

    def test_unbound_operand_and_colliding_imports_fail(self):
        src = ROOT / "inventions/n/stdlib/Arithmetic/Primes/PrimePairs.n"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            exported = work / "Vendor/PrimePairs.n"
            exported.parent.mkdir()
            exported.write_bytes(src.read_bytes())
            Path(str(exported) + ".scope").write_bytes(Path(str(src) + ".scope").read_bytes())
            goal = work / "Goal.n"
            goal.write_text("from Arithmetic.Primes import PrimePairs\nε ↑ PrimePairs ≅? ε ↑ Missing\n")
            with patch.dict(os.environ, {"N_PATH": str(work)}):
                with self.assertRaisesRegex(CompileError, "requires a typed value import"), package_build(goal):
                    pass
                goal.write_text("from Vendor import PrimePairs\n" + goal.read_text())
                with self.assertRaisesRegex(CompileError, "Ambiguous imported typed value"), package_build(goal):
                    pass
                goal.write_text("from Vendor import PrimePairs\nε ↑ PrimePairs ≅? ε ↑ Missing\n")
                exported.write_text("ε ↑ value ≅ ε ↑ Changed\n")
                with self.assertRaisesRegex(CompileError, "Invalid typed value"), package_build(goal):
                    pass
