"""Check the local Zed grammar and highlight queries with Tree-sitter CLI."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest


ZED = Path(__file__).resolve().parents[1]
SOURCE = ZED.parents[1] / "ComputerScience/IO.lean"
CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
GRAMMAR = CACHE / "n-zed/tree-sitter-lean-n"


def tree_sitter(*args, source=SOURCE):
    with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as config:
        json.dump({"parser-directories": [str(GRAMMAR.parent)]}, config)
        config.flush()
        return subprocess.check_output(
            ["npx", "--offline", "--yes", "tree-sitter-cli@0.27.3",
             *args, "--config-path", config.name, source],
            cwd=GRAMMAR, text=True,
        )


class IOGrammarTest(unittest.TestCase):
    def test_lattice(self):
        source = ZED.parents[1] / "Langlands/Lattice.lean"
        tree = tree_sitter("parse", "--no-ranges", source=source)
        self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
        self.assertEqual(tree.count("(structure_block"), 11)
        self.assertEqual(tree.count("(sugar_struct_field"), 21)

    def test_indexed_aliases(self):
        for name, aliases in (
            ("Langlands/Calculus", ("∇₂", "Σ₂²", "Σ₃³")),
            ("Langlands/Tensors", ("𝒯₁", "𝒯¹", "𝒯₁¹", "𝒯₂", "𝒯²", "𝒯₃¹")),
            ("Langlands/Lagrangian", ("ℒ₁²", "ℒ₃¹", "𝒱₂²")),
            ("Langlands/Primes", ("ζ₂²",)),
            ("Langlands/Trigonometry", ("𝕊₂²",)),
            ("StandardModel/Photon", ("γ₂²",)),
            ("Experimental/UNSAT", ("ℱ₂²",)),
        ):
            with self.subTest(name=name):
                source = ZED.parents[1] / f"{name}.lean"
                tree = tree_sitter("parse", "--no-ranges", source=source)
                self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
                captures = tree_sitter("query", "--captures", ZED / "languages/lean4/highlights.scm", source=source)
                properties = re.findall(r" - property, .*?text: `([^`]+)`", captures)
                for alias in aliases:
                    self.assertIn(alias, properties)

    def test_parse(self):
        tree = tree_sitter("parse", "--no-ranges")
        self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
        self.assertIn("pin: (sugar_variant)", tree)
        self.assertEqual(tree.count("(sugar_enum_entry"), 20)
        self.assertEqual(tree.count("(sugar_dyn_step_row"), 10)
        self.assertEqual(tree.count("(dynamize_block"), 6)

    def test_process(self):
        source = ZED.parents[1] / "Experimental/Hello.lean"
        tree = tree_sitter("parse", "--no-ranges", source=source)
        self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
        self.assertEqual(tree.count("(sugar_dyn_step_row"), 3)

        captures = tree_sitter("query", "--captures", ZED / "languages/lean4/highlights.scm", source=source)
        styles = {}
        for style, line, column, token in re.findall(
            r"capture: \d+ - ([\w.]+), start: \((\d+), (\d+)\), .*?text: `([^`]+)`", captures
        ):
            styles[int(line), int(column), token] = style
        for line, row in enumerate(source.read_text().splitlines()):
            if line < 4:
                continue
            for match in re.finditer(r"\S+", row):
                token = match[0]
                key = line, len(row[:match.start()].encode()), token
                expected = ("keyword" if token in ("dynamize", "with", "then", "and")
                            else "type" if token == "Process" else "constant")
                self.assertEqual(styles.get(key), expected, key)

    def test_reversible_overload(self):
        with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as source:
            source.write("""dynamize Channel as C₁¹
    with ↑Cross ␣ over and ↻
    then ────── ─ ──── and ∅
     and ↓Cross ␣ over and ↺
""")
            source.flush()
            tree = tree_sitter("parse", "--no-ranges", source=source.name)
        self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
        self.assertIn("target: (identifier)", tree)
        self.assertIn("alias: (identifier)", tree)
        self.assertEqual(tree.count("(sugar_signed_word"), 2)
        self.assertEqual(tree.count("(sugar_dyn_step_row"), 3)

    def test_domain_declarations(self):
        for name in ("N/Primes", "StandardModel/Constants", "StandardModel/Higgs",
                     "StandardModel/Photon", "ComputerScience/Process"):
            tree = tree_sitter("parse", "--no-ranges", source=ZED.parents[1] / f"{name}.lean")
            self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")

    def test_bytes(self):
        for name in ("QByte", "String/ASCII"):
            with self.subTest(name=name):
                source = SOURCE.parent / f"{name}.lean"
                tree = tree_sitter("parse", "--no-ranges", source=source)
                self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
                if name == "String/ASCII":
                    self.assertEqual(tree.count("(sugar_byte"), 128)
                    self.assertEqual(tree.count("(sugar_bit"), 1024)
                else:
                    self.assertEqual(tree.count("(structure_block"), 3)

    def test_highlights(self):
        captures = tree_sitter("query", "--captures", ZED / "languages/lean4/highlights.scm")
        # For identical ranges, Zed uses the last capture.
        styles = {}
        for style, line, column, glyph in re.findall(
            r"capture: \d+ - ([\w.]+), start: \((\d+), (\d+)\), .*?text: `([^`]+)`", captures
        ):
            styles[int(line), int(column), glyph] = style
        for line, row in enumerate(SOURCE.read_text().splitlines()):
            for match in re.finditer("[μλℛ]̄?|[↑─↓↻∅↺]|loop|then", row):
                column = len(row[:match.start()].encode())
                key = line, column, match[0]
                expected = ("keyword" if match[0] in ("loop", "then") else
                            "property" if match[0][0] in "μλℛ" else "constant")
                self.assertEqual(styles.get(key), expected, key)


if __name__ == "__main__":
    unittest.main()
