"""Check the local Zed grammar and highlight queries with Tree-sitter CLI."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest


ZED = Path(__file__).resolve().parents[1]
SOURCE = ZED.parents[1] / "Standard/IO.lean"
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
    def test_parse(self):
        tree = tree_sitter("parse", "--no-ranges")
        self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
        self.assertIn("pin: (sugar_variant)", tree)
        self.assertEqual(tree.count("(sugar_dyn_step_row"), 4)

    def test_bytes(self):
        for name in ("Byte", "QByte", "ASCII"):
            with self.subTest(name=name):
                source = SOURCE.with_name(name + ".lean")
                tree = tree_sitter("parse", "--no-ranges", source=source)
                self.assertNotRegex(tree, r"\b(ERROR|MISSING)\b")
                if name == "ASCII":
                    self.assertEqual(tree.count("(sugar_byte"), 128)
                    self.assertEqual(tree.count("(sugar_bit"), 1024)
                else:
                    self.assertEqual(tree.count("(structure_block"), 3)

    def test_highlights(self):
        captures = tree_sitter("query", "--captures", ZED / "languages/lean4/highlights.scm")
        # For identical ranges, Zed uses the last capture.
        styles = {}
        for style, line, column, glyph in re.findall(
            r"capture: \d+ - ([\w.]+), start: \((\d+), (\d+)\), .*?text: `(.)`", captures
        ):
            styles[int(line), int(column), glyph] = style
        for line, row in enumerate(SOURCE.read_text().splitlines()):
            for match in re.finditer("[μλℛ↑─↓↻∅↺]", row):
                column = len(row[:match.start()].encode())
                key = line, column, match[0]
                expected = "property" if match[0] in "μλℛ" else "constant"
                self.assertEqual(styles.get(key), expected, key)


if __name__ == "__main__":
    unittest.main()
