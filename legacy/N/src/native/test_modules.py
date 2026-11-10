import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import loader


class NativeModulesTests(unittest.TestCase):
    def test_known_sources_and_generated_certificate(self):
        for entry in loader.list_modules():
            loader.verify_sources(entry["id"])
        saved = loader.ROOT / "src/native/067-n1-checker/Examples.lean"
        self.assertEqual(loader.emit_records(), saved.read_text())

    def test_existing_holes_stay_visible(self):
        result = loader.check_records()
        self.assertEqual(result["status"], "conditional")
        self.assertEqual(result["lean"]["status"], "not-run")
        self.assertEqual(len(result["records"]), 9)
        self.assertEqual(sum(r["status"] == "placement-checked" for r in result["records"]), 6)
        self.assertEqual(result["records"][6]["holes"], result["records"][7]["holes"])

    def test_wrong_shape_is_rejected(self):
        with self.assertRaises(ValueError):
            loader.check_records({"records": [{"name": "wrong", "claim": {
                "kind": "placement", "left": "(()())", "right": "((()))"},
                "proof": {"rule": "shape"}}]})

    def test_source_changes_are_rejected_before_load(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            source = root / "module.py"
            source.write_text("raise AssertionError('must not execute')")
            manifest = root / "modules.json"
            manifest.write_text(json.dumps({"modules": [{"id": "changed", "version": 1,
                "python": "module.py", "sources": [{"path": "module.py", "sha256": "0" * 64}]}]}))
            with patch.object(loader, "ROOT", root), patch.object(loader, "CATALOG", manifest):
                with self.assertRaisesRegex(ValueError, "source changed"):
                    loader.load_module("changed")

    def test_counts_use_original_flower_library(self):
        for number in (1, 2, 3, 6, 10, 17, 60, 144):
            self.assertEqual(loader.to_number(loader.from_number(number)), number)
        self.assertEqual(loader.to_number(loader.merge(loader.from_number(6), loader.from_number(10))), 60)
        self.assertEqual(loader.to_number(loader.wrap(loader.from_number(10))), 29)

    def test_invalid_counts_and_brackets_are_rejected(self):
        for value in (0, -1, True, 1.5, "2"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                loader.from_number(value)
        for text in ("", "()()", "(x)", "(()"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                loader.to_number(text)


if __name__ == "__main__":
    unittest.main()
