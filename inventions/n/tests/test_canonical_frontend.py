"""Exercise the actual Bend text compiler, including rejected byte streams."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]


class CanonicalFrontendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        bend = os.environ.get("BEND") or shutil.which("bend")
        if not bend:
            candidate = Path.home() / ".bend/bin/bend"
            if candidate.exists():
                bend = str(candidate)
        if not bend:
            raise unittest.SkipTest("Bend 2 is required")
        cls.temp = tempfile.TemporaryDirectory(prefix="n-canonical-frontend-")
        cls.binary = Path(cls.temp.name) / "n-compiler"
        built = subprocess.run(
            [bend, str(ROOT / "inventions/n/bend/main.bend"), "-o", str(cls.binary)],
            cwd=ROOT, capture_output=True, text=True, timeout=120,
        )
        if built.returncode:
            raise AssertionError(built.stdout + built.stderr)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def run_source(self, source, command="transpile", output=None, *, timeout=20, name="input.n"):
        source_file = Path(self.temp.name) / name
        source_file.write_bytes(source.encode("utf-8") if isinstance(source, str) else source)
        args = [str(self.binary), command, str(source_file)]
        if output is not None:
            args.append(str(output))
        return subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=timeout)

    def ir(self, source):
        result = self.run_source(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return json.loads(result.stdout)

    def test_marked_conjecture_goals(self):
        name = "input.conjecture.n"
        source = "ε↑a ≅ ε↑b\nε↑b ≅? ε↑a\n\nε ↑ half ≅? ε ↑ half\n"
        # The word in the second scope uses the existing named-amount lookup.
        (Path(self.temp.name) / "halves.n").write_text("ε↑τ ≅ ε ↑ half ε ↑ half\n")
        marked = self.run_source(source, name=name)
        plain = self.run_source(source.replace("≅?", "≅"), name=name)
        self.assertEqual(marked.returncode, 0, marked.stderr)
        self.assertEqual(marked.stdout, plain.stdout)
        self.assertNotEqual(self.run_source("ε↑a ≅? ε↑b\nε↑b ≅ ε↑a\n", name=name).returncode, 0)
        self.assertNotEqual(self.run_source("ε↑a ≅?? ε↑b\n", name=name).returncode, 0)
        self.assertEqual(self.run_source("ε↑a ≅? ε↑b\n").returncode, 0)
        mixed = self.run_source("ε↑a ≅ ε↑b\n\nε↑a ≅? ε↑a\n")
        self.assertEqual(json.loads(mixed.stdout)["goal_scopes"], [2])
        certificate = self.run_source("ε↑a ≅ ε↑b\n\nε↑a ≅? ε↑a\n", command="lean")
        self.assertIn("Scope2.proves_line3", certificate.stdout)
        self.assertNotIn("Scope1.proves_line1", certificate.stdout)

    def test_fox_mooney_typed_goal_keeps_its_domain(self):
        from inventions.n.canonical.packages import package_build

        source = ROOT / "experiments/math/FoxMooney/native/Conjecture43.n"
        with package_build(source) as build:
            self.assertEqual([key.qualified for key in build.direct], [
                "Arithmetic.Primes.PrimePairs", "FoxMooney.ThreeFields.PrimeLabelablePrimePairs"])
            target = build.source
            metadata = Path(str(target) + ".scope").read_text()
            result = subprocess.run([self.binary, "transpile", target], capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            ir = json.loads(result.stdout)
            self.assertEqual(ir["goal_scopes"], [1])
            self.assertEqual(len(ir["scopes"]), 1)
            self.assertEqual(ir["typed_scope"], metadata.splitlines()[1])
            target.write_text(target.read_text().replace("PrimeLabelablePrimePairs", "OtherPairs"))
            result = subprocess.run([self.binary, "check", target], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("differs from its imported scope", result.stderr)

    def test_redundant_local_mints(self):
        for source, expected in (
            ("ε↑τ ≅ ε↑a\nε↑a ε↑τ ≅ ε↑b\n", "use τ"),
            ("ε↑τ ε↑τ ≅ ε↑b\nε↑τ ε↑τ ≅ ε↑r\nε↑r ε↑τ ≅ ε↑s\n", "use b"),
        ):
            rejected = self.run_source(source, "check")
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn(expected, rejected.stderr)
        self.assertEqual(self.run_source("ε↑τ ε↑τ ≅ ε↑b\nε↑b ε↑τ ≅ ε↑c\nε↑b ε↑b ≅ ε↑t\n", "check").returncode, 0)
        self.assertEqual(self.run_source("ε↑a ε↑a ≅ ε↑b\nε↑τ ≅ ε↑a\n", "check").returncode, 0)

    def test_scopes_preserve_term_order_direction_and_line_numbers(self):
        ir = self.ir("ε↑a ≅ ε↑τ ε↑τ\nA↓a ≅ ε↑c\n \t\nε↑(t·τ)\n")
        self.assertEqual(ir["version"], 1)
        self.assertEqual(len(ir["scopes"]), 2)
        statements = ir["scopes"][0]["statements"]
        self.assertEqual([v["line"] for v in statements], [1, 2])
        self.assertEqual(statements[0]["rhs"], [
            {"base": "ε", "direction": 1, "amount": "τ"},
            {"base": "ε", "direction": 1, "amount": "τ"},
        ])
        self.assertEqual(statements[1]["lhs"][0]["direction"], -1)
        expression = ir["scopes"][1]["statements"][0]
        self.assertEqual(expression["line"], 4)
        self.assertIsNone(expression["rhs"])
        self.assertEqual(expression["lhs"], [
            {"base": "ε", "direction": 1, "amount": "t", "unit": "τ"}
        ])

    def test_all_published_native_blocks_are_accepted(self):
        for name in ("NOTATION.md", "EXAMPLES.md", "GIST.md"):
            text = (ROOT / "inventions/n" / name).read_text()
            blocks = re.findall(r"```text\n(.*?)\n```", text, re.S)
            self.assertTrue(blocks)
            with self.subTest(document=name):
                scopes = [block for block in blocks if not block.startswith("from ")]
                ir = self.ir("\n\n".join(scopes))
                self.assertEqual(len(ir["scopes"]), len(scopes))
                # Module headers belong to a complete file; concatenating one
                # after another scope would put its imports inside that scope.
                for block in blocks:
                    if block.startswith("from "):
                        with tempfile.TemporaryDirectory() as tmp:
                            path = Path(tmp) / "Example.n"
                            path.write_text(block + "\n")
                            result = subprocess.run([sys.executable, ROOT / "inventions/n/bin/n.py", "compile", path],
                                                    capture_output=True, text=True, cwd=ROOT)
                            self.assertEqual(result.returncode, 0, result.stderr)
                            self.assertTrue(json.loads(result.stdout)["imports"])

    def test_valid_unicode_letters_and_crlf(self):
        ir = self.ir("α ↑ π ≅ ε ↓ τ\r\n\r\n𝔄↑文 ≅ é↑я\r\n")
        self.assertEqual(ir["scopes"][1]["statements"][0]["lhs"][0]["base"], "𝔄")
        self.assertEqual(ir["scopes"][1]["statements"][0]["rhs"][0]["amount"], "я")

    def test_invalid_utf8_and_disallowed_native_syntax(self):
        cases = [
            b"", b" \n\t\n", b"\x89N3D\x01\x01", b"\xff", b"\xc0\xaf",
            b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xe2\x86", b"\x80",
            "ε↑τ ≅", "≅ ε↑τ", "ε↑τ ≅ ε↑τ ≅ ε↑τ", "ε↑τ = ε↑τ",
            "ε↑0", "2↑τ", "ε↑(2·τ)", "ε↑(a+b)", "ε↑(a b)",
            "ε↑(t·x)", "ε↑((t·τ))", "ε↑(t·τ", "ε↑τ)",
            "ε↑τ + ε↑τ", "ε↑τ …", "ε↑τ\x00", "ε↑τ\nBAD",
            "ab↑τ", "ε↑τ # comment", "∂↑x", "ε↑∫", "😀↑x", "ε↑½",
            "ε↑τ\n\nε↑τ ≅", "ε↑τ\nε↑τ ≅ ε↑τ = ε↑τ",
        ]
        for source in cases:
            with self.subTest(source=source):
                result = self.run_source(source)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn('"version":1', result.stdout)

    def test_rejection_does_not_overwrite_output(self):
        output = Path(self.temp.name) / "output.json"
        output.write_text("existing output")
        result = self.run_source("ε↑τ ≅ ε↑τ ≅ ε↑τ", output=output)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(output.read_text(), "existing output")

    def test_file_output_and_check_are_not_semantic_proofs(self):
        # These contradictory constraints parse; semantic validation is separate.
        source = "ε↑τ ≅ ε↑h ε↑h\nε↑τ ≅ ε↑h ε↑h ε↑h"
        check = self.run_source(source, "check")
        self.assertEqual(check.returncode, 0, check.stderr)
        self.assertIn("syntax valid", check.stdout)
        self.assertIn("semantics not checked", check.stdout)
        output = Path(self.temp.name) / "output.json"
        result = self.run_source(source, output=output)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(json.loads(output.read_text())["scopes"][0]["statements"]), 2)

    def test_round_trip_structural_ir(self):
        original = self.ir("A↑τ ≅ ε↑x\nA↓(t·τ) ≅ f↑τ\n\nε↑q")
        def side(terms):
            return " ".join(
                term["base"] + ("↑" if term["direction"] == 1 else "↓") +
                (f'({term["amount"]}·τ)' if "unit" in term else term["amount"])
                for term in terms
            )
        source = "\n\n".join("\n".join(
            side(statement["lhs"]) +
            (" ≅ " + side(statement["rhs"]) if statement["rhs"] is not None else "")
            for statement in scope["statements"]
        ) for scope in original["scopes"])
        self.assertEqual(self.ir(source), original)

    def test_binary_requires_explicit_legacy_command(self):
        raw = (ROOT / "inventions/n/bend/test/holds.n").read_bytes()
        self.assertNotEqual(self.run_source(raw, "check").returncode, 0)
        # The retained proof kernel can take longer than syntax checking.
        legacy = self.run_source(raw, "legacy-check", timeout=90)
        self.assertEqual(legacy.returncode, 0, legacy.stdout + legacy.stderr)
        self.assertIn("hold", legacy.stdout)

    def test_usage_errors(self):
        for args in ([], ["check"], ["transpile"], ["legacy-check"], ["--unknown"],
                     ["check", "a.n", "extra"], ["legacy-transpile", "a", "b", "c"]):
            with self.subTest(args=args):
                result = subprocess.run([str(self.binary), *args], cwd=ROOT, capture_output=True, text=True)
                self.assertEqual(result.returncode, 2)


if __name__ == "__main__":
    unittest.main()
