"""The public CLI must use Bend, preserve scope, and report semantic uncertainty."""

import argparse
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from inventions.n.bin import n
from inventions.n.canonical import compiler


def term(base, amount, direction=1):
    return {"base": base, "direction": direction, "amount": amount}


def statement(lhs, rhs, line=1):
    return {"line": line, "lhs": lhs, "rhs": rhs}


def program(*scopes):
    return {"version": 1, "scopes": [{"statements": scope} for scope in scopes]}


SIMPLE = program([statement([term("ε", "a")], [term("ε", "τ"), term("ε", "τ")])])


class CompilerWrapperTests(unittest.TestCase):
    def test_compile_text_passes_unmodified_source_to_bend(self):
        source = "ε↑a ≅ ε↑τ ε↑τ\n"

        def invoke(argv, **kwargs):
            self.assertEqual(argv[:3], ["/a/bend", str(ROOT / "inventions/n/bend/main.bend"), "transpile"])
            self.assertEqual(Path(argv[3]).read_text(), source)
            self.assertFalse(kwargs.get("shell", False))
            self.assertEqual(kwargs["cwd"], ROOT)
            Path(argv[4]).write_text(json.dumps(SIMPLE))
            return subprocess.CompletedProcess(argv, 0, "Bend informational banner", "")

        with patch.object(compiler, "find_bend", return_value="/a/bend"), patch.object(compiler.subprocess, "run", side_effect=invoke):
            self.assertEqual(compiler.compile_text(source), SIMPLE)

    def test_successful_process_without_ir_is_not_successful_compile(self):
        completed = subprocess.CompletedProcess([], 0, json.dumps(SIMPLE), "")
        with patch.object(compiler, "find_bend", return_value="/a/bend"), patch.object(compiler.subprocess, "run", return_value=completed):
            with self.assertRaisesRegex(compiler.CompileError, "without producing"):
                compiler.compile_text("ε↑a ≅ ε↑τ")

    def test_parser_failure_is_not_reinterpreted_in_python(self):
        completed = subprocess.CompletedProcess([], 1, "", "line 1: invalid token")
        with patch.object(compiler, "find_bend", return_value="/a/bend"), patch.object(compiler.subprocess, "run", return_value=completed):
            with self.assertRaisesRegex(compiler.CompileError, "invalid token"):
                compiler.compile_text("ε↑(a+b) ≅ ε↑c")

    def test_bad_compiler_json_is_rejected(self):
        for output in ("not-json", '{"version":true,"scopes":[]}', '{"version":1,"scopes":[]}'):
            with self.subTest(output=output):
                def invoke(argv, **kwargs):
                    Path(argv[4]).write_text(output)
                    return subprocess.CompletedProcess(argv, 0, "", "")
                with patch.object(compiler, "find_bend", return_value="/a/bend"), patch.object(compiler.subprocess, "run", side_effect=invoke):
                    with self.assertRaises(compiler.CompileError):
                        compiler.compile_text("ε↑a ≅ ε↑τ")

    def test_rendering_preserves_explicit_parameter_unit_and_repetition(self):
        source = statement([{**term("ε", "x"), "unit": "τ"}, term("ε", "x", -1)], [term("A", "τ")])
        self.assertEqual(compiler.render_statement(source), "ε↑(x·τ) ε↓x ≅ A↑τ")


class CliTests(unittest.TestCase):
    def run_cli(self, args, ir=SIMPLE):
        stdout, stderr = io.StringIO(), io.StringIO()
        with patch.object(n, "compile_file", return_value=ir), redirect_stdout(stdout), redirect_stderr(stderr):
            code = n.main(args)
        value = json.loads(stdout.getvalue()) if stdout.getvalue() else None
        return code, value, stderr.getvalue()

    def test_bindings_are_exact_and_never_evaluated(self):
        self.assertEqual(n.parse_binding("x=-1/3"), ("x", Fraction(-1, 3)))
        self.assertEqual(n.parse_binding("x=0.125"), ("x", Fraction(1, 8)))
        self.assertEqual(n.parse_binding("x=1e-2"), ("x", Fraction(1, 100)))
        self.assertEqual(n.parse_binding("B=e"), ("B", "e"))
        self.assertEqual(n.parse_binding("scale=1/2"), ("scale", Fraction(1, 2)))
        for value in ("x=1/0", "x=__import__('os').system('echo bad')", "x=nan", "x=inf", "x=2**5", "ε=2", "bad-name=2"):
            with self.subTest(value=value), self.assertRaises(argparse.ArgumentTypeError):
                n.parse_binding(value)

    def test_compile_is_ir_without_a_semantic_success_claim(self):
        code, result, error = self.run_cli(["compile", "example.n"])
        self.assertEqual(code, 0, error)
        self.assertEqual(result, SIMPLE)
        self.assertNotIn("status", result)

    def test_explain_displays_native_statement_and_generated_equation(self):
        code, result, error = self.run_cli(["explain", "example.n"])
        self.assertEqual(code, 0, error)
        scope = result["scopes"][0]
        self.assertEqual(scope["status"], "translated")
        self.assertEqual(scope["statements"][0]["statement"], "ε↑a ≅ ε↑τ ε↑τ")
        self.assertIn("a", scope["statements"][0]["residual_equals_zero"])

    def test_scopes_with_the_same_name_are_solved_independently(self):
        second = statement([term("ε", "a")], [term("ε", "τ")] * 3, 3)
        ir = program(SIMPLE["scopes"][0]["statements"], [second])
        code, result, error = self.run_cli(["solve", "example.n"], ir)
        self.assertEqual(code, 0, error)
        self.assertEqual(result["scopes"][0]["solutions"][0]["a"], "2")
        self.assertEqual(result["scopes"][1]["solutions"][0]["a"], "3")

    def test_multiplication_depends_on_parsed_relations(self):
        ir = program([
            statement([term("A", "τ")], [term("ε", "a")]),
            statement([term("A", "b")], [term("ε", "c")], 2),
        ])
        code, result, error = self.run_cli(["solve", "example.n", "--input", "a", "--input", "b"], ir)
        self.assertEqual(code, 0, error)
        self.assertEqual(result["scopes"][0]["solutions"][0]["c"], "a*b")

    def test_inconsistent_scope_has_nonzero_exit(self):
        ir = program([
            statement([term("ε", "τ")], [term("ε", "h")] * 2),
            statement([term("ε", "τ")], [term("ε", "h")] * 3, 2),
        ])
        code, result, error = self.run_cli(["solve", "example.n"], ir)
        self.assertEqual(code, 1, error)
        self.assertEqual(result["scopes"][0]["status"], "inconsistent")

    def test_underdetermined_scope_does_not_claim_success(self):
        ir = program([statement([term("A", "τ")], [term("ε", "a")])])
        code, result, error = self.run_cli(["solve", "example.n"], ir)
        self.assertEqual(code, 1, error)
        self.assertIn(result["scopes"][0]["status"], {"conditional", "underdetermined", "unresolved"})

    def test_negative_base_binding_cannot_be_explained_as_positive_real(self):
        ir = program([statement([term("B", "x")], [term("ε", "y")])])
        code, _, error = self.run_cli(["explain", "example.n", "--bind", "B=-2"], ir)
        self.assertEqual(code, 2)
        self.assertIn("domain", error)

    def test_metadata_typos_duplicate_inputs_and_invalid_scopes_are_errors(self):
        for args in (["--input", "z"], ["--input", "a", "--bind", "a=2"], ["--scope", "0"], ["--scope", "2"]):
            with self.subTest(args=args):
                code, result, error = self.run_cli(["solve", "example.n", *args])
                self.assertEqual(code, 2)
                self.assertIsNone(result)
                self.assertTrue(error)

    def test_compile_failure_preserves_existing_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, target = Path(tmp) / "source.n", Path(tmp) / "result.json"
            source.write_text("ε↑(a+b)")
            target.write_text("preserve me")
            with patch.object(n, "compile_file", side_effect=compiler.CompileError("invalid input")), redirect_stderr(io.StringIO()):
                self.assertEqual(n.main(["compile", str(source), "-o", str(target)]), 1)
            self.assertEqual(target.read_text(), "preserve me")

    def test_output_cannot_overwrite_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "source.n"
            source.write_text("ε↑a ≅ ε↑τ")
            with redirect_stderr(io.StringIO()):
                self.assertEqual(n.main(["compile", str(source), "-o", str(source)]), 2)
            self.assertEqual(source.read_text(), "ε↑a ≅ ε↑τ")


class ActualBendCliTests(unittest.TestCase):
    def test_actual_bend_compiles_then_solves_fraction(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "half.n"
            path.write_text("ε↑τ ≅ ε↑h ε↑h\n", encoding="utf-8")
            stdout, stderr = io.StringIO(), io.StringIO()
            with redirect_stdout(stdout), redirect_stderr(stderr):
                code = n.main(["solve", str(path)])
            self.assertEqual(code, 0, stderr.getvalue())
            self.assertEqual(json.loads(stdout.getvalue())["scopes"][0]["solutions"][0]["h"], "1/2")

    def test_actual_bend_rejects_coefficient_sugar(self):
        with self.assertRaises(compiler.CompileError):
            compiler.compile_text("ε↑(a+b) ≅ ε↑c\n")


if __name__ == "__main__":
    unittest.main()
