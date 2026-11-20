"""The Lean backend must state exactly the parsed scope and prove its amount form."""

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import n
from src.canonical import compiler, lean


def term(base, amount, direction=1, unit=None):
    result = {"base": base, "direction": direction, "amount": amount}
    if unit:
        result["unit"] = unit
    return result


def statement(lhs, rhs, line=1):
    return {"line": line, "lhs": lhs, "rhs": rhs}


def program(*scopes):
    return {"version": 1, "scopes": [{"statements": scope} for scope in scopes]}


MULTIPLY = program([
    statement([term("A", "τ")], [term("ε", "a")], 1),
    statement([term("A", "b")], [term("ε", "c")], 2),
])


def toolchain_available():
    try:
        compiler.find_bend()
        lean.lean_environment(ROOT)
    except (compiler.CompilerUnavailable, lean.LeanUnavailable):
        return False
    return True


class EmitterTests(unittest.TestCase):
    def test_real_reading_states_each_parsed_line_and_base_positivity(self):
        text = lean.emit_lean(MULTIPLY, namespace="NCanonical.T")
        self.assertIn("structure Scope1 (A a b c : ℝ) : Prop where", text)
        self.assertIn("  pos_A : 0 < A", text)
        self.assertIn("  line1 : A ^ (1 : ℝ) = Real.exp a", text)
        self.assertIn("  line2 : A ^ b = Real.exp c", text)
        self.assertIn("A↑τ ≅ ε↑a", text)  # the native statement stays above its Lean form

    def test_amount_form_is_stated_with_logarithms_and_carries_a_proof(self):
        text = lean.emit_lean(MULTIPLY, namespace="NCanonical.T")
        self.assertIn("theorem Scope1.amounts {A a b c : ℝ}", text)
        self.assertIn("((Real.log A : ℝ) = a) ∧", text)
        self.assertIn("((b * Real.log A : ℝ) = c) := by", text)
        self.assertIn("Real.rpow_def_of_pos hS.pos_A", text)
        for forbidden in ("sorry", "admit", "axiom"):
            self.assertNotIn(forbidden, text)

    def test_reverse_terms_negate_the_amount_not_the_base(self):
        ir = program([statement([term("ε", "a"), term("p", "s", -1)], [term("ε", "c")])])
        text = lean.emit_lean(ir, namespace="NCanonical.T")
        self.assertIn("line1 : Real.exp a * p ^ (-s) = Real.exp c", text)
        self.assertIn("(a - (s * Real.log p) : ℝ) = c", text)

    def test_inputs_stay_free_and_the_other_symbols_are_existential(self):
        text = lean.emit_lean(MULTIPLY, namespace="NCanonical.T", inputs=["a", "b"])
        self.assertIn("def Scope1.Consistent (a b : ℝ) : Prop :=", text)
        self.assertIn("  ∃ A c : ℝ, Scope1 A a b c", text)

    def test_domains_and_bindings_are_fields_not_new_syntax(self):
        text = lean.emit_lean(
            MULTIPLY, namespace="NCanonical.T",
            bindings={"a": Fraction(1, 2)}, domains={"A": ["prime"], "b": ["natural", "positive"]},
        )
        self.assertIn("dom_A_prime : ∃ nat : ℕ, Nat.Prime nat ∧ A = (nat : ℝ)", text)
        self.assertIn("dom_b_natural : ∃ nat : ℕ, b = (nat : ℝ)", text)
        self.assertIn("pos_b : 0 < b", text)
        self.assertIn("bind_a : a = (1 / 2 : ℝ)", text)

    def test_stated_positive_base_is_not_duplicated(self):
        text = lean.emit_lean(MULTIPLY, namespace="NCanonical.T", domains={"A": ["positive"]})
        self.assertEqual(text.count("pos_A : 0 < A"), 1)

    def test_amount_reading_keeps_whole_turns_and_requires_a_common_base(self):
        full = program([statement([term("ε", "τ")], [term("ε", "π"), term("ε", "π")])])
        text = lean.emit_lean(full, reading="amount", namespace="NCanonical.T")
        self.assertIn("line1 : (1 : ℝ) = (π + π : ℝ)", text)
        self.assertNotIn(".amounts", text)
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, reading="amount", namespace="NCanonical.T")

    def test_circle_reading_compares_endpoints_for_epsilon_only(self):
        turn = program([statement([term("ε", "τ")], [term("ε", "τ", -1)])])
        text = lean.emit_lean(turn, reading="circle", namespace="NCanonical.T")
        self.assertIn("Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ))", text)
        self.assertIn("Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℝ) : ℂ))", text)
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, reading="circle", namespace="NCanonical.T")

    def test_standalone_expression_is_a_value_not_a_claim(self):
        ir = program([statement([term("ε", "q")], None)])
        text = lean.emit_lean(ir, namespace="NCanonical.T")
        self.assertIn("def Scope1.value1 (q : ℝ) : ℝ :=", text)
        self.assertNotIn("structure Scope1", text)

    def test_letters_lean_reserves_are_quoted(self):
        ir = program([statement([term("ε", "λ")], [term("ε", "Σ"), term("ε", "ж")])])
        text = lean.emit_lean(ir, namespace="NCanonical.T")
        self.assertIn("structure Scope1 («Σ» «λ» «ж» : ℝ) : Prop where", text)

    def test_tau_base_and_bad_metadata_are_rejected(self):
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(program([statement([term("τ", "a")], [term("ε", "a")])]), namespace="NCanonical.T")
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, namespace="NCanonical.T", inputs=["z"])
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, namespace="NCanonical.T", inputs=["a"], bindings={"a": Fraction(2)})
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, namespace="bad namespace")
        with self.assertRaises(lean.LeanEmitError):
            lean.emit_lean(MULTIPLY, namespace="NCanonical.theorem")

    def test_a_given_namespace_is_nested_and_never_enters_an_existing_one(self):
        self.assertIn("namespace NCanonical.Real\n", lean.emit_lean(MULTIPLY, namespace="Real"))

    def test_whole_number_binder_cannot_capture_the_symbol_it_constrains(self):
        ir = program([statement([term("ε", "n")], [term("ε", "τ"), term("ε", "τ")])])
        text = lean.emit_lean(ir, namespace="NCanonical.T", domains={"n": ["natural"]})
        self.assertIn("dom_n_natural : ∃ nat : ℕ, n = (nat : ℝ)", text)

    def test_mathlib_notation_letters_are_quoted(self):
        ir = program([statement([term("ε", "ℝ")], [term("ε", "ℕ"), term("ε", "𝒫")])])
        text = lean.emit_lean(ir, namespace="NCanonical.T")
        self.assertIn("structure Scope1 («ℕ» «ℝ» «𝒫» : ℝ) : Prop where", text)

    def test_expression_only_scope_keeps_its_stated_facts(self):
        ir = program([statement([term("A", "x")], None)])
        text = lean.emit_lean(ir, namespace="NCanonical.T", domains={"x": ["natural"]},
                              bindings={"A": Fraction(2)})
        self.assertIn("structure Scope1 (A x : ℝ) : Prop where", text)
        self.assertIn("pos_A : 0 < A", text)
        self.assertIn("dom_x_natural", text)
        self.assertIn("bind_A : A = (2 : ℝ)", text)
        self.assertNotIn("theorem Scope1.amounts", text)

    def test_scope_selection_keeps_the_source_numbering(self):
        ir = program(MULTIPLY["scopes"][0]["statements"],
                     [statement([term("ε", "x")], [term("ε", "y")], 4)])
        text = lean.emit_lean(ir, namespace="NCanonical.T", scope=2)
        self.assertIn("structure Scope2 (x y : ℝ) : Prop where", text)
        self.assertNotIn("Scope1", text)

    def test_namespace_is_derived_from_the_source_name(self):
        self.assertEqual(lean.namespace_for(Path("rh-stages.n")), "NCanonical.RhStages")
        self.assertEqual(lean.namespace_for(Path("12.n")), "NCanonical.Source12")


class CliTests(unittest.TestCase):
    def run_cli(self, command, filename, *args):
        out, err = io.StringIO(), io.StringIO()
        with tempfile.TemporaryDirectory() as temp, redirect_stdout(out), redirect_stderr(err):
            source = Path(temp) / filename
            source.write_text("A↑τ ≅ ε↑a\nA↑b ≅ ε↑c\n", encoding="utf-8")
            code = n.main([command, str(source), *args])
        return code, out.getvalue(), err.getvalue()

    def test_bend_itself_transpiles_addition_with_right_hand_introductions(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Addition.n"
            output = Path(temp) / "Addition.lean"
            source.write_text("ε↑τ ε↑τ ≅ ε↑a\nε↑τ ε↑τ ε↑τ ≅ ε↑b\nε↑a ε↑b ≅ ε↑c\n", encoding="utf-8")
            result = subprocess.run(
                [compiler.find_bend(), str(ROOT / "src/bend/main.bend"), "--", "lean",
                 str(source), str(output), "--interpretation", "amount"],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            text = output.read_text(encoding="utf-8")
        self.assertIn("line1 : (1 + 1 : ℝ) = (a : ℝ)", text)
        self.assertIn("line2 : (1 + 1 + 1 : ℝ) = (b : ℝ)", text)
        self.assertIn("line3 : (a + b : ℝ) = (c : ℝ)", text)

    def test_lean_command_prints_lean_and_needs_no_sympy(self):
        code, out, _ = self.run_cli("lean", "example.n", "--input", "a", "--prime", "A")
        self.assertEqual(code, 0)
        self.assertIn("namespace NCanonical.Example", out)
        self.assertIn("dom_A_prime", out)

    def test_lean_command_reports_unknown_metadata(self):
        code, out, err = self.run_cli("lean", "example.n", "--natural", "z")
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("not found", err)

    def test_rejected_lean_gives_a_nonzero_exit(self):
        with patch("src.canonical.lean.check_lean", return_value=(False, "Generated.lean:1:0: error: no")):
            code, _, err = self.run_cli("lean", "example.n", "--check")
        self.assertEqual(code, 1)
        self.assertIn("rejected", err)


@unittest.skipUnless(toolchain_available(), "needs Bend 2 and the built pinned Mathlib")
class ToolchainTests(unittest.TestCase):
    def test_every_documented_example_transpiles_and_lean_proves_its_amount_form(self):
        sections = re.findall(r"^## (\d+)\. ([\s\S]*?)(?=^## |\Z)",
                              (ROOT / "research/EXAMPLES.md").read_text(encoding="utf-8"), re.M)
        scopes = ["\n".join(re.findall(r"```text\n(.*?)\n```", body, re.S)) for _, body in sections]
        self.assertEqual(len(scopes), 32)
        ir = compiler.compile_text("\n\n".join(scopes) + "\n")
        text = lean.emit_lean(ir, namespace="NCanonical.Examples")
        self.assertEqual(text.count("\nstructure Scope"), 32)
        self.assertEqual(text.count("\ntheorem Scope"), 32)
        accepted, messages = lean.check_lean(text, root=ROOT)
        self.assertTrue(accepted, messages)
        self.assertNotIn("sorry", messages)

    def test_lean_rejects_a_wrong_amount_form(self):
        ir = compiler.compile_text("ε↑τ ε↑τ ≅ ε↑a\n")
        text = lean.emit_lean(ir, namespace="NCanonical.Mutation")
        wrong = text.replace("(1 + 1 : ℝ) = a", "(1 + 1 + 1 : ℝ) = a")
        self.assertNotEqual(text, wrong)
        accepted, messages = lean.check_lean(text, root=ROOT)
        self.assertTrue(accepted, messages)
        accepted, messages = lean.check_lean(wrong, root=ROOT)
        self.assertFalse(accepted)
        self.assertIn("error", messages)

    def test_lean_accepts_domains_bindings_quoted_letters_and_the_other_readings(self):
        ir = compiler.compile_text("ε↑n ≅ ε↑τ ε↑τ\nℝ↑n ≅ ж↑τ\n\nε↑x ε↓t\n")
        text = lean.emit_lean(ir, namespace="NCanonical.Mixed", inputs=["ℝ"],
                              domains={"n": ["natural"], "ж": ["prime"]})
        accepted, messages = lean.check_lean(text, root=ROOT)
        self.assertTrue(accepted, messages)
        halves = compiler.compile_text("ε↑τ ≅ ε↑π ε↑π\n")
        for reading in ("amount", "circle"):
            accepted, messages = lean.check_lean(
                lean.emit_lean(halves, reading=reading, namespace="NCanonical.Halves"), root=ROOT)
            self.assertTrue(accepted, messages)

    def test_whole_number_domain_is_not_vacuous_for_the_symbol_named_n(self):
        ir = compiler.compile_text("ε↑τ ≅ ε↑n ε↑n\n")
        text = lean.emit_lean(ir, namespace="NCanonical.Half", domains={"n": ["natural"]})
        text += """
theorem NCanonical.Half.no_whole_half : ¬ NCanonical.Half.Scope1.Consistent := by
  rintro ⟨n, hS⟩
  obtain ⟨k, hk⟩ := hS.dom_n_natural
  have h := hS.amounts
  rw [hk] at h
  have h2 : (2 * k : ℝ) = 1 := by linarith
  have h3 : (2 * k : ℕ) = 1 := by exact_mod_cast h2
  omega
"""
        accepted, messages = lean.check_lean(text, root=ROOT)
        self.assertTrue(accepted, messages)


if __name__ == "__main__":
    unittest.main()
