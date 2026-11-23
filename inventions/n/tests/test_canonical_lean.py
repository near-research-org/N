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

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))

from inventions.n.bin import n
from inventions.n.canonical import compiler, lean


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
                [compiler.find_bend(), str(ROOT / "inventions/n/bend/main.bend"), "--", "lean",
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

    def test_lean_command_forwards_selected_result(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "A", "--then", "c")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.Graph (A : ℝ) (result : ℝ) : Prop", out)
        self.assertIn("∃ a b : ℝ, Scope1 A a b c", out)
        self.assertIn("∃! result : ℝ, Scope1.Graph A result", out)
        self.assertNotIn("Scope1.Limit", out)
        self.assertNotIn("Scope1.HasDerivative", out)
        self.assertNotIn("Scope1.Integral", out)
        self.assertNotIn("Scope1.SolvesODE", out)

    def test_lean_command_forwards_shrinking_input(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "a", "--then", "c",
                                      "--shrink", "a")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.Limit (target : ℝ) : Prop", out)
        self.assertIn("∀ᶠ a in 𝓝[>] (0 : ℝ)", out)

    def test_lean_command_forwards_differentiated_input(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "A", "--then", "c",
                                      "--differentiate", "A")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.HasDerivative (A : ℝ) (slope : ℝ) : Prop", out)
        self.assertIn("HasDerivAt family slope A", out)

    def test_lean_command_forwards_integrated_input(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "A", "--then", "c",
                                      "--integrate", "A")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.Integral (start finish : ℝ) (total : ℝ) : Prop", out)
        self.assertIn("IntervalIntegrable family volume start finish", out)

    def test_lean_command_forwards_ode_inputs(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "A", "--input", "a",
                                      "--then", "c", "--ode-state", "a", "--ode-time", "A")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.SolvesODE (times : Set ℝ) (trajectory : ℝ → ℝ)", out)
        self.assertIn("Scope1.Graph point (trajectory point) slope", out)

    def test_lean_command_forwards_implicit_slope(self):
        code, out, err = self.run_cli("lean", "example.n", "--input", "b", "--ode-slope", "b")
        self.assertEqual(code, 0, err)
        self.assertIn("def Scope1.SolvesODE", out)
        self.assertIn("Scope1.Consistent slope", out)
        self.assertNotIn("Scope1.Determines", out)

    def test_invalid_function_and_calculus_options_are_rejected(self):
        cases = [
            ("ε↑x ≅ ε↑y", ["--then", "z"], "not found"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "x"], "both an input and a result"),
            ("ε↑x ≅ ε↑y", ["--then", "y", "--then", "y"], "duplicate"),
            ("ε↑x", ["--then", "x"], "requires a comparison"),
            ("ε↑x ≅ ε↑y", ["--then", "y", "--shrink", "x"], "requires a given --input"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--shrink", "x"], "a --then result"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--shrink", "x", "--shrink", "x"],
             "only one --shrink"),
            ("ε↑x ≅ ε↑y\n\nε↑u ≅ ε↑v", ["--input", "x", "--then", "v", "--shrink", "x"],
             "a selected scope containing both"),
            ("ε↑x ≅ ε↑y", ["--then", "y", "--differentiate", "x"], "requires a given --input"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--differentiate", "x"], "a --then result"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--differentiate", "x", "--differentiate", "x"],
             "duplicate --differentiate"),
            ("ε↑x ≅ ε↑y\n\nε↑u ≅ ε↑v", ["--input", "x", "--then", "v", "--differentiate", "x"],
             "a selected scope containing both"),
            ("ε↑a ≅ ε↑s\n\nε↑b ≅ ε↑s", ["--input", "a", "--input", "b", "--then", "s",
                                        "--differentiate", "b", "--differentiate", "a"],
             "a selected scope containing both"),
            ("ε↑x ≅ ε↑y", ["--then", "y", "--integrate", "x"], "requires a given --input"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--integrate", "x"], "a --then result"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--integrate", "x", "--integrate", "x"],
             "only one --integrate"),
            ("ε↑x ≅ ε↑y\n\nε↑u ≅ ε↑v", ["--input", "x", "--then", "v", "--integrate", "x"],
             "a selected scope containing both"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--ode-time", "x"],
             "--ode-time requires --ode-state"),
            ("ε↑x ≅ ε↑y", ["--then", "y", "--ode-state", "x"], "requires a given --input"),
            ("ε↑x ε↑t ≅ ε↑y", ["--input", "x", "--input", "t", "--then", "y", "--ode-state", "x",
                                "--ode-time", "t", "--ode-time", "t"], "only one --ode-time"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--ode-state", "x", "--ode-time", "x"],
             "time must be distinct"),
            ("ε↑x ≅ ε↑y ε↑z", ["--input", "x", "--then", "y", "--then", "z", "--ode-state", "x"],
             "one --then slope per --ode-state"),
            ("ε↑x ≅ ε↑y\n\nε↑t ≅ ε↑z", ["--input", "x", "--input", "t", "--then", "y",
                                       "--ode-state", "x", "--ode-time", "t"], "a selected scope"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--ode-state", "x", "--ode-state", "x"],
             "duplicate --ode-state"),
            ("ε↑x ≅ ε↑y", ["--input", "x", "--then", "y", "--ode-slope", "x"],
             "--ode-slope and --then cannot be combined"),
            ("ε↑x ε↑y ≅ ε↑s", ["--input", "x", "--input", "y", "--input", "s",
                                "--ode-state", "x", "--ode-state", "y", "--ode-slope", "s"],
             "one --ode-slope per --ode-state"),
            ("ε↑x", ["--input", "x", "--ode-slope", "x"], "a selected scope with a comparison"),
        ]
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Result.n"
            output = Path(temp) / "Result.lean"
            for native, flags, message in cases:
                with self.subTest(flags=flags):
                    source.write_text(native + "\n", encoding="utf-8")
                    result = subprocess.run(
                        [compiler.find_bend(), str(ROOT / "inventions/n/bend/main.bend"), "--",
                         "lean", str(source), str(output), *flags],
                        capture_output=True, text=True, check=False,
                    )
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertFalse(output.exists())

    def test_lean_command_reports_unknown_metadata(self):
        code, out, err = self.run_cli("lean", "example.n", "--natural", "z")
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("not found", err)

    def test_rejected_lean_gives_a_nonzero_exit(self):
        with patch("inventions.n.canonical.lean.check_lean", return_value=(False, "Generated.lean:1:0: error: no")):
            code, _, err = self.run_cli("lean", "example.n", "--check")
        self.assertEqual(code, 1)
        self.assertIn("rejected", err)


@unittest.skipUnless(toolchain_available(), "needs Bend 2 and the built pinned Mathlib")
class ToolchainTests(unittest.TestCase):
    def test_conjecture_arrows_supply_the_sign_of_positive_turn_sizes(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Unit.conjecture.n"
            # The first comparison gives the Roman numeral I its unit size.
            path.write_text("ε↑τ ≅ ε↑I\nε↑a ε↑I ≅ ε↑b\nε↑b ε↓I ≅ ε↑a\n", encoding="utf-8")
            generated = lean.emit_source(path, reading="amount")
        proof = generated.split("theorem Scope1.proves_line3", 1)[1]
        self.assertIn("(pos_I : 0 < I)", proof)
        self.assertIn("(pos_a : 0 < a)", proof)
        self.assertIn("(pos_b : 0 < b)", proof)
        self.assertIn("(line1 : (1 : ℝ) = (I : ℝ))", proof)
        self.assertIn("(b - I : ℝ) = (a : ℝ)", proof)
        checked, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(checked, messages)

    def test_lean_rectangle_statement_round_trips_into_an_independent_n_proof(self):
        original = ROOT / "experiments/math/canonical/proof-reuse/RectanglePaths.conjecture.n"
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            source = temp / "Original.lean"
            source.write_text(lean.emit_source(original, namespace="RoundTrip"), encoding="utf-8")
            text, reading = lean.lean_to_n("NCanonical.RoundTrip.Scope1.proves_line5", source=source)
            self.assertEqual(reading, "real")
            self.assertEqual(len(text.splitlines()), 5)
            conjecture = temp / "Rectangle.conjecture.n"
            conjecture.write_text(text, encoding="utf-8")
            generated = lean.emit_source(conjecture, reading=reading)
        self.assertEqual(generated.count("-- N selected "), 4)
        checked, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(checked, messages)

    def test_n_power_with_epsilon_exponent_round_trips_through_lean(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            original = temp / "Power.conjecture.n"
            original.write_text("A↑ε ≅ ε↑x\nε↑x ≅ A↑ε\n", encoding="utf-8")
            emitted = temp / "Power.lean"
            emitted.write_text(lean.emit_source(original, namespace="Power"), encoding="utf-8")
            conjecture, reading = lean.lean_to_n("NCanonical.Power.Scope1.proves_line2", source=emitted)
            self.assertEqual(reading, "real")
            self.assertEqual(conjecture, "a↑ε ≅ ε↑b\nε↑b ≅ a↑ε\n")
            original.write_text(conjecture, encoding="utf-8")
            rebuilt = lean.emit_source(original, namespace="RebuiltPower")
        self.assertIn("(pos_a : 0 < a)", rebuilt)
        checked, messages = lean.check_lean(rebuilt, root=ROOT)
        self.assertTrue(checked, messages)

    def test_native_declarations_survive_with_only_n_sources(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp)
            original = base / "Original.lean"
            original.write_text(
                "import Mathlib\n"
                "noncomputable def turnFraction : ℝ := 3 / 4\n"
                "theorem nativeChain {α : Sort u} (a b c d : α) "
                "(h : a = b) (i : c = b) (j : c = d) : a = d := (h.trans i.symm).trans j\n"
                "def nativeFalse : Prop := ∀ {α : Type} (a b : α), a = b\n")
            native = base / "native"
            native.mkdir()
            for target, filename, expected in (
                ("turnFraction", "Fraction.n", "subdivision"),
                ("nativeChain", "Chain.conjecture.n", "equality"),
                ("nativeFalse", "False.conjecture.n", "equality"),
            ):
                source, reading, metadata = lean.lean_to_n_bundle(target, source=original)
                self.assertEqual(reading, expected)
                self.assertIsNone(metadata)
                n.write_lean_import(source, metadata, native / filename)
            self.assertEqual(sorted(p.suffix for p in native.iterdir()), [".n"] * 3)
            self.assertEqual((native / "Fraction.n").read_text(),
                "ε↑τ ε↑τ ε↑τ ≅ ε ↑ turnFraction ε ↑ turnFraction ε ↑ turnFraction ε ↑ turnFraction\n")
            self.assertEqual(len((native / "Chain.conjecture.n").read_text().strip().split("\n\n")), 4)
            self.assertNotIn("nativeChain", (native / "Chain.conjecture.n").read_text())
            chain = lean.emit_source(native / "Chain.conjecture.n", namespace="NativeChain")
            checked, log = lean.check_lean(chain + """
example {α : Sort u} (a b c d : α) (h : a = b) (i : c = b) (j : c = d) : a = d :=
  NCanonical.NativeChain.Scope4.proves_equality a b c d h i j
""", root=ROOT)
            self.assertTrue(checked, log)
            fraction = lean.emit_source(native / "Fraction.n", namespace="NativeFraction")
            checked, log = lean.check_lean(fraction + """
example : NCanonical.NativeFraction.«NAmount.turnFraction» = (3 / 4 : ℝ) := by
  norm_num [NCanonical.NativeFraction.«NAmount.turnFraction»]
""", root=ROOT)
            self.assertTrue(checked, log)
            wrong = lean.emit_source(native / "False.conjecture.n")
            self.assertNotIn("theorem Scope1.proves_equality", wrong)
            checked, _ = lean.check_lean(wrong, root=ROOT)
            self.assertFalse(checked)

    def test_core_only_module_and_real_function_bodies(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            core = directory / "CoreOnly.lean"
            core.write_text(
                "theorem reverseChain {α : Sort u} (x y z : α) (h : x = y) (k : y = z) : z = x := "
                "(h.trans k).symm\n")
            source, reading, metadata = lean.lean_to_n_bundle("reverseChain", source=core)
            self.assertEqual(reading, "equality")
            self.assertIsNone(metadata)
            proof = directory / "Chain.n"
            n.write_lean_import(source, None, proof)
            emitted = lean.emit_source(proof, namespace="Pure")
            ok, log = lean.check_lean(emitted + """
example {α : Sort u} (x y z : α) (h : x = y) (k : y = z) : z = x :=
  NCanonical.Pure.Scope3.proves_equality x y z h k
""", root=ROOT)
            self.assertTrue(ok, log)
            definitions = directory / "Offset.lean"
            definitions.write_text("import Mathlib\ndef offset (x y : ℝ) := x + x - y + 3\n"
                                   "def keepSecond (_x y : ℝ) := y\n")
            for name, value in (("offset", "x + x - y + 3"), ("keepSecond", "y")):
                source, reading, metadata = lean.lean_to_n_bundle(name, source=definitions)
                self.assertEqual(reading, "observation")
                self.assertIsNone(metadata)
                native = directory / "Function.n"
                n.write_lean_import(source, None, native)
                emitted = lean.emit_source(native, namespace="Recovered")
                ok, log = lean.check_lean(emitted + f"""
example (x y : ℝ) : NCanonical.Recovered.Scope1.amountValue1 x y = {value} := by
  unfold NCanonical.Recovered.Scope1.amountValue1
  ring
""", root=ROOT)
                self.assertTrue(ok, log)

    def test_positive_count_observation_checks_at_every_natural_index(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Counts.lean"
            original.write_text("def sumSteps (x y : Nat) := x + y + 2\n"
                                "def divideState (n : Nat) := Nat.rec (motive := fun _ => Nat) 2 (fun _ p => p / 2) n\n")
            body, reading, metadata = lean.lean_to_n_bundle("sumSteps", source=original)
            self.assertEqual(reading, "observation")
            self.assertIsNone(metadata)
            native = directory / "Count.n"
            n.write_lean_import(body, None, native)
            emitted = lean.emit_source(native, namespace="Count")
            checked, log = lean.check_lean(emitted + """
example (x y : Nat) : NCanonical.Count.Scope1.countValue1 x y = x + y + 2 := by
  unfold NCanonical.Count.Scope1.countValue1
  omega
""", root=ROOT)
            self.assertTrue(checked, log)
            with self.assertRaisesRegex(lean.LeanEmitError, "outside the N importer's supported fragment"):
                lean.lean_to_n_bundle("divideState", source=original)

    def test_nat_recursor_preserves_arbitrary_dependent_states(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            native = directory / "Counts.n"
            body, reading, metadata = lean.lean_to_n_bundle("Nat.rec")
            self.assertEqual(reading, "countRecursor")
            self.assertEqual(body, "ε↑a ε↑τ ≅ ε↑b\n")
            self.assertIsNone(metadata)
            n.write_lean_import(body, None, native)
            emitted = lean.emit_source(native, namespace="CountRule")
            checked, log = lean.check_lean(emitted + """
example (P : Nat → Sort u) (base : P 0) (step : ∀ n, P n → P n.succ) (n : Nat) :
    NCanonical.CountRule.Scope1.recurse P base step n = Nat.rec (motive := P) base step n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step n) ih
example (P : Nat → Prop) (base : P 0) (step : ∀ n, P n → P n.succ) : ∀ n, P n :=
  NCanonical.CountRule.Scope1.recurse P base step
""", root=ROOT)
            self.assertTrue(checked, log)

    def test_nat_rec_round_trip_at_every_index(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Original.lean"
            declarations = {
                "naturalStep": ("Nat", "1", "previous + previous + index", "recCount"),
                "doubleState": ("ℝ", "1", "previous + previous", "recAmount"),
                "signedState": ("ℝ", "0", "previous - (index : ℝ)", "recAmount"),
            }
            definitions = {"import": "import Mathlib\n"}
            for name, (domain, seed, step, _) in declarations.items():
                definitions[name] = (f"noncomputable def {name} (n : Nat) : {domain} := "
                    f"Nat.rec (motive := fun _ => {domain}) {seed} (fun index previous => {step}) n\n")
            original.write_text("".join(definitions.values()))
            for name, (_, _, _, view) in declarations.items():
                with self.subTest(name=name):
                    body, reading, metadata = lean.lean_to_n_bundle(name, source=original)
                    self.assertEqual(reading, "recurrence")
                    self.assertIsNone(metadata)
                    self.assertEqual(body.splitlines()[1], "ε↑a ε↑τ ≅ ε↑b")
                    native = directory / "Recovered.n"
                    n.write_lean_import(body, None, native)
                    emitted = lean.emit_source(native, namespace="Recovered")
                    proof = f"""
{definitions[name]}
example (n : Nat) : NCanonical.Recovered.Scope1.{view} n = {name} n := by
  induction n with
  | zero => rw [NCanonical.Recovered.Scope1.{view}_zero]; simp [{name}]
  | succ n ih =>
    rw [NCanonical.Recovered.Scope1.{view}_succ, ih]
    dsimp only [NCanonical.Recovered.Scope1.{view}Step, {name}, Nat.rec] <;> first | omega | ring
"""
                    checked, log = lean.check_lean(emitted + proof, root=ROOT)
                    self.assertTrue(checked, log)
                    self.assertIn(f"{view}_induction", emitted)

    def test_count_products_recover_factorial_and_repeated_squaring(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Squares.lean"
            original.write_text("def squares (n : Nat) := Nat.rec (motive := fun _ => Nat) "
                                "2 (fun _ previous => previous * previous) n\n")
            fact, _, fact_meta = lean.lean_to_n_bundle("Nat.factorial")
            square, _, square_meta = lean.lean_to_n_bundle("squares", source=original)
            original.unlink()
            self.assertIsNone(fact_meta)
            self.assertIsNone(square_meta)
            probes = (
                ("Factorial", fact, """
open Finset
private theorem recovered_factorial (n : Nat) : NCanonical.Factorial.Scope1.recCount n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [NCanonical.Factorial.Scope1.recCount_succ, Nat.factorial_succ, ih]; rfl

example (n : Nat) : Complex.Gamma ((n : ℂ) + 1) = (NCanonical.Factorial.Scope1.recCount n : ℂ) := by
  rw [recovered_factorial, Complex.Gamma_nat_eq_factorial]

example (n : Nat) : (∑ k ∈ range n, k * NCanonical.Factorial.Scope1.recCount k) + 1 =
    NCanonical.Factorial.Scope1.recCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, NCanonical.Factorial.Scope1.recCount_succ]
    change _ = (n + 1) * NCanonical.Factorial.Scope1.recCount n
    rw [Nat.add_mul, Nat.one_mul, ← ih]
    ring

example (n p : Nat) :
    NCanonical.Factorial.Scope1 (Real.exp ((n : ℝ) + 2)) ((n : ℝ) + 1) ((n : ℝ) + 2)
      ((p : ℝ) + 1) (((n : ℝ) + 1) * p + 1) := by
  constructor
  · exact Real.exp_pos _
  · rw [← Real.exp_add]; congr 1 <;> ring
  · simp
  · simp only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1 <;> ring
"""),
                ("Squares", square, """
example (n : Nat) : NCanonical.Squares.Scope1.recCount n = 2 ^ (2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [NCanonical.Squares.Scope1.recCount_succ, ih]
    simp only [NCanonical.Squares.Scope1.recCountStep, pow_succ (2 : Nat) n, Nat.mul_two, pow_add]
"""),
            )
            for name, source, proof in probes:
                native = directory / f"{name}.n"
                native.write_text(source)
                emitted = lean.emit_source(native, namespace=name)
                self.assertIn("recCountStep_of_scope", emitted)
                checked, log = lean.check_lean(emitted + proof, root=ROOT)
                self.assertTrue(checked, log)
            native.write_text(square.replace("ε↑τ ε↑τ ≅", "ε↑τ ≅"))
            self.assertNotIn(".recCountStep", lean.emit_source(native, namespace="Changed"))

    def test_typed_fallback_preserves_unrestricted_real_power(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Outside.lean"
            source.write_text("import Mathlib\n\ndef powerProbe (a x : ℝ) := @Eq.refl ℝ (a ^ x)\n",
                              encoding="utf-8")
            text, reading, metadata = lean.lean_to_n_bundle("powerProbe", source=source)
            self.assertEqual(reading, "typed")
            conjecture = Path(temp) / "Unrestricted.n"
            n.write_lean_import(text, metadata, conjecture)
            emitted = lean.emit_source(conjecture, namespace="Unrestricted")
            checked, messages = lean.check_lean(emitted + """
example : NCanonical.Unrestricted.Scope1.statement ↔ (∀ a x : ℝ, a ^ x = a ^ x) :=
  Iff.rfl
""", root=ROOT)
            self.assertTrue(checked, messages)

    def test_stored_typed_scope_is_reused_on_a_distinct_conjecture(self):
        from inventions.n.canonical.typed_library import build_index
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            catalog = directory / ".n-lean-catalog"
            name = "List.reverse_reverse"
            original = lean.lean_to_n_bundle(name)
            records = directory / "records"
            row = original[2].splitlines()[1]
            records.write_text("D\t" + row + "\n")
            coverage = lean.MathlibCoverage(0, 0, 0, 0, 1, 0, 0)
            build_index(catalog, records, [], coverage)
            with patch.object(lean, "extract_comparisons", side_effect=AssertionError("unexpected Lean read")):
                self.assertEqual(lean.lean_to_n_bundle(name, catalog=catalog), original)
            goals = directory / "Goals.lean"
            goals.write_text(
                "import Mathlib\n"
                "def Goal : Prop := ∀ xs : List Nat, 17 :: xs = (17 :: xs).reverse.reverse\n"
                "def Wrong : Prop := ∀ xs : List Nat, 18 :: xs = (17 :: xs).reverse.reverse\n")
            for decl, expected in (("Goal", True), ("Wrong", False)):
                body, _, scope = lean.lean_to_n_bundle(decl, source=goals)
                path = directory / (decl + ".conjecture.n")
                n.write_lean_import(body, scope, path)
                emitted = lean.emit_source(path)
                ok, log = lean.check_lean(emitted, root=ROOT)
                self.assertEqual(ok, expected, log)
                self.assertIn("N applied List.reverse_reverse" if expected else "no checked application", log)

    def test_typed_compound_scope_preserves_grouping_and_directions(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            source = directory / "Mixed.lean"
            source.write_text("import Mathlib\n"
                              "def Mixed : Prop := ∀ xs : List Nat, "
                              "(xs.reverse = xs ∨ (xs = [] ↔ xs.length = 0)) ∧ xs = xs\n")
            body, reading, metadata = lean.lean_to_n_bundle("Mixed", source=source)
            self.assertEqual(reading, "typed")
            self.assertEqual(body.count("≅"), 4)
            native = directory / "Mixed.n"
            n.write_lean_import(body, metadata, native)
            emitted = lean.emit_source(native, namespace="Grouping")
            checked, log = lean.check_lean(source.read_text() + emitted.removeprefix("import Mathlib")
                + "\nexample : NCanonical.Grouping.Scope1.statement = Mixed := rfl\n", root=ROOT)
            self.assertTrue(checked, log)
            changed = "import Mathlib\ndef Mixed : Prop := False\n"
            checked, log = lean.check_lean(changed + emitted.removeprefix("import Mathlib"), root=ROOT)
            self.assertFalse(checked)
            self.assertIn("reconstructed N scope differs", log)

    def test_exists_round_trips_shared_and_dependent_witnesses(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            source = directory / "Witnesses.lean"
            premise = "∀ {α : Type u}, ∃ f : α → α, Function.Bijective f ∧ ∀ x, f x = x"
            source.write_text("import Mathlib\nuniverse u\ndef Labeling : Prop := " + premise +
                              "\ntheorem witnessProof : Labeling.{u} := "
                              "fun {α} => ⟨id, Function.bijective_id, fun _ => rfl⟩\n")
            body, reading, metadata = lean.lean_to_n_bundle("witnessProof", source=source)
            self.assertEqual(reading, "typed")
            self.assertEqual(body.count("≅"), 3)
            path = directory / "Labeling.conjecture.n"
            n.write_lean_import(body, metadata, path)
            emitted = lean.emit_source(path, namespace="Scoped")
            result = source.read_text() + emitted.removeprefix("import Mathlib")
            checked, log = lean.check_lean(result +
                "\nexample : Labeling.{u} := NCanonical.Scoped.Scope1.proves_exists\n"
                "example : NCanonical.Scoped.Scope1.statement.{u} = Labeling.{u} := rfl\n", root=ROOT)
            self.assertTrue(checked, log)
            library = directory / "Original.n"
            n.write_lean_import(body, metadata, library)
            goal_text, _, goal_metadata = lean.lean_to_n_bundle("Labeling", source=source)
            n.write_lean_import(goal_text, goal_metadata, path)
            routed = source.read_text() + lean.emit_source(path, namespace="Search").removeprefix("import Mathlib")
            checked, log = lean.check_lean(routed +
                "\nexample : Labeling.{u} := NCanonical.Search.Scope1.proves_exists\n", root=ROOT)
            self.assertTrue(checked, log)
            self.assertIn("N applied witnessProof", log)
            # Keep the same domains and move the function outside the existential.
            wrong = "∀ {α : Type u} (f : α → α), Function.Bijective f ∧ ∀ x, f x = x"
            changed = result.replace(premise, wrong).replace(
                "theorem witnessProof : Labeling.{u} := fun {α} => ⟨id, Function.bijective_id, fun _ => rfl⟩",
                "def witnessProof : Prop := Labeling.{u}")
            checked, log = lean.check_lean(changed, root=ROOT)
            self.assertFalse(checked)
            self.assertIn("reconstructed N scope differs", log)

    def test_typed_import_round_trips_universes_and_nested_function_applications(self):
        with tempfile.TemporaryDirectory() as temp:
            text, reading, metadata = lean.lean_to_n_bundle("List.reverse_reverse")
            self.assertEqual(reading, "typed")
            self.assertEqual(text, "ε ↑ reverse_lhs ≅ ε ↑ rhs\n")
            conjecture = Path(temp) / "Reverse.n"
            n.write_lean_import(text, metadata, conjecture)
            emitted = lean.emit_source(conjecture, namespace="Reverse")
            checked, messages = lean.check_lean(emitted + """
example {α : Type u} (xs : List α) : xs.reverse.reverse = xs :=
  NCanonical.Reverse.Scope1.proves_equality xs
""", root=ROOT)
            self.assertTrue(checked, messages)

            conjecture.write_text(text.replace("reverse_lhs", "other"), encoding="utf-8")
            with self.assertRaisesRegex(compiler.CompileError, "differs from its imported scope"):
                lean.emit_source(conjecture)

    def test_lean_order_round_trip_uses_existing_n_scopes(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            original = temp / "Order.lean"
            original.write_text(
                "import Mathlib\n\n"
                "def orderProbe (a : ℝ) (_ha : 0 < a) : a ≤ a := le_rfl\n",
                encoding="utf-8",
            )
            text, reading, order = lean.lean_to_n_bundle("orderProbe", source=original)
            self.assertEqual(reading, "amount")
            self.assertEqual(text, "ε↑a ≅ ε↑a\n\nε↑a ε↓a ≅ ε ↑ step1\n")
            self.assertIsNotNone(order)
            conjecture = temp / "Order.conjecture.n"
            n.write_lean_import(text, order, conjecture)
            generated = lean.emit_source(conjecture, namespace="OrderedProbe")
            self.assertIn("∃ h : ℝ, 0 < h ∧ b - a = h", generated)
            self.assertIn("(a : ℝ) ≤ (a : ℝ)", generated)
            checked, messages = lean.check_lean(generated, root=ROOT)
            self.assertTrue(checked, messages)
            rebuilt = temp / "Rebuilt.lean"
            rebuilt.write_text(generated, encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.OrderedProbe.Scope1.proves_line1", source=rebuilt)
            self.assertEqual(text, again)
            conjecture.write_text("ε↑a ≅ ε↑a\n", encoding="utf-8")
            with self.assertRaisesRegex(compiler.CompileError, "differs from its imported scope"):
                lean.emit_source(conjecture)

    def test_equivalence_uses_both_directions_and_rebuilds_one_theorem(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Reciprocal.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem reciprocal₁ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :\n"
                "    1 / a < 1 / b ↔ b < a := one_div_lt_one_div ha hb\n",
                encoding="utf-8",
            )
            (directory / ".n-lean-catalog").write_text(
                "one_div_lt_one_div\tamount\tRIIIabIPaPb\t+1.a.!.*<+1.b.!.*|+b<+a\n", encoding="utf-8")
            text, reading, metadata = lean.lean_to_n_bundle("reciprocal₁", source=original)
            self.assertEqual(reading, "amount")
            self.assertEqual(len(text.strip().split("\n\n")), 2)
            self.assertNotIn("↔", text)
            conjecture = directory / "Reciprocal.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture, namespace="Directions")
            self.assertEqual(generated.count("-- N applied Lean theorem one_div_lt_one_div"), 2)
            self.assertIn(").mp ", generated)
            self.assertIn(").mpr ", generated)
            self.assertIn("exact Iff.intro", generated)
            rebuilt = directory / "Directions.lean"
            rebuilt.write_text(generated, encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.Directions.Scope1.proves_iff", source=rebuilt)
            self.assertEqual(again, text)

    def test_conjunction_preserves_shared_givens_and_projects_independent_parameters(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Both.lean"
            definitions = (
                "theorem twoFacts (a b c : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)\n"
                "    (_h : c < c + 1) : a + c = c + a ∧ b * c = c * b := ⟨add_comm _ _, mul_comm _ _⟩\n"
            )
            original.write_text("import Mathlib\n" + definitions, encoding="utf-8")
            text, _, metadata = lean.lean_to_n_bundle("twoFacts", source=original)
            (directory / ".n-lean-catalog").write_text(metadata.removeprefix(lean.SCOPE_HEADER), encoding="utf-8")
            conjecture = directory / "Both.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture, namespace="Components")
            self.assertIn("exact And.intro", generated)
            self.assertEqual(generated.count("-- N applied Lean theorem twoFacts"), 2)
            self.assertIn(").1", generated)
            self.assertIn(").2", generated)
            self.assertIn("((1 : ℝ))", generated)
            rebuilt = directory / "Components.lean"
            rebuilt.write_text(generated.replace("import Mathlib", "import Mathlib\n" + definitions, 1), encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.Components.Scope1.proves_and", source=rebuilt)
            self.assertEqual(again, text)

    def test_one_valid_direction_cannot_certify_an_equivalence(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            record = directory / "statement.tsv"
            row = "oneDirection\tamount\taPa\t+a<+a|+a~+a\n"
            record.write_text(row, encoding="utf-8")
            conjecture = directory / "False.conjecture.n"
            command = [compiler.find_bend(), str(ROOT / "inventions/n/bend/main.bend"), "--", "from-lean", str(record), str(conjecture)]
            subprocess.run(command, cwd=ROOT, check=True, capture_output=True)
            companion = Path(str(conjecture) + ".scope")
            self.assertEqual(companion.read_text(encoding="utf-8"), lean.SCOPE_HEADER + row)
            checked, messages = lean.check_lean(lean.emit_source(conjecture), root=ROOT)
            self.assertFalse(checked)
            self.assertIn("error:", messages)
            record.write_text("reflexive\tamount\taPa\t+a=+a\n", encoding="utf-8")
            subprocess.run(command, cwd=ROOT, check=True, capture_output=True)
            self.assertFalse(companion.exists())
            previous = conjecture.read_text(encoding="utf-8")
            companion.write_text("user data\n", encoding="utf-8")
            record.write_text(row, encoding="utf-8")
            self.assertNotEqual(subprocess.run(command, cwd=ROOT, capture_output=True).returncode, 0)
            self.assertEqual(companion.read_text(encoding="utf-8"), "user data\n")
            self.assertEqual(conjecture.read_text(encoding="utf-8"), previous)

    def test_disequality_and_negated_order_reuse_the_existing_gap_scopes(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Negated.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem negated (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (h : a ≠ b) :\n"
                "    (¬ a < b) ↔ ¬ a ≤ b := by\n"
                "  simp only [not_lt, not_le]\n"
                "  exact ⟨fun hba => lt_of_le_of_ne hba h.symm, le_of_lt⟩\n",
                encoding="utf-8",
            )
            (directory / ".n-lean-catalog").write_text(
                "lt_of_le_of_ne\tamount\tRIabHH\t+a~+b;+a#+b;+a<+b\n"
                "le_of_lt\tamount\tRIabH\t+a<+b;+a~+b\n", encoding="utf-8")
            text, _, metadata = lean.lean_to_n_bundle("negated", source=original)
            self.assertIn("ε↑b ε↓a ≅ ε ↑ step1", text)
            self.assertIn("ε↑a ε↓b ≅ ε ↑ step1", text)
            conjecture = directory / "Negated.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture, namespace="Negated")
            rebuilt = directory / "RoundTrip.lean"
            rebuilt.write_text(generated, encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.Negated.Scope1.proves_iff", source=rebuilt)
            self.assertEqual(again, text)

    def test_spelled_out_weak_order_reuses_its_existing_n_scopes(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "WeakOrder.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem weak (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (h : a ≤ b) : a ≤ b := h\n"
                "theorem spelled (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (h : a ≤ b) :\n"
                "    a < b ∨ a = b := lt_or_eq_of_le h\n"
                "theorem flipped (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (h : a ≤ b) :\n"
                "    b = a ∨ a < b := (le_iff_eq_or_lt.mp h).imp_left Eq.symm\n"
                "theorem equivalence (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) :\n"
                "    a ≤ b ↔ a < b ∨ a = b := le_iff_lt_or_eq\n",
                encoding="utf-8",
            )
            plain, _, _ = lean.lean_to_n_bundle("weak", source=original)
            for name in ("spelled", "flipped"):
                text, _, metadata = lean.lean_to_n_bundle(name, source=original)
                self.assertEqual(text, plain)
                conjecture = directory / "Order.conjecture.n"
                n.write_lean_import(text, metadata, conjecture)
                generated = lean.emit_source(conjecture)
                self.assertIn(" ∨ ", generated.split("theorem Scope1.proves_line2", 1)[1].split(" := by", 1)[0])
                checked, messages = lean.check_lean(generated, root=ROOT)
                self.assertTrue(checked, messages)

            text, _, metadata = lean.lean_to_n_bundle("equivalence", source=original)
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture, namespace="WeakEquivalence")
            rebuilt = directory / "Rebuilt.lean"
            rebuilt.write_text(generated + "\nexample (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : "
                               "a ≤ b ↔ a < b ∨ a = b := @NCanonical.WeakEquivalence.Scope1.proves_iff a b ha hb\n",
                               encoding="utf-8")
            again, _, new_metadata = lean.lean_to_n_bundle("NCanonical.WeakEquivalence.Scope1.proves_iff", source=rebuilt)
            self.assertEqual(again, text)
            self.assertIn(",or", new_metadata)

    def test_disjunctive_givens_and_goals_use_checked_branch_evidence(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            original = directory / "Alternatives.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem soften (a b c d e f : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)\n"
                "    (_hd : 0 < d) (_he : 0 < e) (_hf : 0 < f) (h : (a < b ∨ c < d) ∨ e < f) :\n"
                "    a ≤ b ∨ c ≤ d ∨ e ≤ f := by\n"
                "  rcases h with (hab | hcd) | hef\n"
                "  · exact Or.inl hab.le\n  · exact Or.inr (Or.inl hcd.le)\n  · exact Or.inr (Or.inr hef.le)\n",
                encoding="utf-8",
            )
            (directory / ".n-lean-catalog").write_text("le_of_lt\tamount\tRIabH\t+a<+b;+a~+b\n", encoding="utf-8")
            text, _, metadata = lean.lean_to_n_bundle("soften", source=original)
            conjecture = directory / "Cases.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture, namespace="Alternatives")
            self.assertEqual(generated.count("refine Or.elim line1"), 2)
            self.assertIn("refine Or.inl", generated)
            self.assertIn("refine Or.inr", generated)
            rebuilt = directory / "Rebuilt.lean"
            rebuilt.write_text(generated, encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.Alternatives.Scope1.proves_line2", source=rebuilt)
            self.assertEqual(again, text)

    def test_a_catalog_disjunction_cannot_supply_one_arbitrary_arm(self):
        with tempfile.TemporaryDirectory() as temp:
            directory = Path(temp)
            (directory / ".n-lean-catalog").write_text("lt_or_ge\tamount\tRIab\t+a<+b,+b~+a,or\n", encoding="utf-8")
            conjecture = directory / "Reject.conjecture.n"
            record = directory / "record.tsv"
            record.write_text("wrong\tamount\tabcdPaPbPcPdH\t+a<+b,+c<+d,or;+a<+b\n", encoding="utf-8")
            subprocess.run([compiler.find_bend(), str(ROOT / "inventions/n/bend/main.bend"), "--", "from-lean",
                            str(record), str(conjecture)], cwd=ROOT, check=True, capture_output=True)
            checked, messages = lean.check_lean(lean.emit_source(conjecture), root=ROOT)
            self.assertFalse(checked)
            self.assertIn("error:", messages)

    def test_lean_product_round_trip_expands_existing_multiplication_scopes(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            original = temp / "Product.lean"
            original.write_text(
                "import Mathlib\n\n"
                "def productProbe (a b c : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)\n"
                "    (h : a * b = c) : a * b + a = c + a := congrArg (· + a) h\n",
                encoding="utf-8",
            )
            text, reading, metadata = lean.lean_to_n_bundle("productProbe", source=original)
            self.assertEqual(reading, "amount")
            self.assertIn("ε↑a ≅ base1l_1_1 ↑ τ", text)
            self.assertIn("base1l_1_1 ↑ b ≅ ε ↑ product1l_1_1", text)
            self.assertNotIn("*", text)
            conjecture = temp / "Product.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            self.assertTrue((temp / "Product.conjecture.n.scope").is_file())
            generated = lean.emit_source(conjecture, namespace="ProductProbe")
            self.assertIn("theorem NProduct.multiply_iff", generated)
            self.assertIn("(a) * (b)", generated)
            checked, messages = lean.check_lean(generated, root=ROOT)
            self.assertTrue(checked, messages)
            rebuilt = temp / "Rebuilt.lean"
            rebuilt.write_text(generated, encoding="utf-8")
            again, _, _ = lean.lean_to_n_bundle("NCanonical.ProductProbe.Scope1.proves_line2", source=rebuilt)
            self.assertEqual(text, again)

    def test_lean_fixed_powers_numerals_and_reciprocals_use_existing_scopes(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            original = temp / "Arithmetic.lean"
            original.write_text(
                "import Mathlib\n\n"
                "def arithmeticProbe (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b)\n"
                "    : (a / b)^2 + 3 = 3 + (a * b⁻¹)^2 := by rw [div_eq_mul_inv, add_comm]\n"
                "def cancellingDenominator (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b)\n"
                "    : a / (b - b) = a / (b - b) := rfl\n",
                encoding="utf-8",
            )
            text, reading, metadata = lean.lean_to_n_bundle("arithmeticProbe", source=original)
            self.assertEqual(reading, "amount")
            self.assertIn("reciprocal", text)
            self.assertIn("ε↑τ ε↑τ ε↑τ ≅ ε ↑ count", text)
            self.assertNotRegex(text, r"[*/^]")
            conjecture = temp / "Arithmetic.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture)
            self.assertIn("theorem NProduct.inverse_iff", generated)
            subprocess.run([compiler.find_bend(), str(ROOT / "inventions/n/bend/main.bend"), "--", "check", str(conjecture)],
                           cwd=ROOT, check=True, capture_output=True)
            self.assertIn("(2 : ℕ)", generated)
            checked, messages = lean.check_lean(generated, root=ROOT)
            self.assertTrue(checked, messages)
            _, general_reading, _ = lean.lean_to_n_bundle("cancellingDenominator", source=original)
            self.assertEqual(general_reading, "typed")

    def test_lean_literal_zero_uses_cancelling_unit_turns(self):
        with tempfile.TemporaryDirectory() as temp:
            original = Path(temp) / "Zero.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem neutralProbe (a : ℝ) (ha : 0 < a) : 0 < a + a := add_pos ha ha\n",
                encoding="utf-8",
            )
            text, reading, metadata = lean.lean_to_n_bundle("neutralProbe", source=original)
            self.assertEqual(reading, "amount")
            self.assertIn("ε↓τ ε↑τ", text)
            conjecture = Path(temp) / "Zero.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture)
            checked, messages = lean.check_lean(generated, root=ROOT)
            self.assertTrue(checked, messages)

    def test_n_search_uses_a_mathlib_catalog_theorem(self):
        rows, total, exact, origin = lean.scan_mathlib_with_origins()
        self.assertGreater(total, len(rows))
        self.assertLess(exact, len(rows))
        self.assertLess(origin.total, total)
        self.assertGreaterEqual(len(rows), origin.reusable)
        self.assertLessEqual(origin.exact, exact)
        self.assertTrue(any(row.startswith("add_left_cancel\tamount\t") for row in rows))
        self.assertTrue(any(row.startswith("Real.rpow_add\treal\t") for row in rows))
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            (temp / ".n-lean-catalog").write_text("\n".join(rows) + "\n", encoding="utf-8")
            conjecture = temp / "Cancel.conjecture.n"
            conjecture.write_text("ε↑d ε↑i ≅ ε↑d ε↑j\nε↑i ≅ ε↑j\n", encoding="utf-8")
            generated = lean.emit_source(conjecture, reading="amount")
            power = temp / "Powers.conjecture.n"
            power.write_text("d↑i d↑j ≅ d↑i d↑j\n", encoding="utf-8")
            power_proof = lean.emit_source(power)

            order_source = temp / "Order.lean"
            order_source.write_text(
                "import Mathlib\n\n"
                "def orderProbe (a b c : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)\n"
                "    (h : a < b) (k : b ≤ c) : a < c := lt_of_lt_of_le h k\n",
                encoding="utf-8",
            )
            text, reading, order = lean.lean_to_n_bundle("orderProbe", source=order_source)
            self.assertEqual(reading, "amount")
            ordered = temp / "Ordered.conjecture.n"
            n.write_lean_import(text, order, ordered)
            order_proof = lean.emit_source(ordered)

        self.assertIn("-- N applied Lean theorem ", order_proof)
        checked, messages = lean.check_lean(order_proof, root=ROOT)
        self.assertTrue(checked, messages)
        self.assertIn("-- N applied Lean theorem Real.rpow_add", power_proof)
        self.assertIn("Real.rpow_add pos_d", power_proof)
        checked, messages = lean.check_lean(power_proof, root=ROOT)
        self.assertTrue(checked, messages)
        self.assertIn("-- N applied Lean theorem ", generated)
        self.assertIn("inferInstance", generated)
        checked, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(checked, messages)

    def test_n_search_derives_missing_premises_for_inverses(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            (temp / ".n-lean-catalog").write_text(
                "lt_trans\tamount\tRIabcHH\t+a<+b;+b<+c;+a<+c\n"
                "one_div_lt_one_div_of_lt\tamount\tRIIIabPaH\t+a<+b;+1.b.!.*<+1.a.!.*\n",
                encoding="utf-8",
            )
            original = temp / "Chain.lean"
            original.write_text(
                "import Mathlib\n"
                "theorem reciprocalChain (a b c d : ℝ) (ha : 0 < a) (_hb : 0 < b)\n"
                "    (_hc : 0 < c) (_hd : 0 < d) (hab : a < b) (hbc : b < c) (hcd : c < d) : d⁻¹ < a⁻¹ := by\n"
                "  rw [← one_div d, ← one_div a]\n"
                "  exact one_div_lt_one_div_of_lt ha (hab.trans (hbc.trans hcd))\n",
                encoding="utf-8",
            )
            text, _, metadata = lean.lean_to_n_bundle("reciprocalChain", source=original)
            conjecture = temp / "Chain.conjecture.n"
            n.write_lean_import(text, metadata, conjecture)
            generated = lean.emit_source(conjecture)
            self.assertEqual(generated.count("-- N applied Lean theorem lt_trans"), 2)
            self.assertIn("-- N applied Lean theorem one_div_lt_one_div_of_lt", generated)
            self.assertRegex(generated, r"have line\d+ : \(a : ℝ\) < \(d : ℝ\)")
            checked, messages = lean.check_lean(generated, root=ROOT)
            self.assertTrue(checked, messages)

    def test_bend_selects_the_imported_rewrite_before_lean_checks_it(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            (temp / "Two.n").write_text("ε↑τ ε↑τ ≅ ε ↑ two\n", encoding="utf-8")
            source = temp / "TwoMinusOne.conjecture.n"
            source.write_text("ε ↑ two ε↓τ ≅ ε↑τ\n", encoding="utf-8")
            generated = lean.emit_source(source)
        self.assertIn("-- N selected line1 (reverse)", generated)
        self.assertIn("-- Intermediate N goal: ε↑τ ε↑τ ε↓τ ≅ ε↑τ", generated)
        self.assertIn("    rewrite [← line1]", generated)
        self.assertNotIn("first |", generated.split("theorem Scope1.proves_line2", 1)[1])
        accepted, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(accepted, messages)

    def test_bend_fills_in_two_rewrites_for_a_telescoping_comparison(self):
        lines = ("ε↑a ε↓b ≅ ε↑u", "ε↑b ε↓c ≅ ε↑v", "ε↑u ε↑v ≅ ε↑a ε↓c")
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Telescope.conjecture.n"
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            generated = lean.emit_source(path)
            path.write_text(lines[0] + "\n" + lines[2] + "\n", encoding="utf-8")
            incomplete = lean.emit_source(path)
        proof = generated.split("theorem Scope1.proves_line3", 1)[1]
        self.assertLess(proof.index("rewrite [← line1]"), proof.index("rewrite [← line2]"))
        self.assertIn("-- Intermediate N goal: ε↑a ε↓b ε↑b ε↓c ≅ ε↑a ε↓c", proof)
        self.assertNotIn("first |", proof)
        self.assertNotIn("-- N selected", incomplete)
        accepted, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(accepted, messages)
        self.assertFalse(lean.check_lean(incomplete, root=ROOT)[0])

    def test_bend_can_expand_all_four_edges_in_a_path_equality(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "RectanglePaths.conjecture.n"
            path.write_text("\n".join((
                "ε↑b ε↓a ≅ ε↑u", "ε↑d ε↓b ≅ ε↑v", "ε↑c ε↓a ≅ ε↑p",
                "ε↑d ε↓c ≅ ε↑q", "ε↑u ε↑v ≅ ε↑p ε↑q",
            )) + "\n", encoding="utf-8")
            generated = lean.emit_source(path)
        proof = generated.split("theorem Scope1.proves_line5", 1)[1]
        self.assertEqual(proof.count("-- N selected"), 4)
        self.assertNotIn("first |", proof)
        accepted, messages = lean.check_lean(generated, root=ROOT)
        self.assertTrue(accepted, messages)

    def test_bend_reuses_a_rectangle_lemma_from_another_file(self):
        example = ROOT / "inventions/n" / "canonical" / "proof-reuse"
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            provider = temp / "RectanglePaths.conjecture.n"
            provider.write_bytes((example / provider.name).read_bytes())
            checked, messages = lean.check_lean(lean.emit_source(provider), root=ROOT)
            self.assertTrue(checked, messages)

            client = temp / "RenamedRectangle.conjecture.n"
            source = (example / client.name).read_text(encoding="utf-8")
            # This sibling has the right goal shape but omits an edge. It cannot
            # supply a checked theorem even when the client itself has every edge.
            (temp / "BrokenRectangle.conjecture.n").write_text(source.split("\n", 1)[1], encoding="utf-8")
            client.write_text(source, encoding="utf-8")
            for reading in ("real", "amount"):
                with self.subTest(reading=reading):
                    generated = lean.emit_source(client, reading=reading)
                    proof = generated.split("theorem Scope1.proves_line5", 1)[1]
                    self.assertIn("-- N applied RectanglePaths.conjecture.n", proof)
                    self.assertIn("exact (@Scope1.Imported.proves_line5", proof)
                    self.assertIn("line4 line3 (Eq.symm line2) line1)", proof)
                    self.assertEqual(proof.split(":= by\n", 1)[1].count("  exact "), 1)
                    self.assertNotIn("-- N selected", proof)
                    checked, messages = lean.check_lean(generated, root=ROOT)
                    self.assertTrue(checked, messages)

            legacy_provider = provider.with_name("RectanglePaths.proof.n")
            provider.rename(legacy_provider)
            self.assertIn("-- N applied RectanglePaths.proof.n", lean.emit_source(client))

            client.write_text(source.split("\n", 1)[1], encoding="utf-8")
            incomplete = lean.emit_source(client)
            self.assertNotIn("-- N applied", incomplete)
            self.assertFalse(lean.check_lean(incomplete, root=ROOT)[0])

    def test_native_search_stops_running_a_rewrite_that_reintroduces_its_symbol(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "CircularExpansion.conjecture.n"
            path.write_text("ε↑a ε↑b ≅ ε↑a\nε↑a ≅ ε↑b\n", encoding="utf-8")
            generated = lean.emit_source(path)
        self.assertNotIn("-- N selected", generated)

    def test_automatic_imports_extend_the_scope_used_by_functions_and_derivatives(self):
        from inventions.n.canonical.math import solve_scope

        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            (temp / "Library.n").write_text(
                "ε↑τ ≅ ε ↑ seed ε ↑ seed\nε ↑ seed ≅ ε ↑ half\n", encoding="utf-8",
            )
            source = temp / "Function.n"
            source.write_text(
                "ε ↑ half ≅ Scale ↑ τ\nScale ↑ x ≅ ε ↑ value\n\n"
                "ε↑τ ≅ ε ↑ half\nε ↑ half ε ↑ half ≅ ε↑z\n", encoding="utf-8",
            )
            ir = compiler.compile_file(source)
            self.assertEqual(ir["imports"], [
                {"file": "Library.n", "amount": "seed"},
                {"file": "Library.n", "amount": "half"},
            ])
            first, second = ir["scopes"]
            self.assertEqual([len(s["statements"]) for s in (first, second)], [4, 2])
            first_solution = solve_scope(first, inputs={"x": None}).solutions[0]
            second_solution = solve_scope(second).solutions[0]
            self.assertEqual(str(first_solution["value"]), "x/2")
            self.assertEqual(str(second_solution["z"]), "2")
            text = lean.emit_source(source, inputs=["x"], results=["value"], differentiate=["x"], scope=1)
            self.assertIn("namespace NCanonical.ImportedAmounts", text)
            self.assertIn("def Scope1.HasDerivative", text)
            accepted, messages = lean.check_lean(text, root=ROOT)
            self.assertTrue(accepted, messages)

    def test_automatic_imports_supply_givens_for_a_proof_scope(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            (temp / "Halves.n").write_text("ε↑τ ≅ ε ↑ half ε ↑ half\n", encoding="utf-8")
            source = temp / "Compare.conjecture.n"
            source.write_text("ε ↑ half ε ↑ half ≅ ε↑τ\n", encoding="utf-8")
            text = lean.emit_source(source)
            self.assertIn("theorem Scope1.proves_line2", text)
            accepted, messages = lean.check_lean(text, root=ROOT)
            self.assertTrue(accepted, messages)

    def test_named_n_amounts_link_plain_files_and_check_the_spin_equalities(self):
        source_dir = ROOT / "experiments/math/canonical/automatic-imports"
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            for filename in ("Halves.n", "Quarters.n"):
                (temp / filename).write_bytes((source_dir / filename).read_bytes())
            entry = temp / "Eighths.n"
            entry.write_text("ε↑quarter ≅ ε ↑ eighth ε ↑ eighth\n", encoding="utf-8")
            (temp / "Unrelated.n").write_text("A↑a ≅ B↑b\n", encoding="utf-8")
            ir = compiler.compile_file(entry)
            self.assertEqual(ir["sources"], [
                {"file": "Halves.n", "amount": "half"},
                {"file": "Quarters.n", "amount": "quarter"},
                {"file": "Eighths.n", "amount": "eighth"},
            ])
            from inventions.n.canonical.math import solve_scope
            result = solve_scope(ir["scopes"][0])
            self.assertEqual(result.status, "solved")
            self.assertEqual(str(result.solutions[0]["eighth"]), "1/8")
            output = temp / "Certificate.lean"
            errors = io.StringIO()
            with redirect_stderr(errors):
                code = n.main(["lean", str(entry), "-o", str(output)])
            self.assertEqual(code, 0, errors.getvalue())
            self.assertIn("Lean accepted", errors.getvalue())
            certificate = output.read_text(encoding="utf-8")
            self.assertIn("theorem «NAmount.spin.eighth»", certificate)
            self.assertIn("Real.exp («NAmount.eighth») * Real.exp («NAmount.eighth»)", certificate)
            regenerated = lean.emit_lean(ir, namespace="Rebuilt")
            self.assertIn("namespace NCanonical.Rebuilt", regenerated)
            accepted, messages = lean.check_lean(regenerated, root=ROOT)
            self.assertTrue(accepted, messages)

    def test_named_n_amounts_reject_missing_ambiguous_and_cyclic_imports(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            halves = temp / "Halves.n"
            quarters = temp / "Quarters.n"
            other = temp / "Other.n"
            quarters.write_text("ε ↑ half ≅ ε ↑ quarter ε ↑ quarter\n", encoding="utf-8")
            with self.assertRaisesRegex(compiler.CompileError, "unresolved N amount 'half'"):
                compiler.compile_file(quarters)
            halves.write_text("ε↑τ ≅ ε ↑ half ε ↑ half\n", encoding="utf-8")
            other.write_text("ε↑τ ≅ ε ↑ half\n", encoding="utf-8")
            with self.assertRaisesRegex(compiler.CompileError, "ambiguous N amount 'half'.*Halves.n.*Other.n"):
                lean.emit_source(quarters)
            other.unlink()
            halves.write_text("ε ↑ quarter ≅ ε ↑ half ε ↑ half\n", encoding="utf-8")
            with self.assertRaisesRegex(compiler.CompileError, "cyclic N amount definition at 'quarter'"):
                lean.emit_source(quarters)

    def test_n_comparison_certificates_check_without_authored_lean_proofs(self):
        source_dir = ROOT / "experiments/math/canonical/certificates"
        generated = []
        for name in ("Rectangle", "AffinePullback", "GreenRectangle", "Determinant2x2", "AnnularWeight"):
            source = source_dir / f"{name}.conjecture.n"
            text = lean.emit_source(source)
            self.assertIn("theorem Scope1.proves_line", text)
            generated.append(text.removeprefix("import Mathlib\n"))
        accepted, messages = lean.check_lean("\n".join(["import Mathlib", *generated]), root=ROOT)
        self.assertTrue(accepted, messages)

    def test_false_final_comparison_does_not_replace_output(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "Certificate.lean"
            for marker in ("conjecture", "proof"):
                with self.subTest(marker=marker):
                    source = Path(temp) / f"False.{marker}.n"
                    source.write_text("ε↑τ ≅ ε↑a\nε↑a ε↑a ≅ ε↑a\n", encoding="utf-8")
                    output.write_text("existing output\n")
                    errors = io.StringIO()
                    with redirect_stderr(errors):
                        code = n.main(["lean", str(source), "-o", str(output)])
                    self.assertEqual(code, 1, errors.getvalue())
                    self.assertIn("Lean rejected", errors.getvalue())
                    self.assertEqual(output.read_text(), "existing output\n")
                    source.unlink()

    def test_flagless_views_reuse_one_relation_and_connect_calculus(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Flagless.n"
            source.write_text("ε↑a ε↑b ≅ ε↑c\n\nε↑τ ≅ ε↑s\n\nε↑τ ≅ ε↑τ\n", encoding="utf-8")
            generated = lean.emit_source(source)
        self.assertIn("abbrev Scope1.Assignment := ℝ × ℝ × ℝ", generated)
        self.assertIn("abbrev Scope2.Assignment := ℝ", generated)
        self.assertIn("abbrev Scope3.Assignment := Unit", generated)
        views = (ROOT / "NCanonical/ScopeViews.lean").read_text()
        proof = """
open Filter MeasureTheory Topology NCanonical NCanonical.ScopeViews

private theorem sum_relation (a b c : ℝ) : Flagless.Scope1 a b c ↔ a + b = c := by
  constructor
  · exact Flagless.Scope1.amounts
  · intro eq
    exact ⟨by rw [← Real.exp_add, eq]⟩

def shiftView (b : ℝ) : ℝ → ℝ → Prop :=
  Flagless.Scope1.view (fun a c (_ : Unit) => (a, b, c))

private theorem shift_realizes (b a : ℝ) : Realizes (shiftView b) a (a + b) := by
  apply realizes_of_graph_iff
  intro c
  change (∃ _ : Unit, Flagless.Scope1 a b c) ↔ c = a + b
  constructor
  · rintro ⟨_, facts⟩
    exact ((sum_relation a b c).1 facts).symm
  · intro eq
    exact ⟨(), (sum_relation a b c).2 eq.symm⟩

example (b c : ℝ) :
    Realizes (Flagless.Scope1.view (fun input a (_ : Unit) => (a, input.1, input.2)))
      (b, c) (c - b) := by
  apply realizes_of_graph_iff
  intro a
  change (∃ _ : Unit, Flagless.Scope1 a b c) ↔ a = c - b
  constructor
  · rintro ⟨_, facts⟩
    linarith [(sum_relation a b c).1 facts]
  · intro eq
    exact ⟨(), (sum_relation a b c).2 (by linarith)⟩

example : Flagless.Scope3.Holds () := ⟨rfl⟩

def rateView : ℝ → ℝ → Prop := Flagless.Scope2.view (fun _ s (_ : Unit) => s)

private theorem rate_realizes (a : ℝ) : Realizes rateView a 1 := by
  apply realizes_of_graph_iff
  intro s
  change (∃ _ : Unit, Flagless.Scope2 s) ↔ s = 1
  constructor
  · rintro ⟨_, facts⟩
    exact (Flagless.Scope2.amounts facts).symm
  · rintro rfl
    exact ⟨(), ⟨rfl⟩⟩

private theorem shift_slope (a b : ℝ) : HasSlope (shiftView b) a 1 :=
  ⟨fun x => x + b, Eventually.of_forall (shift_realizes b),
    ((hasDerivAt_id a).add_const b).hasFDerivAt⟩

example (a b c : ℝ) :
    HasDerivative (Compose (shiftView c) (shiftView b)) a
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))) :=
  hasDerivative_comp (shift_slope a b) (shift_slope (a + b) c) (shift_realizes b a).2

example (b a z : ℝ) : Integral rateView a z ((z + b) - (a + b)) :=
  integral_of_hasSlope (fun _ _ => Eventually.of_forall (shift_realizes b))
    (fun x _ => shift_slope x b) (Eventually.of_forall rate_realizes) intervalIntegrable_const

example (a b : ℝ) : Limit (shiftView b) (𝓝 a) (a + b) :=
  ⟨inferInstance, fun x => x + b, Eventually.of_forall (shift_realizes b),
    ((hasDerivAt_id a).add_const b).continuousAt.tendsto⟩

example : SolvesIVP (fun input slope => rateView input.1 slope) Set.univ 0 0 (fun t => t) := by
  refine ⟨⟨Set.mem_univ 0, rfl⟩, ?_⟩
  intro t _
  exact ⟨1, rate_realizes t, hasDerivAt_id t⟩
"""
        accepted, messages = lean.check_lean(
            "\n".join([generated, views.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_joint_derivative_preserves_coordinate_order_and_fixed_inputs(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Joint.n"
            source.write_text("ε↑a ε↑d ≅ ε↑s\nε↑b ≅ ε↑t\n\nε↑a ≅ ε↑s\n", encoding="utf-8")
            generated = lean.emit_source(source, namespace="Ordered", reading="amount",
                                         inputs=["a", "b", "d"], results=["t", "s"],
                                         differentiate=["b", "a"])
            self.assertIn("def Scope1.HasDerivative (d : ℝ) (point : ℝ × ℝ)", generated)
            self.assertIn("def Scope1.HasSecondDerivative (d : ℝ) (point : ℝ × ℝ)", generated)
            self.assertIn("let (b, a) := nearby", generated)
            self.assertIn("Scope1.Graph a b d (family nearby)", generated)
            self.assertNotIn("Scope2.HasDerivative", generated)
        proof = """
open NCanonical Filter Topology

theorem ordered_derivative (a b d : ℝ) :
    Ordered.Scope1.HasDerivative d (b, a) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  refine ⟨fun p => p + (0, d), ?_, (hasFDerivAt_id (b, a)).add_const (0, d)⟩
  filter_upwards with nearby
  rcases nearby with ⟨y, x⟩
  have graph : Ordered.Scope1.Graph x y d (y, x + d) := ⟨rfl, rfl⟩
  have determines : Ordered.Scope1.Determines x y d := by
    refine ⟨_, graph, ?_⟩
    rintro ⟨t, s⟩ facts
    exact Prod.ext facts.line2.symm facts.line1.symm
  exact ⟨determines, by simpa [Prod.add_def] using graph⟩

example (a b d : ℝ) : Ordered.Scope1.HasSecondDerivative d (b, a) 0 := by
  let identity := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  refine ⟨fun _ => identity, Eventually.of_forall ?_, hasFDerivAt_const identity (b, a)⟩
  rintro ⟨y, x⟩
  exact ordered_derivative x y d
"""
        accepted, messages = lean.check_lean(generated + proof, root=ROOT)
        self.assertTrue(accepted, messages)

    def test_ode_systems_preserve_coordinate_order_and_check_implicit_slopes(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Equation.n"
            source.write_text("ε↑v ≅ ε↑p\nε↓y ≅ ε↑q\n", encoding="utf-8")
            oscillator = lean.emit_source(source, namespace="Oscillator", reading="amount",
                                           inputs=["y", "v"], results=["p", "q"], ode_state=["y", "v"])
            self.assertIn("let (y, v) := trajectory point", oscillator)
            source.write_text("ε↑s ≅ R↑τ\nR↑s ≅ ε↑τ\n", encoding="utf-8")
            implicit = lean.emit_source(source, namespace="UnitSlope", inputs=["s"], ode_slope=["s"])
            source.write_text("ε↑τ ≅ ε↑p\nε↑p ε↑p ≅ ε↑q\nε↑t ≅ ε↑y\nε↑y ε↑y ≅ ε↑v\n",
                              encoding="utf-8")
            pair = lean.emit_source(source, namespace="TimedPair", reading="amount",
                                    inputs=["p", "q", "t", "y", "v"], ode_state=["y", "v"],
                                    ode_slope=["p", "q"], ode_time=["t"])
            self.assertIn("let (p, q) := slope", pair)
            self.assertIn("Scope1.Consistent p q point v y", pair)
        proof = """
open NCanonical

example : Oscillator.Scope1.SolvesIVP Set.univ 0 (1, 0)
    (fun t => (Real.cos t, -Real.sin t)) := by
  refine ⟨Set.mem_univ _, by simp, ?_⟩
  intro t _
  have graph : Oscillator.Scope1.Graph (-Real.sin t) (Real.cos t) (-Real.sin t, -Real.cos t) :=
    ⟨rfl, rfl⟩
  refine ⟨_, ⟨_, graph, ?_⟩, graph, ?_⟩
  · rintro ⟨p, q⟩ facts
    exact Prod.ext facts.line1.symm facts.line2.symm
  · exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t).neg

theorem unit_slope (s : ℝ) (hs : s ^ 2 = 1) : UnitSlope.Scope1.Consistent s := by
  refine ⟨Real.exp s, Real.exp_pos _, by simp, ?_⟩
  simp [Real.rpow_def_of_pos (Real.exp_pos s), ← pow_two, hs]

example : UnitSlope.Scope1.SolvesIVP Set.univ 0 1 (fun t => 1 + t) := by
  refine ⟨Set.mem_univ _, by simp, ?_⟩
  intro t _
  exact ⟨1, unit_slope 1 (by norm_num), by
    simpa [Pi.add_def] using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)⟩

example : UnitSlope.Scope1.SolvesIVP Set.univ 0 1 (fun t => 1 - t) := by
  refine ⟨Set.mem_univ _, by simp, ?_⟩
  intro t _
  exact ⟨-1, unit_slope (-1) (by norm_num), by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)⟩

example : TimedPair.Scope1.SolvesIVP Set.univ 0 (0, 0) (fun t => (t, 2 * t)) := by
  refine ⟨Set.mem_univ _, by simp, ?_⟩
  intro t _
  exact ⟨(1, 2), ⟨rfl, by norm_num, rfl, by ring⟩,
    (hasDerivAt_id t).prodMk (hasDerivAt_const_mul 2)⟩
"""
        accepted, messages = lean.check_lean(
            "\n".join([oscillator, implicit.removeprefix("import Mathlib\n"),
                       pair.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_scalar_odes_certify_autonomous_and_time_dependent_ivps(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Equation.n"
            source.write_text("ε↑y ≅ ε↑s\n", encoding="utf-8")
            growth_lean = lean.emit_source(source, namespace="Growth", reading="amount",
                                           inputs=["y"], results=["s"], ode_state=["y"])
            source.write_text("ε↑t ε↑y ε↑a ≅ ε↑s\n\nε↑a ≅ ε↑s\n", encoding="utf-8")
            affine_lean = lean.emit_source(source, namespace="Affine", reading="amount",
                                           inputs=["a", "t", "y"], results=["s"], ode_state=["y"],
                                           ode_time=["t"])
            self.assertIn("Scope1.Graph a point (trajectory point) slope", affine_lean)
            self.assertNotIn("Scope2.SolvesODE", affine_lean)
        proof = """
open NCanonical

theorem exponential_ivp : Growth.Scope1.SolvesIVP Set.univ 0 1 Real.exp := by
  refine ⟨Set.mem_univ _, Real.exp_zero, ?_⟩
  intro t _
  have graph : Growth.Scope1.Graph (Real.exp t) (Real.exp t) := ⟨rfl⟩
  exact ⟨_, ⟨_, graph, fun _ facts => facts.line1.symm⟩, graph, Real.hasDerivAt_exp t⟩

example (f : ℝ → ℝ) (solves : Growth.Scope1.SolvesIVP Set.univ 0 1 f) : f = Real.exp := by
  obtain ⟨_, initial, ode⟩ := solves
  have slope (t : ℝ) : HasDerivAt f (f t) t := by
    obtain ⟨s, _, graph, derivative⟩ := ode t (Set.mem_univ _)
    exact derivative.congr_deriv graph.line1.symm
  have ratio (t : ℝ) : HasDerivAt (fun x => f x / Real.exp x) 0 t := by
    simpa [Pi.div_def] using ((slope t).div (Real.hasDerivAt_exp t) (Real.exp_pos t).ne')
  funext t
  have same := is_const_of_deriv_eq_zero
    (fun x => (ratio x).differentiableAt) (fun x => (ratio x).deriv) t 0
  have one : f t / Real.exp t = 1 := by simpa [initial] using same
  simpa using (div_eq_iff (Real.exp_pos t).ne').1 one

example (a : ℝ) : Affine.Scope1.SolvesIVP a (Set.Icc (-1) 1) 0 (-a - 1)
    (fun t => -t - a - 1) := by
  refine ⟨by norm_num, by ring, ?_⟩
  intro t _
  have graph : Affine.Scope1.Graph a t (-t - a - 1) (-1) := ⟨by ring⟩
  have derivative : HasDerivAt (fun x : ℝ => -x - a - 1) (-1) t := by
    simpa using (((hasDerivAt_id t).neg).sub_const a).sub_const 1
  exact ⟨_, ⟨_, graph, fun _ facts => facts.line1.symm.trans graph.line1⟩, graph, derivative⟩

example (a t y : ℝ) (f : ℝ → ℝ) : ¬ Affine.Scope1.SolvesIVP a ∅ t y f :=
  fun proof => proof.1
"""
        accepted, messages = lean.check_lean(
            "\n".join([growth_lean, affine_lean.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_scope_integrals_allow_null_exceptions_and_require_integrability(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Integral.n"
            source.write_text("ε↑x ε↑x ≅ ε↑s\n", encoding="utf-8")
            slope_lean = lean.emit_source(source, namespace="Slope", reading="amount",
                                          inputs=["x"], results=["s"], integrate=["x"],
                                          domains={"x": ["nonzero"]})
            source.write_text("ε↑x ≅ A↑τ\nε↑τ ≅ A↑q\n", encoding="utf-8")
            inverse_lean = lean.emit_source(source, namespace="Inverse", inputs=["x"], results=["q"],
                                            integrate=["x"], domains={"x": ["nonzero"]})
            source.write_text("ε↑x ε↑x ≅ ε↑u\nε↑z ε↑x ≅ ε↑v\n\nε↑z ≅ ε↑v\n", encoding="utf-8")
            pair_lean = lean.emit_source(source, namespace="PairIntegral", reading="amount",
                                         inputs=["x", "z"], results=["v", "u"], integrate=["x"],
                                         differentiate=["x"])
            self.assertIn("Scope1.Graph point z (family point)", pair_lean)
            self.assertIn("def Scope1.Integral (z : ℝ) (start finish : ℝ) (total : ℝ × ℝ)", pair_lean)
            self.assertIn("def Scope1.HasDerivative", pair_lean)
            self.assertNotIn("Scope2.Integral", pair_lean)
        proof = """
open NCanonical Filter MeasureTheory

theorem square_slope_integral (a b : ℝ) : Slope.Scope1.Integral a b (b ^ 2 - a ^ 2) := by
  have continuousSlope : Continuous (fun x : ℝ => 2 * x) := continuous_const.mul continuous_id
  have integrable := continuousSlope.intervalIntegrable (μ := volume) a b
  refine ⟨fun x => 2 * x, ?_, integrable, ?_⟩
  · have nonzero : ∀ᵐ x ∂volume.restrict (Set.uIoc a b), (x : ℝ) ≠ 0 :=
      (volume.ae_ne 0).filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [nonzero] with x hx
    have graph : Slope.Scope1.Graph x (2 * x) := ⟨hx, by ring⟩
    exact ⟨⟨_, graph, fun _ facts => by rw [← facts.line1]; ring⟩, graph⟩
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => by simpa using hasDerivAt_pow 2 x) integrable

example (a b total : ℝ) (proof : Slope.Scope1.Integral a b total) : total = b ^ 2 - a ^ 2 :=
  Slope.Scope1.integral_unique a b proof (square_slope_integral a b)

example (total : ℝ) : ¬ Inverse.Scope1.Integral (-1) 1 total := by
  rintro ⟨family, eventual, integrable, _⟩
  have agrees : family =ᵐ[volume.restrict (Set.uIoc (-1) 1)] (fun x : ℝ => x⁻¹) := by
    filter_upwards [eventual] with x facts
    obtain ⟨A, graph⟩ := facts.2
    obtain ⟨log_eq, product⟩ := Inverse.Scope1.amounts graph
    rw [← log_eq] at product
    simpa [one_div] using (eq_div_iff graph.dom_x_nonzero).2 product.symm
  have impossible := intervalIntegrable_inv_iff.mp
    ((intervalIntegrable_congr_ae agrees).mp integrable)
  norm_num [Set.uIcc] at impossible

example (x z : ℝ) : PairIntegral.Scope1.Integral z x x (0, 0) := by
  refine ⟨fun _ => (0, 0), by simp, IntervalIntegrable.refl, ?_⟩
  rw [intervalIntegral.integral_same]
  rfl
"""
        accepted, messages = lean.check_lean(
            "\n".join([slope_lean, inverse_lean.removeprefix("import Mathlib\n"),
                       pair_lean.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_scope_derivatives_use_both_sides_and_the_evaluation_point(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Derivative.n"
            square = "ε↑x ≅ A↑τ\nA↑x ≅ ε↑s\n"
            source.write_text(square, encoding="utf-8")
            square_lean = lean.emit_source(source, namespace="Square", inputs=["x"], results=["s"],
                                           differentiate=["x"])
            source.write_text(square + "ε↑s ≅ R↑r\nR↑τ ≅ ε↑r\n", encoding="utf-8")
            absolute_lean = lean.emit_source(source, namespace="Absolute", inputs=["x"], results=["r"],
                                             differentiate=["x"], domains={"r": ["nonnegative"]})
            source.write_text("ε↑x ε↑x ≅ ε↑u\nε↑z ε↑x ≅ ε↑v\n\nε↑z ≅ ε↑v\n", encoding="utf-8")
            pair_lean = lean.emit_source(source, namespace="PairDerivative", reading="amount",
                                         inputs=["x", "z"], results=["v", "u"], differentiate=["x"],
                                         shrink=["x"], domains={"x": ["nonzero"]})
            self.assertIn("Scope1.Graph nearby z (family nearby)", pair_lean)
            self.assertIn("def Scope1.HasDerivative (x z : ℝ) (slope : ℝ × ℝ)", pair_lean)
            self.assertIn("def Scope1.Limit", pair_lean)
            self.assertNotIn("Scope2.HasDerivative", pair_lean)
        proof = """
open NCanonical Filter Topology

theorem square_derivative (x : ℝ) : Square.Scope1.HasDerivative x (2 * x) := by
  refine ⟨fun y => y * y, ?_, ?_⟩
  · filter_upwards with y
    have graph : Square.Scope1.Graph y (y * y) := by
      refine ⟨Real.exp y, Real.exp_pos y, by simp, ?_⟩
      simp [Real.rpow_def_of_pos (Real.exp_pos y)]
    refine ⟨⟨y * y, graph, ?_⟩, graph⟩
    rintro s ⟨A, facts⟩
    obtain ⟨base, product⟩ := Square.Scope1.amounts facts
    rw [← base] at product
    exact product.symm
  · simpa [pow_two] using hasDerivAt_pow 2 x

example (x slope : ℝ) (proof : Square.Scope1.HasDerivative x slope) : slope = 2 * x :=
  Square.Scope1.derivative_unique x proof (square_derivative x)

example (x : ℝ) : Absolute.Scope1.Graph x (abs x) := by
  refine ⟨Real.exp x, Real.exp (abs x), x * x, Real.exp_pos _, Real.exp_pos _,
    abs_nonneg x, ?_, ?_, ?_, ?_⟩ <;>
    simp [Real.rpow_def_of_pos (Real.exp_pos _), ← sq]

example (slope : ℝ) : ¬ Absolute.Scope1.HasDerivative 0 slope := by
  rintro ⟨family, eventual, derivative⟩
  have same : (abs : ℝ → ℝ) =ᶠ[𝓝 0] family := by
    filter_upwards [eventual] with x facts
    obtain ⟨A, R, s, graph⟩ := facts.2
    obtain ⟨hA, hs, hr, hR⟩ := Absolute.Scope1.amounts graph
    rw [← hA] at hs
    rw [← hs, hR] at hr
    apply (sq_eq_sq₀ (abs_nonneg _) graph.dom_r_nonnegative).1
    simpa [sq_abs, pow_two] using hr
  exact not_differentiableAt_abs_zero (derivative.congr_of_eventuallyEq same).differentiableAt

example (x z : ℝ) (hx : x ≠ 0) : PairDerivative.Scope1.HasDerivative x z (1, 2) := by
  refine ⟨fun y => (z + y, y + y), ?_, ?_⟩
  · filter_upwards [eventually_ne_nhds hx] with y hy
    have graph : PairDerivative.Scope1.Graph y z (z + y, y + y) := ⟨hy, rfl, rfl⟩
    refine ⟨⟨_, graph, ?_⟩, graph⟩
    rintro ⟨v, u⟩ huv
    exact Prod.ext huv.line2.symm huv.line1.symm
  · have first : HasDerivAt (fun y : ℝ => z + y) 1 x := by
      simpa [Pi.add_def] using (hasDerivAt_const x z).add (hasDerivAt_id x)
    have second : HasDerivAt (fun y : ℝ => y + y) 2 x := by
      simpa [Pi.add_def, one_add_one_eq_two] using (hasDerivAt_id x).add (hasDerivAt_id x)
    exact first.prodMk second

example (z : ℝ) (slope : ℝ × ℝ) : ¬ PairDerivative.Scope1.HasDerivative 0 z slope := by
  rintro ⟨family, eventual, derivative⟩
  rcases h : family 0 with ⟨v, u⟩
  have graph := (eventual.self_of_nhds).2
  rw [h] at graph
  exact graph.dom_x_nonzero rfl
"""
        accepted, messages = lean.check_lean(
            "\n".join([square_lean, absolute_lean.removeprefix("import Mathlib\n"),
                       pair_lean.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_scope_limits_require_uniqueness_only_along_the_approach(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Limit.n"
            source.write_text("ε↑a ε↑h ≅ ε↑b\n", encoding="utf-8")
            step = lean.emit_source(source, namespace="NCanonical.Step", reading="amount",
                                    inputs=["a", "h"], results=["b"], shrink=["h"],
                                    domains={"h": ["positive"]})
            source.write_text("ε↑τ ≅ ε↑u ε↑v\nε↑u ε↑h ≅ ε↑w\n", encoding="utf-8")
            ambiguous = lean.emit_source(source, namespace="NCanonical.AmbiguousStep", reading="amount",
                                         inputs=["h"], results=["u"], shrink=["h"],
                                         domains={"u": ["positive"], "v": ["positive"]})
            source.write_text("ε↑z ε↑h ≅ ε↑b\nε↑b ε↑h ≅ ε↑c\n\nε↑z ≅ ε↑b\n", encoding="utf-8")
            pair = lean.emit_source(source, namespace="NCanonical.PairStep", reading="amount",
                                    inputs=["h", "z"], results=["c", "b"], shrink=["h"])
            self.assertIn("Scope1.Graph h z (family h)", pair)
            self.assertIn("def Scope1.Limit (z : ℝ) (target : ℝ × ℝ)", pair)
            self.assertIn("def Scope2.Graph", pair)
            self.assertNotIn("Scope2.Limit", pair)
        proof = """
open NCanonical Filter Topology

theorem step_limit (a : ℝ) : Step.Scope1.Limit a a := by
  refine ⟨fun h => a + h, ?_, ?_⟩
  · have positive : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    filter_upwards [positive] with h hpos
    have graph : Step.Scope1.Graph a h (a + h) := ⟨hpos, rfl⟩
    exact ⟨⟨a + h, graph, fun _ hb => hb.line1.symm⟩, graph⟩
  · have hc : Continuous (fun h : ℝ => a + h) := continuous_const.add continuous_id
    simpa using ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ)))

example (a : ℝ) : ¬ Step.Scope1.Determines a 0 := by
  rintro ⟨_, graph, _⟩
  exact (lt_irrefl 0) graph.pos_h

example (a target : ℝ) (limit : Step.Scope1.Limit a target) : target = a :=
  Step.Scope1.limit_unique a limit (step_limit a)

example (target : ℝ) : ¬ AmbiguousStep.Scope1.Limit target := by
  rintro ⟨family, eventual, tends⟩
  obtain ⟨h, determines, _⟩ := eventual.exists
  have first : AmbiguousStep.Scope1.Graph h (1 / 3) :=
    ⟨2 / 3, 1 / 3 + h, ⟨by norm_num, by norm_num, by norm_num, rfl⟩⟩
  have second : AmbiguousStep.Scope1.Graph h (1 / 2) :=
    ⟨1 / 2, 1 / 2 + h, ⟨by norm_num, by norm_num, by norm_num, rfl⟩⟩
  have neq := determines.unique first second
  norm_num at neq
"""
        accepted, messages = lean.check_lean(
            "\n".join([step, ambiguous.removeprefix("import Mathlib\n"),
                       pair.removeprefix("import Mathlib\n"), proof]), root=ROOT,
        )
        self.assertTrue(accepted, messages)

    def test_scope_functions_keep_only_the_selected_outputs_unique(self):
        split = "ε↑x ≅ ε↑u ε↑v\nε↑u ε↑v ≅ ε↑y\n"
        steps = "ε↑x ε↑x ≅ ε↑u\nε↑u ε↑x ≅ ε↑v\n"
        division = "ε↑b ≅ B↑τ\nε↑c ≅ B↑q\n"
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "Function.n"
            generated = []
            for name, native, reading, inputs, results, domains in (
                ("Split", split, "amount", ["x"], ["y"], {"u": ["positive"], "v": ["positive"]}),
                ("Ambiguous", split, "amount", ["x"], ["u"], {"u": ["positive"], "v": ["positive"]}),
                ("TupleResult", steps, "amount", ["x"], ["v", "u"], {}),
                ("Divide", division, "real", ["b", "c"], ["q"], {"b": ["nonzero"]}),
            ):
                source.write_text(native, encoding="utf-8")
                text = lean.emit_source(source, namespace=f"NCanonical.{name}", reading=reading,
                                        inputs=inputs, results=results, domains=domains)
                generated.append(text.removeprefix("import Mathlib\n"))
        proof = """
open NCanonical

theorem split_function (x : ℝ) (hx : 0 < x) : Split.Scope1.Determines x := by
  refine ⟨x, ?_, ?_⟩
  · refine ⟨x / 2, x / 2, ⟨by positivity, by positivity, ?_, ?_⟩⟩ <;> ring
  · rintro y ⟨u, v, hy⟩
    linarith [hy.line1, hy.line2]

example (x : ℝ) (hx : 0 < x) : Split.Scope1.output x (split_function x hx) = x := by
  obtain ⟨u, v, h⟩ := Split.Scope1.output_spec x (split_function x hx)
  linarith [h.line1, h.line2]

example : ¬ Ambiguous.Scope1.Determines 1 := by
  intro h
  have first : Ambiguous.Scope1.Graph 1 (1 / 3) := by
    exact ⟨2 / 3, 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have second : Ambiguous.Scope1.Graph 1 (1 / 2) := by
    exact ⟨1 / 2, 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  have neq := h.unique first second
  norm_num at neq

theorem ordered_tuple (x : ℝ) : TupleResult.Scope1.Determines x := by
  refine ⟨(3 * x, 2 * x), ?_, ?_⟩
  · exact ⟨by ring, by ring⟩
  · rintro ⟨v, u⟩ huv
    exact Prod.ext (by linarith [huv.line1, huv.line2]) (by linarith [huv.line1])

example (x : ℝ) : TupleResult.Scope1.output x (ordered_tuple x) = (3 * x, 2 * x) :=
  (ordered_tuple x).unique (TupleResult.Scope1.output_spec x (ordered_tuple x))
    ⟨by ring, by ring⟩

theorem division_function (b c : ℝ) (hb : b ≠ 0) : Divide.Scope1.Determines b c := by
  refine ⟨c / b, ?_, ?_⟩
  · refine ⟨Real.exp b, ⟨Real.exp_pos b, hb, by simp, ?_⟩⟩
    rw [← Real.exp_mul, mul_comm b (c / b), div_mul_cancel₀ _ hb]
  · rintro q ⟨B, h⟩
    obtain ⟨hB, hq⟩ := Divide.Scope1.amounts h
    apply (eq_div_iff hb).2
    rw [hB]
    exact hq.symm
"""
        accepted, messages = lean.check_lean("\n".join(["import Mathlib", *generated, proof]),
                                             root=ROOT)
        self.assertTrue(accepted, messages)

    def test_scope_composition_keeps_witnesses_and_their_facts(self):
        divisor = "ε↑τ ε↑τ ε↑τ ≅ ε↑b\n"
        dividend = "ε↑b ε↑b ≅ ε↑c\n"
        quotient = "ε↑b ≅ B↑τ\nε↑c ≅ B↑q\n"
        root = "ε↑a ≅ R↑r\nR↑τ ≅ ε↑r\n"
        scopes = [
            ("Divisor", divisor, [], {}),
            ("Dividend", dividend, ["b"], {}),
            ("Quotient", quotient, ["b", "c"], {"b": ["nonzero"]}),
            ("ClosedDivision", divisor + dividend + quotient, [], {}),
            ("Root", root, ["a"], {"r": ["nonnegative"]}),
        ]
        foundation = (ROOT / "experiments/math/canonical/ScopeComposition.lean").read_text()
        generated = [
            lean.emit_lean(compiler.compile_text(source), namespace=f"NCanonical.{name}",
                           inputs=inputs, domains=domains).removeprefix("import Mathlib\n")
            for name, source, inputs, domains in scopes
        ]
        proof = """
open NCanonical

example : ClosedDivision.Scope1.Consistent := by
  have hb : Divisor.Scope1.Consistent := by
    refine ⟨3, ⟨?_⟩⟩
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have hbc : ∃ b c, Divisor.Scope1 b ∧ Dividend.Scope1 b c :=
    compose_scopes (β := fun _ => ℝ) hb (fun b _ => by
      refine ⟨b + b, ⟨?_⟩⟩
      rw [Real.exp_add])
  have hgiven : ∃ p : ℝ × ℝ, Divisor.Scope1 p.1 ∧ Dividend.Scope1 p.1 p.2 := by
    obtain ⟨b, c, hb, hc⟩ := hbc
    exact ⟨(b, c), hb, hc⟩
  have hstep (p : ℝ × ℝ) (hp : Divisor.Scope1 p.1 ∧ Dividend.Scope1 p.1 p.2) :
      ∃ Bq : ℝ × ℝ, Quotient.Scope1 Bq.1 p.1 p.2 Bq.2 := by
    have hb := Divisor.Scope1.amounts hp.1
    have hn : p.1 ≠ 0 := by linarith
    refine ⟨(Real.exp p.1, p.2 / p.1), ⟨Real.exp_pos _, hn, ?_, ?_⟩⟩
    · simp
    · rw [← Real.exp_mul, mul_comm p.1 (p.2 / p.1), div_mul_cancel₀ _ hn]
  obtain ⟨⟨b, c⟩, ⟨B, q⟩, ⟨hb, hc⟩, hq⟩ := compose_scopes hgiven hstep
  exact ⟨B, b, c, q, ⟨hq.pos_B, hb.line1, hc.line1, hq.line1, hq.line2⟩⟩

example {B b c q : ℝ} (scope : ClosedDivision.Scope1 B b c q) : q = 2 := by
  obtain ⟨hb, hc, hB, hq⟩ := ClosedDivision.Scope1.amounts scope
  have hb3 : b = 3 := by linarith
  rw [← hB, hb3] at hq
  linarith

example (a : ℝ) (ha : 0 ≤ a) : Root.Scope1.Consistent a := by
  let r := Real.sqrt a
  refine ⟨Real.exp r, r, ⟨Real.exp_pos _, Real.sqrt_nonneg _, ?_, ?_⟩⟩
  · rw [← Real.exp_mul, ← pow_two, Real.sq_sqrt ha]
  · simp
"""
        accepted, messages = lean.check_lean("\n".join([foundation, *generated, proof]), root=ROOT)
        self.assertTrue(accepted, messages)

    def test_every_documented_example_transpiles_and_lean_proves_its_amount_form(self):
        sections = re.findall(r"^## (\d+)\. ([\s\S]*?)(?=^## |\Z)",
                              (ROOT / "inventions/n/EXAMPLES.md").read_text(encoding="utf-8"), re.M)
        scopes = ["\n".join(re.findall(r"```text\n(.*?)\n```", body, re.S)) for _, body in sections]
        self.assertEqual(len(scopes), 35)
        ir = compiler.compile_text("\n\n".join(scopes) + "\n")
        text = lean.emit_lean(ir, namespace="NCanonical.Examples")
        self.assertEqual(text.count("\nstructure Scope"), 35)
        self.assertEqual(text.count("\ntheorem Scope"), 35)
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
