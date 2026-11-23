"""Semantic regression tests use IR fixtures, never a second native parser."""

import unittest

import sympy as sp

from inventions.n.canonical.math import (
    CanonicalMathError, UnsupportedInterpretation, solve_scope, translate_scope,
)


def term(base, amount, direction=1, **kwargs):
    return {"base": base, "amount": amount, "direction": direction, **kwargs}


def equation(left, right, line=1):
    return {"line": line, "lhs": left, "rhs": right}


def scope(*equations):
    return {"statements": list(equations)}


def epsilon(amount, direction=1):
    return term("ε", amount, direction)


class CanonicalMathTests(unittest.TestCase):
    def assert_solved(self, result):
        self.assertEqual(result.status, "solved", (result.conditions, result.diagnostics))
        self.assertEqual(len(result.solutions), 1)
        self.assertTrue(all(residual == 0 for residual in result.residuals[0]))
        self.assertEqual(result.conditions[0], ())
        return result.solutions[0]

    def test_scope_symbols_have_distinct_identities(self):
        ir = scope(equation([epsilon("x")], [epsilon("y")]))
        first, second = translate_scope(ir), translate_scope(ir)
        self.assertNotEqual(first.symbols["x"], second.symbols["x"])
        self.assertEqual(str(first.symbols["x"]), "x")

    def test_variable_base_derives_product(self):
        ir = scope(equation([term("A", "τ")], [epsilon("a")]),
                   equation([term("A", "b")], [epsilon("c")]))
        result = solve_scope(ir, inputs=("a", "b"))
        values = self.assert_solved(result)
        a, b = result.model.symbols["a"], result.model.symbols["b"]
        self.assertEqual(values["A"], sp.exp(a))
        self.assertEqual(values["c"], a * b)

    def test_renaming_and_reversing_equations_changes_no_algebra(self):
        ir = scope(equation([epsilon("z")], [term("K", "v")]),
                   equation([epsilon("u")], [term("K", "τ")]))
        result = solve_scope(ir, inputs=("u", "v"))
        values = self.assert_solved(result)
        self.assertEqual(values["z"], result.model.symbols["u"] * result.model.symbols["v"])

    def test_contradictory_subdivision_is_not_a_valid_program(self):
        ir = scope(equation([epsilon("τ")], [epsilon("h"), epsilon("h")]),
                   equation([epsilon("τ")], [epsilon("h"), epsilon("h"), epsilon("h")]))
        self.assertEqual(solve_scope(ir).status, "inconsistent")

    def test_cancellation_and_zero_need_no_zero_token(self):
        ir = scope(equation([epsilon("a"), epsilon("a", -1)], [epsilon("z")]))
        result = solve_scope(ir, inputs=("a",))
        self.assertEqual(self.assert_solved(result)["z"], 0)

    def test_unspecified_amount_is_not_assigned_zero(self):
        result = solve_scope(scope(equation([epsilon("a")], [epsilon("b")])))
        self.assertEqual(result.status, "underdetermined")
        self.assertFalse(all(not value.free_symbols for value in result.solutions[0].values()))

    def test_base_one_does_not_determine_exponent(self):
        ir = scope(equation([term("A", "τ")], [term("A", "h"), term("A", "h")]))
        result = solve_scope(ir, inputs={"A": 1})
        self.assertEqual(result.status, "underdetermined")
        self.assertNotIn("h", result.solutions[0])

    def test_free_base_retains_degenerate_branch(self):
        ir = scope(equation([term("A", "τ")], [term("A", "h"), term("A", "h")]))
        result = solve_scope(ir)
        self.assertEqual(result.status, "underdetermined")
        self.assertTrue(any(values.get("A") == 1 for values in result.solutions))

    def test_amount_comparison_keeps_counts_at_common_base(self):
        ir = scope(equation([term("A", "τ")], [term("A", "h"), term("A", "h")]))
        result = solve_scope(ir, inputs={"A": 1}, interpretation="amount")
        self.assertEqual(self.assert_solved(result)["h"], sp.Rational(1, 2))

    def test_mixed_base_amount_conversion_is_not_invented(self):
        ir = scope(equation([term("A", "x")], [epsilon("y")]))
        with self.assertRaises(UnsupportedInterpretation):
            translate_scope(ir, interpretation="amount")

    def test_division_requires_nonzero_input(self):
        ir = scope(equation([term("A", "τ")], [epsilon("b")]),
                   equation([term("A", "q")], [epsilon("a")]))
        result = solve_scope(ir, inputs=("a", "b"))
        self.assertEqual(result.status, "conditional")
        self.assertTrue(result.conditions[0])
        checked = solve_scope(ir, inputs=("a", "b"), assumptions={"b": {"nonzero": True}})
        self.assert_solved(checked)
        self.assertEqual(solve_scope(ir, inputs={"a": 1, "b": 0}).status, "inconsistent")
        self.assertEqual(solve_scope(ir, inputs={"a": 0, "b": 0}).status, "underdetermined")

    def test_negative_base_rejected_from_real_interpretation(self):
        ir = scope(equation([term("A", "x")], [epsilon("y")]))
        self.assertEqual(solve_scope(ir, inputs={"A": -2, "x": 3}).status, "inconsistent")
        self.assertEqual(solve_scope(ir, inputs={"A": 0, "x": 3}).status, "inconsistent")
        model = translate_scope(ir)
        with self.assertRaises(CanonicalMathError):
            model.value([term("A", "x")], {"A": -2, "x": 3})
        with self.assertRaises(CanonicalMathError):
            model.log_value([term("A", "x")], {"A": 0, "x": 3})

    def test_numeric_base_two_is_converted_using_its_logarithm(self):
        ir = scope(equation([term("B", "x")], [epsilon("u")]),
                   equation([epsilon("u")], [term("f", "τ")]))
        result = solve_scope(ir, inputs={"B": 2, "x": None})
        values = self.assert_solved(result)
        x = result.model.symbols["x"]
        self.assertEqual(sp.simplify(values["u"] - x * sp.log(2)), 0)
        self.assertEqual(sp.simplify(sp.diff(values["f"], x) - sp.log(2) * 2**x), 0)

    def test_square_root_keeps_both_signs_without_branch_restriction(self):
        ir = scope(equation([term("A", "τ")], [epsilon("r")]),
                   equation([term("A", "r")], [epsilon("a")]))
        result = solve_scope(ir, inputs={"a": 4})
        self.assertEqual(result.status, "multiple")
        self.assertEqual({values["r"] for values in result.solutions}, {-2, 2})

    def test_nonnegative_root_selects_branch_including_zero(self):
        ir = scope(equation([term("A", "τ")], [epsilon("r")]),
                   equation([term("A", "r")], [epsilon("a")]))
        result = solve_scope(ir, inputs=("a",), assumptions={"a": {"nonnegative": True}, "r": {"nonnegative": True}})
        values = self.assert_solved(result)
        self.assertEqual(values["r"], sp.sqrt(result.model.symbols["a"]))
        self.assertEqual(values["r"].subs(result.model.symbols["a"], 0), 0)

    def test_same_value_can_occupy_base_and_amount_slots(self):
        ir = scope(equation([epsilon("x")], [term("f", "τ")]),
                   equation([epsilon("p")], [epsilon("f"), epsilon("c")]))
        result = solve_scope(ir, inputs=("x", "c"))
        values = self.assert_solved(result)
        x, c = result.model.symbols["x"], result.model.symbols["c"]
        self.assertEqual(values["p"], sp.exp(x) + c)
        self.assertEqual(sp.diff(values["p"], x), values["f"])
        self.assertEqual(sp.diff(values["p"], c), 1)

    def test_varying_base_is_substituted_before_differentiation(self):
        ir = scope(equation([term("A", "τ")], [epsilon("x")]),
                   equation([term("A", "y")], [term("f", "τ")]))
        result = solve_scope(ir, inputs=("x", "y"))
        values = self.assert_solved(result)
        x, y = result.model.symbols["x"], result.model.symbols["y"]
        self.assertEqual(sp.diff(values["f"], x), y * sp.exp(x*y))
        self.assertEqual(sp.diff(values["f"], x, y), (1+x*y) * sp.exp(x*y))

    def test_circular_full_turns_agree_without_equal_accumulated_amounts(self):
        ir = scope(equation([epsilon("τ")], [epsilon("τ", -1)]))
        self.assert_solved(solve_scope(ir, interpretation="circle"))
        self.assertEqual(solve_scope(ir, interpretation="real").status, "inconsistent")
        self.assertEqual(solve_scope(ir, interpretation="amount").status, "inconsistent")

    def test_opposite_quarter_turns_do_not_agree(self):
        ir = scope(equation([epsilon("h")], [epsilon("h", -1)]))
        result = solve_scope(ir, inputs={"h": sp.Rational(1, 4)}, interpretation="circle")
        self.assertEqual(result.status, "inconsistent")

    def test_circular_solver_does_not_choose_a_principal_winding(self):
        ir = scope(equation([epsilon("τ")], [epsilon("h"), epsilon("h")]))
        self.assertEqual(solve_scope(ir, interpretation="circle").status, "unresolved")

    def test_arbitrary_base_circle_mapping_is_not_invented(self):
        with self.assertRaises(UnsupportedInterpretation):
            translate_scope(scope(equation([term("A", "x")], None)), interpretation="circle")

    def test_circular_projection_uses_solved_amount_and_derivatives(self):
        ir = scope(equation([epsilon("x"), epsilon("t", -1)], [epsilon("q")]))
        result = solve_scope(ir, inputs=("x", "t"))
        values = self.assert_solved(result)
        z = result.model.value([epsilon("q")], values, interpretation="circle")
        x, t = result.model.symbols["x"], result.model.symbols["t"]
        self.assertEqual(sp.simplify(sp.diff(z, x)-2*sp.pi*sp.I*z), 0)
        self.assertEqual(sp.simplify(sp.diff(z, t, 2)-sp.diff(z, x, 2)), 0)

    def test_parameterized_amount_keeps_one_whole_unit(self):
        ir = scope(equation([term("ε", "t", unit="τ")], None))
        model = translate_scope(ir, interpretation="circle")
        self.assertEqual(model.observations[0], sp.exp(2*sp.pi*sp.I*model.symbols["t"]))

    def test_invalid_ir_and_untrusted_expression_strings_rejected(self):
        for malformed in [
            scope(equation([], [epsilon("τ")])),
            scope(equation([term("ε", "0")], [epsilon("τ")])),
            scope(equation([term("ε", "x", True)], [epsilon("τ")])),
            scope(equation([term("ε", "x", unit="a")], [epsilon("τ")])),
            scope(equation([term("ε", "x-y")], [epsilon("τ")])),
        ]:
            with self.subTest(malformed=malformed), self.assertRaises(CanonicalMathError):
                translate_scope(malformed)
        ir = scope(equation([epsilon("x")], [epsilon("y")]))
        with self.assertRaises(CanonicalMathError):
            solve_scope(ir, inputs={"x": "__import__('os').system('false')"})


if __name__ == "__main__":
    unittest.main()
