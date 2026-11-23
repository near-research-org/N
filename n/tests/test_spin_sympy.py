"""Regressions for the superseded SymPy experiment, not current syntax validation."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "n/experiments/math/direct/ftn-proper"))

import sympy as sp
from spin_sympy import EXAMPLES, parse_expression, parse_statement, symbol


class SpinSympyTests(unittest.TestCase):
    def test_selected_statements(self):
        for source in EXAMPLES:
            with self.subTest(source=source):
                self.assertTrue(parse_statement(source).is_identity)

    def test_cancellation_is_zero_amount_and_unit_grown_value(self):
        expression = parse_expression("ε↑(t·τ) ε↓(t·τ)")
        self.assertEqual(expression.epsilon_amount, 0)
        self.assertEqual(expression.grown, 1)
        self.assertEqual(expression.normalized, "ε↑(0·τ)")
        self.assertEqual(len(expression.steps), 2)

    def test_sympy_addition_and_substitution(self):
        statement = parse_statement(EXAMPLES[1])
        a, b = symbol("a"), symbol("b")
        self.assertEqual(statement.lhs.grown, sp.exp(a + b))
        self.assertEqual(statement.lhs.grown.subs({a: 2, b: 3}), sp.exp(5))
        self.assertEqual(statement.equation, sp.Eq(a + b, a + b, evaluate=False))

    def test_reverse_and_exact_fractions(self):
        self.assertTrue(parse_statement("ε↑((1/2)·τ) ε↓((3/2)·τ) = ε↓τ").is_identity)
        self.assertEqual(parse_expression("ε↓(3·τ)").normalized, "ε↓(3·τ)")
        self.assertEqual(parse_expression("ε↓(t·τ)").grown, sp.exp(-symbol("t")))

    def test_prime_normalization_retains_base_identity(self):
        statement = parse_statement("2↑τ = ε↑(2·τ)")
        self.assertTrue(statement.is_identity)
        self.assertNotEqual(statement.lhs.steps[0].base, statement.rhs.steps[0].base)
        self.assertEqual(statement.lhs.grown, sp.exp(2))
        self.assertTrue(parse_statement("p↑(t/p·τ) = ε↑(t·τ)").is_identity)
        self.assertTrue(parse_statement("p↑(t·τ) = ε↑((p t)·τ)").is_identity)

    def test_caret_and_coefficient_arithmetic(self):
        for source in (
            "2^τ = ε^(2·τ)",
            "3^(2·τ) = ε^(6·τ)",
            "ε^(-τ) = ε↓τ",
            "ε↑((2t+3t)·τ) = ε↑((5*t)·τ)",
            "ε↑((2·t)·τ) = ε↑((t+t)·τ)",
        ):
            with self.subTest(source=source):
                self.assertTrue(parse_statement(source).is_identity)

    def test_nonidentity_remains_solvable(self):
        statement = parse_statement("ε↑(t·τ) = ε↑(2·τ)")
        self.assertFalse(statement.is_identity)
        self.assertEqual(sp.solve(statement.equation, symbol("t")), [2])
        self.assertFalse(parse_statement("ε↑(2·τ) = ε↑(3·τ)").is_identity)

    def test_normalization_round_trip(self):
        for source in (
            "ε↓(t·τ)", "ε↑((a+b)·τ)", "ε↑τ ε↓(3·τ)", "p↑(t/p·τ)",
            "ε↑((a*a)·τ)", "ε↑((a/(p*p))·τ)", "ε↑(((a+b)*(a+b))·τ)",
        ):
            with self.subTest(source=source):
                expression = parse_expression(source)
                self.assertEqual(parse_expression(expression.normalized).epsilon_amount,
                                 expression.epsilon_amount)

    def test_rejects_malformed_or_unsupported_input(self):
        for source in (
            "", "ε↑(t·τ)", "ε↑(t·τ) =", "= ε↑τ",
            "ε↑τ = ε↑τ = ε↑τ", "ε↑τ + ε↑τ = ε↑τ",
            "ε↑(t·τ = ε↑τ", "ε↑(t·τ) trailing = ε↑τ",
            "4↑τ = ε↑(4·τ)", "1↑τ = ε↑τ",
            "ε↑((1/0)·τ) = ε↑τ", "ε↑(t) = ε↑τ",
            "ε↑(__import__('os').system('echo bad')·τ) = ε↑τ",
        ):
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    parse_statement(source)


if __name__ == "__main__":
    unittest.main()
