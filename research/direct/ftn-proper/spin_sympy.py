# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Superseded real-exponential experiment backed by SymPy.

Uses FTN.lean's SpinPower.epsilonAmount, Expression.epsilonAmount and
Expression.grown. Equality compares amounts while retaining the input spins.
It accepts coefficient arithmetic rejected as native syntax. Its examples
and tests do not validate the current radians/≅ convention; see SYMPY.md.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import re

import sympy as sp
from sympy.printing.str import StrPrinter


EXAMPLES = (
    "ε↑(t·τ) ε↓(t·τ) = ε↑(0·τ)",
    "ε↑(a·τ) ε↑(b·τ) = ε↑((a+b)·τ)",
)


def symbol(name: str) -> sp.Symbol:
    """Turn coefficients are real; p, q and r denote positive prime bases."""
    return sp.Symbol(name, prime=True) if name in ("p", "q", "r") else sp.Symbol(name, real=True)


class _CoefficientPrinter(StrPrinter):
    def _print_Pow(self, expression, rational=False):
        # SymPy may turn repeated factors into powers. Keep the printed
        # coefficient inside our product grammar so it can be read back.
        base = f"({self._print(expression.base)})"
        product = " * ".join([base] * abs(int(expression.exp)))
        return f"(1 / ({product}))" if expression.exp < 0 else f"({product})"


@dataclass(frozen=True)
class SpinPower:
    base: str
    direction: str
    turns: sp.Expr

    @property
    def epsilon_amount(self) -> sp.Expr:
        if self.base == "ε":
            period = sp.S.One
        elif self.base in ("p", "q", "r"):
            period = symbol(self.base)
        elif self.base.isdecimal() and sp.isprime(int(self.base)):
            period = sp.Integer(self.base)
        else:
            raise ValueError(f"Expected ε or a prime base, got {self.base!r}")
        if self.direction not in ("↑", "↓", "^"):
            raise ValueError(f"Unknown spin direction: {self.direction!r}")
        return period * self.turns * (-1 if self.direction == "↓" else 1)


@dataclass(frozen=True)
class Expression:
    steps: tuple[SpinPower, ...]

    @property
    def epsilon_amount(self) -> sp.Expr:
        return sp.expand(sp.Add(*(step.epsilon_amount for step in self.steps)))

    @property
    def grown(self) -> sp.Expr:
        return sp.exp(self.epsilon_amount)

    @property
    def normalized(self) -> str:
        amount = self.epsilon_amount
        direction = "↓" if amount.is_negative else "↑"
        coefficient = _CoefficientPrinter().doprint(-amount if direction == "↓" else amount)
        if (amount if direction == "↑" else -amount).is_Add:
            coefficient = f"({coefficient})"
        return f"ε{direction}({coefficient}·τ)"


@dataclass(frozen=True)
class Statement:
    lhs: Expression
    rhs: Expression

    @property
    def equation(self) -> sp.Equality:
        """A SymPy equation in ε amounts, available for substitution or solving."""
        return sp.Eq(self.lhs.epsilon_amount, self.rhs.epsilon_amount, evaluate=False)

    @property
    def grown_equation(self) -> sp.Equality:
        return sp.Eq(self.lhs.grown, self.rhs.grown, evaluate=False)

    @property
    def is_identity(self) -> bool:
        """Whether this holds for every permitted value of its free symbols."""
        return sp.cancel(self.lhs.epsilon_amount - self.rhs.epsilon_amount) == 0


class _Parser:
    # Parse explicitly rather than evaluating input as Python/SymPy code.
    token = re.compile(r"\s*(ε|τ|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[↑↓^·()+*/=\-])")

    def __init__(self, source: str):
        source = source.strip()
        self.tokens: list[str] = []
        cursor = 0
        while cursor < len(source):
            match = self.token.match(source, cursor)
            if match is None:
                raise ValueError(f"Unexpected character at column {cursor + 1}")
            self.tokens.append(match[1])
            cursor = match.end()
        self.index = 0

    def peek(self, offset: int = 0) -> str:
        position = self.index + offset
        return self.tokens[position] if position < len(self.tokens) else ""

    def take(self, expected: str | None = None) -> str:
        value = self.peek()
        if not value or (expected is not None and value != expected):
            raise ValueError(f"Expected {expected or 'a token'}, got {value or 'end of input'}")
        self.index += 1
        return value

    def expression(self) -> Expression:
        steps = []
        while self.peek() and self.peek() != "=":
            base = self.take()
            direction = self.take()
            if self.peek() == "τ":
                self.take("τ")
                turns = sp.S.One
            else:
                self.take("(")
                if self.peek() == "τ":
                    turns = sp.S.One
                elif self.peek() == "-" and self.peek(1) == "τ":
                    self.take("-")
                    turns = -sp.S.One
                else:
                    turns = self.coefficient()
                    self.take("·")
                self.take("τ")
                self.take(")")
            step = SpinPower(base, direction, turns)
            step.epsilon_amount  # Validate the base and arrow even before evaluation.
            steps.append(step)
        if not steps:
            raise ValueError("Expected a spin expression")
        return Expression(tuple(steps))

    def coefficient(self) -> sp.Expr:
        value = self.product()
        while self.peek() in ("+", "-"):
            operation = self.take()
            term = self.product()
            value = value + term if operation == "+" else value - term
        return value

    def product(self) -> sp.Expr:
        value = self.factor()
        while True:
            next_token = self.peek()
            if next_token in ("*", "/") or (next_token == "·" and self.peek(1) != "τ"):
                operation = self.take()
                term = self.factor()
                if operation == "/":
                    # The notation's denominators are positive: numerals or prime bases.
                    if term.is_positive is not True:
                        raise ValueError("A divisor must be known positive (e.g. 2 or p)")
                    value /= term
                else:
                    value *= term
            elif next_token == "(" or (
                next_token not in ("", "τ", "ε") and next_token[0].isalnum()
            ):
                value *= self.factor()  # Attached/adjacent coefficients: 2t or p t.
            else:
                return value

    def factor(self) -> sp.Expr:
        token = self.take()
        if token in ("+", "-"):
            value = self.factor()
            return value if token == "+" else -value
        if token == "(":
            value = self.coefficient()
            self.take(")")
            return value
        if token.isdecimal():
            return sp.Integer(token)
        if token not in ("ε", "τ") and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", token):
            return symbol(token)
        raise ValueError(f"Expected a turn coefficient, got {token!r}")


def parse_expression(source: str) -> Expression:
    parser = _Parser(source)
    expression = parser.expression()
    if parser.peek():
        raise ValueError(f"Unexpected trailing token: {parser.peek()!r}")
    return expression


def parse_statement(source: str) -> Statement:
    parser = _Parser(source)
    lhs = parser.expression()
    parser.take("=")
    rhs = parser.expression()
    if parser.peek():
        raise ValueError(f"Unexpected trailing token: {parser.peek()!r}")
    return Statement(lhs, rhs)


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("statements", nargs="*", help="Quoted ε/τ equations; defaults to both examples")
    args = cli.parse_args()
    identities = []
    for source in args.statements or EXAMPLES:
        try:
            statement = parse_statement(source)
        except ValueError as error:
            cli.error(str(error))
        identities.append(statement.is_identity)
        print(source)
        print(f"  Normalized: {statement.lhs.normalized} = {statement.rhs.normalized}")
        print(f"  SymPy: {statement.grown_equation}")
        print(f"  Identity: {statement.is_identity}")
    return 0 if all(identities) else 1


if __name__ == "__main__":
    raise SystemExit(main())
