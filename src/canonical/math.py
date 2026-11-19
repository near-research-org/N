"""Explicit mathematical interpretations of the canonical Bend compiler IR.

This module never parses N source.  The Bend frontend supplies terms and scope
boundaries; this layer translates those terms and verifies symbolic assignments.
``solved`` certifies the returned assignments against the equations and stated
domains.  It is not a completeness or uniqueness theorem for SymPy's solver.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Iterable, Mapping

import sympy as sp


class CanonicalMathError(ValueError):
    """Malformed compiler IR or invalid mathematical configuration."""


class UnsupportedInterpretation(CanonicalMathError):
    """The chosen interpretation supplies no meaning for this construction."""


class ScopedSymbol(sp.Dummy):
    """A fresh symbolic identity per scope, with the user's ordinary glyph."""

    def _sympystr(self, printer):
        return self.name

    def _latex(self, printer):
        return printer._print(sp.Symbol(self.name))


_MODES = {"real", "amount", "circle"}
_ASSUMPTIONS = {"real", "positive", "nonnegative", "negative", "nonpositive", "nonzero", "integer"}


def _glyph(value: Any) -> str:
    if not isinstance(value, str) or len(value) != 1 or not value.isalpha():
        raise CanonicalMathError("symbols must be single Unicode letters")
    return value


def _symbol_name(value: Any) -> str:
    if isinstance(value, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", value):
        return value
    return _glyph(value)


def _terms(terms: Any) -> tuple[dict, ...]:
    if not isinstance(terms, list) or not terms:
        raise CanonicalMathError("each expression must contain at least one term")
    result = []
    for term in terms:
        if not isinstance(term, dict) or set(term) - {"base", "amount", "direction", "unit"}:
            raise CanonicalMathError("invalid term fields")
        if not {"base", "amount", "direction"} <= set(term):
            raise CanonicalMathError("missing term fields")
        _symbol_name(term["base"])
        _symbol_name(term["amount"])
        if type(term["direction"]) is not int or term["direction"] not in (-1, 1):
            raise CanonicalMathError("direction must be the integer +1 or -1")
        if "unit" in term and term["unit"] != "τ":
            raise CanonicalMathError("the only parameterized amount unit is τ")
        result.append(dict(term))
    return tuple(result)


def _simplify(expr: sp.Expr) -> sp.Expr:
    # No force=True: logarithm and power laws require their actual domains.
    # Keep the final log-side equation expanded. simplify alone may recombine
    # x*log(A)-log(B) as log(A**x/B), hiding its linear dependence on x from
    # the solver even though A and B have explicitly positive domains.
    return sp.expand_log(sp.simplify(sp.expand_log(expr)))


def _safe_value(value: Any) -> sp.Expr:
    if isinstance(value, sp.Expr):
        result = value
    elif type(value) is int:
        result = sp.Integer(value)
    else:
        raise CanonicalMathError("input values must be integers or SymPy expressions; strings are not evaluated")
    if result.has(sp.nan, sp.zoo, sp.oo, -sp.oo):
        raise CanonicalMathError("input values must be finite")
    return result


@dataclass(frozen=True)
class ScopeModel:
    symbols: dict[str, sp.Symbol]
    equations: tuple[sp.Expr, ...]
    observations: tuple[sp.Expr, ...]
    base_symbols: frozenset[str]
    interpretation: str
    statements: tuple[dict, ...]
    assumptions: dict[str, dict[str, bool]]

    def _scalar(self, name: str) -> sp.Expr:
        if name == "τ":
            return sp.Integer(1)
        if name == "ε":
            return sp.E
        try:
            return self.symbols[name]
        except KeyError as error:
            raise CanonicalMathError(f"symbol {name!r} does not belong to this scope") from error

    def log_value(self, terms: list[dict], values: Mapping[str, Any] | None = None) -> sp.Expr:
        """Normalized accumulated amount in the positive-real interpretation."""
        terms = _terms(terms)
        for term in terms:
            base = self._substitute(self._scalar(term["base"]), values)
            if base.is_positive is not True:
                raise CanonicalMathError(f"real-power evaluation requires a provably positive base: {term['base']}")
        result = sp.Add(*(term["direction"] * self._scalar(term["amount"]) *
                          sp.log(self._scalar(term["base"])) for term in terms))
        return self._substitute(result, values)

    def _substitute(self, expr: sp.Expr, values: Mapping[str, Any] | None) -> sp.Expr:
        if values:
            unknown = set(values) - set(self.symbols)
            if unknown:
                raise CanonicalMathError(f"values supplied for unknown symbols: {sorted(unknown)}")
            assignment = {self.symbols[k]: _safe_value(v) for k, v in values.items()}
            if _conditions(self, assignment) == (sp.false,):
                raise CanonicalMathError("values violate the scope's stated domain")
            expr = expr.subs(assignment, simultaneous=True)
        return _simplify(expr)

    def value(self, terms: list[dict], values: Mapping[str, Any] | None = None,
              interpretation: str | None = None) -> sp.Expr:
        """Evaluate one IR expression under an explicitly chosen interpretation."""
        mode = interpretation or self.interpretation
        if mode not in _MODES:
            raise CanonicalMathError(f"unknown interpretation: {mode}")
        terms = _terms(terms)
        if mode == "real":
            return _simplify(sp.exp(self.log_value(list(terms), values)))
        bases = {term["base"] for term in terms}
        if mode == "circle" and bases != {"ε"}:
            raise UnsupportedInterpretation("circular conversion is defined only for epsilon bases")
        if mode == "amount" and len(bases) != 1:
            raise UnsupportedInterpretation("mixed-base amount comparison requires an explicit base conversion")
        if any(term["amount"] == "ε" for term in terms):
            raise UnsupportedInterpretation("epsilon as an amount needs an explicit amount interpretation")
        turns = self._substitute(sp.Add(*(term["direction"] * self._scalar(term["amount"])
                                          for term in terms)), values)
        return _simplify(sp.exp(2 * sp.pi * sp.I * turns)) if mode == "circle" else turns


def translate_scope(scope: dict, *, interpretation: str = "real",
                    assumptions: Mapping[str, Mapping[str, bool]] | None = None) -> ScopeModel:
    """Translate compiler IR into exact equations, preserving scope boundaries."""
    if interpretation not in _MODES:
        raise CanonicalMathError(f"unknown interpretation: {interpretation}")
    if not isinstance(scope, dict) or set(scope) != {"statements"}:
        raise CanonicalMathError("scope must contain only statements")
    raw = scope["statements"]
    if not isinstance(raw, list) or not raw:
        raise CanonicalMathError("scope must contain at least one statement or expression")
    statements, names, bases = [], set(), set()
    for statement in raw:
        if not isinstance(statement, dict) or set(statement) != {"line", "lhs", "rhs"}:
            raise CanonicalMathError("invalid statement fields")
        if type(statement["line"]) is not int or statement["line"] < 1:
            raise CanonicalMathError("line must be a positive integer")
        left = list(_terms(statement["lhs"]))
        right = None if statement["rhs"] is None else list(_terms(statement["rhs"]))
        for term in left + (right or []):
            names.update((term["base"], term["amount"]))
            bases.add(term["base"])
        if interpretation == "amount" and right is not None:
            if len({term["base"] for term in left + right}) != 1:
                raise UnsupportedInterpretation("amount equations must compare a common base; use an explicit real conversion for mixed bases")
        statements.append({"line": statement["line"], "lhs": left, "rhs": right})
    names -= {"ε", "τ"}
    requested = {name: dict(props) for name, props in (assumptions or {}).items()}
    if set(requested) - names:
        raise CanonicalMathError("assumptions must refer to symbols in this scope")
    symbols, domains = {}, {}
    for name in sorted(names):
        props = requested.get(name, {})
        if set(props) - _ASSUMPTIONS or any(type(value) is not bool for value in props.values()):
            raise CanonicalMathError(f"unsupported assumptions for {name}")
        if props.get("real") is False:
            raise CanonicalMathError("amount coordinates are real in these interpretations")
        props = {"real": True, **props}
        if interpretation == "real" and name in bases:
            if props.get("positive") is False:
                raise CanonicalMathError(f"base {name} must be positive")
            props["positive"] = True
        try:
            symbols[name] = ScopedSymbol(name, **props)
        except ValueError as error:
            raise CanonicalMathError(f"inconsistent assumptions for {name}: {error}") from error
        domains[name] = props
    preliminary = ScopeModel(symbols, (), (), frozenset(bases - {"ε", "τ"}),
                             interpretation, tuple(statements), domains)
    equations, observations = [], []
    for statement in statements:
        if statement["rhs"] is None:
            observations.append(preliminary.value(statement["lhs"]))
        elif interpretation == "real":
            equations.append(_simplify(preliminary.log_value(statement["lhs"]) -
                                       preliminary.log_value(statement["rhs"])))
        else:
            equations.append(_simplify(preliminary.value(statement["lhs"]) -
                                       preliminary.value(statement["rhs"])))
    return ScopeModel(symbols, tuple(equations), tuple(observations), preliminary.base_symbols,
                      interpretation, tuple(statements), domains)


@dataclass(frozen=True)
class SolveResult:
    status: str
    solutions: tuple[dict[str, sp.Expr], ...]
    residuals: tuple[tuple[sp.Expr, ...], ...]
    conditions: tuple[tuple[sp.Expr, ...], ...]
    model: ScopeModel
    diagnostics: tuple[str, ...] = ()


def _conditions(model: ScopeModel, assignment: Mapping[sp.Symbol, sp.Expr]) -> tuple[sp.Expr, ...]:
    conditions: list[sp.Expr] = []
    for name, symbol in model.symbols.items():
        value = assignment.get(symbol, symbol)
        if value.has(sp.nan, sp.zoo, sp.oo, -sp.oo):
            return (sp.false,)
        props = model.assumptions[name]
        relations = {
            "positive": lambda: sp.Gt(value, 0),
            "nonnegative": lambda: sp.Ge(value, 0),
            "negative": lambda: sp.Lt(value, 0),
            "nonpositive": lambda: sp.Le(value, 0),
            "nonzero": lambda: sp.Ne(value, 0),
            "real": lambda: sp.Eq(sp.im(value), 0),
            "integer": lambda: sp.Contains(value, sp.S.Integers),
        }
        for prop, setting in props.items():
            condition = relations[prop]()
            if not setting:
                condition = sp.Not(condition)
            condition = sp.simplify(condition)
            if condition is sp.false:
                return (sp.false,)
            if condition is not sp.true and condition not in conditions:
                conditions.append(condition)
        # Candidate algebraic elimination must not silently discard singular inputs.
        denominator = sp.denom(sp.together(value))
        if denominator != 1:
            condition = sp.simplify(sp.Ne(denominator, 0))
            if condition is sp.false:
                return (sp.false,)
            if condition is not sp.true and condition not in conditions:
                conditions.append(condition)
    return tuple(conditions)


def _inconsistent(equations: list[sp.Expr], unknowns: list[sp.Symbol]) -> bool:
    """Conservative contradiction checks; a failed general solve is not a proof."""
    if any(eq.is_zero is False and not eq.free_symbols for eq in equations):
        return True
    if any(eq.is_positive is True or eq.is_negative is True for eq in equations):
        return True
    # Relax logarithms of dependent quantities to independent real variables.
    # Inconsistency of this larger algebraic system also disproves the original.
    # This catches log(A)=0 together with q*log(A)=1 without cancelling log(A).
    logarithms = set().union(*(eq.atoms(sp.log) for eq in equations)) if equations else set()
    relaxed_logs = {log: sp.Dummy(real=True) for log in logarithms
                    if log.free_symbols and log.free_symbols <= set(unknowns)}
    polynomial_equations = [eq.xreplace(relaxed_logs) for eq in equations]
    polynomial_unknowns = [*unknowns, *relaxed_logs.values()]
    if (polynomial_unknowns and polynomial_equations
            and all(eq.is_polynomial(*polynomial_unknowns) for eq in polynomial_equations)
            and not set().union(*(eq.free_symbols for eq in polynomial_equations)) - set(polynomial_unknowns)):
        try:
            basis = sp.groebner(polynomial_equations, *polynomial_unknowns)
            # Do not treat independent parameters as invertible coefficients.
            return any(poly.as_expr() == 1 for poly in basis.polys)
        except (sp.PolynomialError, ValueError):
            pass
    if len(unknowns) == 1:
        try:
            return any(sp.solveset(eq, unknowns[0], domain=sp.S.Reals) is sp.S.EmptySet
                       for eq in equations)
        except (NotImplementedError, ValueError):
            pass
    return False


def _subsumed(candidate: Mapping[str, sp.Expr], conditions: tuple[sp.Expr, ...],
              other: Mapping[str, sp.Expr]) -> bool:
    """Prove a conditional branch adds no assignments to an unconditional one.

    For example, the negative square root satisfies a nonnegative root domain
    only at zero, where it is already the positive-root branch.  The proof here
    uses exact univariate inequalities, never numerical sampling.
    """
    if set(candidate) != set(other):
        return False
    for name, value in candidate.items():
        difference = _simplify(value - other[name])
        if difference == 0:
            continue
        relations = [*conditions, sp.Ne(difference, 0)]
        free = set().union(*(item.free_symbols for item in relations))
        if len(free) > 1:
            return False
        try:
            if sp.reduce_inequalities(relations, list(free)) is not sp.false:
                return False
        except (NotImplementedError, ValueError, TypeError):
            return False
    return True


def solve_scope(scope: dict, *, inputs: Iterable[str] | Mapping[str, Any] = (),
                assumptions: Mapping[str, Mapping[str, bool]] | None = None,
                interpretation: str = "real") -> SolveResult:
    """Derive and check assignments from a scope, with explicit free inputs.

    Mapping values of None retain a named symbolic input. Numeric or SymPy
    values bind an input. An iterable names independent symbolic inputs.
    Conditions and unresolved variables are never silently treated as proved.
    """
    model = translate_scope(scope, interpretation=interpretation, assumptions=assumptions)
    bindings = dict(inputs) if isinstance(inputs, Mapping) else dict.fromkeys(inputs)
    if set(bindings) - set(model.symbols):
        raise CanonicalMathError("inputs must refer to symbols in this scope")
    fixed = {model.symbols[name]: model.symbols[name] if value is None else _safe_value(value)
             for name, value in bindings.items()}
    if _conditions(model, fixed) == (sp.false,):
        return SolveResult("inconsistent", (), (), (), model, ("an input violates its stated domain",))
    equations = [_simplify(eq.subs(fixed, simultaneous=True)) for eq in model.equations]
    unknowns = [symbol for name, symbol in model.symbols.items() if name not in bindings]
    if _inconsistent(equations, unknowns):
        return SolveResult("inconsistent", (), (), (), model, ("the equations imply a contradiction",))
    active = [eq for eq in equations if eq != 0]
    if interpretation == "circle" and active and unknowns:
        return SolveResult("unresolved", (), (tuple(equations),), (), model,
                           ("circular equations may have infinitely many winding branches; no principal branch is assumed",))
    if not active or not unknowns:
        candidates = [{}]
    else:
        try:
            candidates = sp.solve(active, unknowns, dict=True)
        except (NotImplementedError, ValueError, TypeError, ZeroDivisionError) as error:
            return SolveResult("unresolved", (), (tuple(equations),), (), model, (str(error),))
    if not candidates:
        return SolveResult("unresolved", (), (tuple(equations),), (), model,
                           ("the solver produced no assignments; this alone does not prove inconsistency",))
    solutions, residuals, conditions, kinds = [], [], [], []
    rejected_domains = 0
    for candidate in candidates:
        derived = dict(candidate)
        # Resolve triangular assignments without interpreting unbound symbols as zero.
        for _ in range(len(derived) + 1):
            updated = {var: _simplify(value.subs({k: v for k, v in derived.items() if k != var}, simultaneous=True))
                       for var, value in derived.items()}
            if updated == derived:
                break
            derived = updated
        assignment = {**fixed, **derived}
        branch_conditions = _conditions(model, assignment)
        if branch_conditions == (sp.false,):
            rejected_domains += 1
            continue
        branch_residuals = tuple(_simplify(eq.subs(assignment, simultaneous=True)) for eq in model.equations)
        if any(eq.is_zero is False and not eq.free_symbols for eq in branch_residuals):
            continue
        unresolved = set(unknowns) - set(assignment)
        unresolved |= set().union(*(value.free_symbols for value in assignment.values())) & set(unknowns)
        if any(eq != 0 for eq in branch_residuals):
            kind = "unresolved"
        elif unresolved:
            kind = "underdetermined"
        elif branch_conditions:
            kind = "conditional"
        else:
            kind = "solved"
        solutions.append({name: assignment[symbol] for name, symbol in model.symbols.items() if symbol in assignment})
        residuals.append(branch_residuals)
        conditions.append(branch_conditions)
        kinds.append(kind)
    if not solutions:
        return SolveResult("unresolved", (), (tuple(equations),), (), model,
                           (f"no verified branch remains ({rejected_domains} rejected by domains)",))
    keep = []
    for index, solution in enumerate(solutions):
        duplicate = any(solution == solutions[j] and conditions[index] == conditions[j] for j in keep)
        subsumed = conditions[index] and any(
            index != j and kinds[j] == "solved" and _subsumed(solution, conditions[index], other)
            for j, other in enumerate(solutions))
        if not duplicate and not subsumed:
            keep.append(index)
    solutions = [solutions[j] for j in keep]
    residuals = [residuals[j] for j in keep]
    conditions = [conditions[j] for j in keep]
    kinds = [kinds[j] for j in keep]
    priority = ["unresolved", "underdetermined", "conditional"]
    status = next((kind for kind in priority if kind in kinds), "multiple" if len(solutions) > 1 else "solved")
    return SolveResult(status, tuple(solutions), tuple(residuals), tuple(conditions), model)
