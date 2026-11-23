"""Finite checker for the locked rules, revision 2 (2026-11-03).

N is positive (1..40 in the sample); p ranges over PRIMES below. Every
occurrence of a letter uses the SAME value throughout a record.

  τ2, τp     prime gears; τ1 and composite literal gears are invalid
  τN         N's prime-factor word (empty when N = 1)
  τ2τ3       a train, with whole-number value 6
  →k, ←k     signed clicks; adjacent clicks add, counts are required
  →2τ3       position 2 on the train of size 3, reduced modulo 3
  ↻kW, ↺kW   |W|**k, |W|**(-k); a bare turn glyph has count 1
  ↻2↺1τN     spin counts add, giving N
  ↻τN↺1τ2    separate spun trains multiply, giving N/2 exactly
  ↻τN↻       standalone output-direction check; each gear flips the turn
  A ≅ B      compare under the same assignment, without an existential RHS

Spins normally denote numbers. Only a SINGLE BARE spin may also mean home
when compared with an explicit click position on the same train. Thus
↻τ2 ≅ τ2 is numeric, while →Nτ2 ≅ ↻τ2 tests evenness. Explicit counted
spins, bare words, and positions on different trains are not coerced.

Output-direction checks currently take one train and one spin glyph with
a positive count; repeated prefixes, multiple trains, and zero-spin
directions are left undefined. This prototype requires explicit click
counts: use →1 or ←1; it does not parse the README's bare RH walk steps.
Acting on a ring with a spin, fractional spin counts, and the other open
syntax in the README are not implemented.

holds?/never? describe only the finite sample, never a universal proof.
depends includes both a true witness and a false witness.

  python3 -B nplay.py '→Nτ2 ≅ ↻τ2' '↻2τN↻'
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


class NotationError(ValueError):
    """An invalid record or an interpretation not defined by this prototype."""


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def gear_count(n):
    """Number of prime factors with multiplicity; the word of 1 is empty."""
    count, divisor = 0, 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            count += 1
            n //= divisor
        divisor += 1
    return count + (n > 1)


@dataclass(frozen=True)
class Token:
    kind: str
    glyph: str
    count: str | None

    def value(self, N, p):
        return N if self.count == "N" else p if self.count == "p" else int(self.count or "1")


def lex(side):
    tokens, i = [], 0
    while i < len(side):
        c = side[i]
        if c.isspace():
            i += 1
            continue
        if c not in "τ→←↻↺":
            raise NotationError(f"unexpected {c!r} at character {i + 1}; counts are integers, N, or p")
        j = i + 1
        if j < len(side) and side[j] in "Np":
            j += 1
        else:
            while j < len(side) and side[j] in "0123456789":
                j += 1
        count = side[i + 1:j] or None
        kind = "gear" if c == "τ" else "click" if c in "→←" else "spin"
        if kind == "gear" and count not in ("N", "p"):
            if count is None:
                raise NotationError("τ needs a prime, p, or N immediately after it")
            if not is_prime(int(count)):
                raise NotationError(f"τ{count}: literal gears must be prime; τ1 is not allowed")
        if kind == "click" and count is None:
            raise NotationError(f"{c} needs a count; use {c}1 for one click and ↻/↺ for spins")
        tokens.append(Token(kind, c, count))
        i = j
    if not tokens:
        raise NotationError("empty side")
    return tokens


@dataclass(frozen=True)
class Value:
    kind: str
    amount: Fraction | int | bool
    train: int | None = None
    bare_spin: bool = False


@dataclass(frozen=True)
class Side:
    tokens: tuple
    clicks: tuple = ()
    groups: tuple = ()  # Each entry is (spin tokens, gear tokens).
    output: Token | None = None

    @property
    def variables(self):
        return {t.count for t in self.tokens if t.count in ("N", "p")}

    def __call__(self, N, p):
        if not isinstance(N, int) or isinstance(N, bool) or N < 1:
            raise NotationError("N must be a positive integer; τN at N=1 is the empty word")
        if not isinstance(p, int) or isinstance(p, bool) or not is_prime(p):
            raise NotationError("p must be prime")

        def size(gears):
            result = 1
            for gear in gears:
                result *= gear.value(N, p)
            return result

        if self.clicks:
            clicks = sum(t.value(N, p) * (1 if t.glyph == "→" else -1) for t in self.clicks)
            if not self.groups:
                return Value("number", Fraction(clicks))
            train = size(self.groups[0][1])
            return Value("position", clicks % train, train)

        if self.output:
            spins, gears = self.groups[0]
            spin = spins[0]
            count = spin.value(N, p)
            flips = sum(gear_count(t.value(N, p)) if t.count == "N" else 1 for t in gears)
            direction = (1 if spin.glyph == "↻" else -1) * (-1) ** (count * flips)
            return Value("direction", direction == (1 if self.output.glyph == "↻" else -1))

        number = Fraction(1)
        for spins, gears in self.groups:
            train = size(gears)
            count = sum(t.value(N, p) * (1 if t.glyph == "↻" else -1) for t in spins) if spins else 1
            number *= Fraction(train) ** count
        bare_spin = len(self.groups) == 1 and len(self.groups[0][0]) == 1 and self.groups[0][0][0].count is None
        return Value("number", number, train if bare_spin else None, bare_spin)


def read(side):
    """Parse a side, returning a callable evaluated at one shared (N, p)."""
    tokens = lex(side)
    body, output = tokens, None
    if len(tokens) > 1 and tokens[-1].kind == "spin" and tokens[-1].count is None:
        body, output = tokens[:-1], tokens[-1]
    clicks, groups, i = [], [], 0
    if body[0].kind == "click":
        while i < len(body) and body[i].kind == "click":
            clicks.append(body[i])
            i += 1
        gears = []
        while i < len(body) and body[i].kind == "gear":
            gears.append(body[i])
            i += 1
        if i != len(body) or output:
            raise NotationError("clicks may precede one train; syntax for a spin acting on a ring is still open")
        if gears:
            groups.append(((), tuple(gears)))
    elif body[0].kind == "gear":
        if any(t.kind != "gear" for t in body) or output:
            raise NotationError("a bare word is a number; start each spun train with ↻ or ↺")
        groups.append(((), tuple(body)))
    else:
        while i < len(body):
            spins, gears = [], []
            while i < len(body) and body[i].kind == "spin":
                spins.append(body[i])
                i += 1
            while i < len(body) and body[i].kind == "gear":
                gears.append(body[i])
                i += 1
            if not spins or not gears:
                raise NotationError("each spin group needs a train; a trailing output direction must be a bare ↻ or ↺")
            groups.append((tuple(spins), tuple(gears)))
        if output:
            if len(groups) != 1 or len(groups[0][0]) != 1:
                raise NotationError("output direction for multiple trains or repeated spin prefixes is not defined here")
            count = groups[0][0][0].count
            if count not in (None, "N", "p") and int(count) == 0:
                raise NotationError("zero spins have no defined output direction here")
    return Side(tuple(tokens), tuple(clicks), tuple(groups), output)


def same(a, b):
    """Compare numbers or positions on the same train, with narrow home coercion."""
    if a.kind == b.kind == "number":
        return a.amount == b.amount
    if a.kind == "position" and b.kind == "number" and b.bare_spin:
        b = Value("position", 0, b.train)
    elif b.kind == "position" and a.kind == "number" and a.bare_spin:
        a = Value("position", 0, a.train)
    if a.kind != "position" or b.kind != "position":
        raise NotationError("a number and a position do not compare; only a bare spin on the same train can mean home")
    if a.train != b.train:
        raise NotationError(f"positions need the same train (sizes {a.train} and {b.train})")
    return a.amount == b.amount


def check(record):
    """Return a finite-sample verdict and its witnesses or explicit scope."""
    count = record.count("≅")
    if count > 1:
        raise NotationError("a record must contain exactly one ≅, or be one output-direction check")
    if count == 1:
        lhs, rhs = (part.strip() for part in record.split("≅"))
        if not lhs or not rhs:
            raise NotationError("≅ needs a nonempty left side and right side")
        left, right = read(lhs), read(rhs)
        if left.output or right.output:
            raise NotationError("output-direction checks stand alone, without ≅")
    else:
        left, right = read(record.strip()), None
        if not left.output:
            raise NotationError("add ≅ and a right side, or a bare output direction after a spun train")

    variables = left.variables | (right.variables if right else set())
    Ns = range(1, 41) if "N" in variables else (1,)
    ps = PRIMES if "p" in variables else (2,)
    yes = no = None
    for N, p in product(Ns, ps):
        assignment = {key: value for key, value in (("N", N), ("p", p)) if key in variables}
        try:
            ok = same(left(N, p), right(N, p)) if right else left(N, p).amount
        except NotationError as error:
            raise NotationError(f"{error} at {assignment or 'the constant record'}") from None
        if ok and yes is None:
            yes = assignment
        if not ok and no is None:
            no = assignment

    if yes is not None and no is not None:
        return "depends", f"true at {yes}, false at {no} (same assignment throughout the record)"
    domain = []
    if "N" in variables:
        domain.append("N=1..40")
    if "p" in variables:
        domain.append("p in " + str(PRIMES))
    scope = "; ".join(domain) or "constant record"
    samples = len(Ns) * len(ps)
    outcome = "all" if yes is not None else "none of"
    return ("holds?" if yes is not None else "never?"), f"{outcome} {samples} sampled assignments satisfy the record ({scope}); finite evidence, not proof"


def main(argv=None):
    records = sys.argv[1:] if argv is None else argv
    if not records or records in (["-h"], ["--help"]):
        print(__doc__)
        return 0
    failed = False
    for record in records:
        try:
            verdict, why = check(record)
        except ValueError as error:
            verdict, why, failed = "error", str(error), True
        print(f"{record:20} {verdict:8} {why}")
    return 2 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
