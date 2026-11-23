"""Prototype: N records with more than one "any" variable.

Proposed rules (not yet in the N syntax files):

  τp, τp′, τp″, …   any prime ring; the same mark is the same ring
  →N, →N′, →p, …    spin any natural number of times (a prime is a natural)

Rings take only primes. Arrows take naturals.

Readings used here, from the historical N reader and the repetition rule:

  W           a word: a product of rings
  →kW         k clicks of ring W, which is the fraction k/|W| of a turn
  →a→bW       →a repeats what follows a times: a·b clicks of ring W
  →W          degree-two root of W

A record is checked "for every choice" of its variables:

  holds   both sides have the same normal form, so it is true for every choice
  never   an invariant separates the sides for every choice
  depends true for some choices and false for others (witnesses given)

  python3 nvars.py '<record>' …
"""

import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import product

MARKS = "′″‴"


def lex(side):
    out, i = [], 0
    while i < len(side):
        c = side[i]
        if c.isspace():
            i += 1
        elif c in "→←":
            j = i + 1
            while j < len(side) and (side[j].isdigit() or side[j] in "Np" or side[j] in MARKS):
                j += 1
            out.append(("spin", c, side[i + 1:j] or None))
            i = j
        elif c == "τ":
            j = i + 1
            while j < len(side) and (side[j].isdigit() or side[j] == "p" or side[j] in MARKS):
                j += 1
            label = side[i + 1:j]
            assert label, f"empty ring label in {side!r}"
            out.append(("ring", label))
            i = j
        else:
            raise SyntaxError(f"unexpected {c!r} in {side!r}")
    return out


class Word:
    """A product of rings: concrete primes with multiplicity, plus variable atoms."""

    def __init__(self, primes=None, atoms=None):
        self.primes, self.atoms = Counter(primes or {}), Counter(atoms or {})

    def __mul__(self, other):
        return Word(self.primes + other.primes, self.atoms + other.atoms)

    def __pow__(self, k):
        return Word({q: m * k for q, m in self.primes.items()}, {a: m * k for a, m in self.atoms.items()})

    def __eq__(self, other):
        return self.primes == other.primes and self.atoms == other.atoms

    def value(self, env):
        v = 1
        for q, m in self.primes.items():
            v *= q ** m
        for a, m in self.atoms.items():
            v *= env[a] ** m
        return v


def ring(label):
    if label.isdigit():
        n = int(label)
        assert n == 1 or all(n % d for d in range(2, math.isqrt(n) + 1)), f"τ{n}: ring labels are prime"
        return Word({n: 1} if n > 1 else {})
    return Word(atoms={label: 1})


def count_word(count):
    """A spin count as a word: a concrete natural by its prime rings, a variable as an atom."""
    if not count.isdigit():
        return Word(atoms={count: 1})
    n, primes, q = int(count), Counter(), 2
    assert n > 0, "a zero count is not supported here"
    while q * q <= n:
        while n % q == 0:
            primes[q] += 1
            n //= q
        q += 1
    if n > 1:
        primes[n] += 1
    return Word(primes)


def read(side):
    """Return ('word', W), ('clicks', counts, W) or ('root', W)."""
    toks = lex(side)
    spins = []
    while toks and toks[0][0] == "spin":
        assert toks[0][1] == "→", f"{side!r}: only forward spins are supported"
        spins.append(toks.pop(0)[2])
    assert toks and all(t[0] == "ring" for t in toks), f"{side!r}: spins must be followed by one word"
    w = Word()
    for t in toks:
        w = w * ring(t[1])
    if not spins:
        return ("word", w)
    if spins == [None]:
        return ("root", w)
    assert None not in spins, f"{side!r}: a root cannot be repeated here"
    return ("clicks", spins, w)


def fraction(form):
    """A reading without roots as (numerator word, denominator word)."""
    if form[0] == "word":
        return form[1], Word()
    _, counts, w = form
    top = Word()
    for c in counts:
        top = top * count_word(c)
    return top, w


def squared(form):
    """Square a reading into a pair (numerator word, denominator word)."""
    if form[0] == "word":
        return form[1] ** 2, Word()
    if form[0] == "root":
        return form[1], Word()
    _, counts, w = form
    top = Word()
    for c in counts:
        top = top * count_word(c)
    return top ** 2, w ** 2


def separated_by_parity(left, right):
    """True when, for some concrete prime, the multiplicities differ by an amount the
    variable atoms can never make up: their coefficients share a factor that the
    difference does not."""
    diff = Counter(left.atoms)
    diff.subtract(right.atoms)
    ring_vars = [a for a, m in diff.items() if a.startswith("p") and m]
    g = 0
    for a, m in diff.items():
        if not a.startswith("p"):
            g = math.gcd(g, abs(m))
    if ring_vars:
        # One prime ring τp and no concrete rings: count τp itself. Any word
        # contributes a multiple of g to it; τp contributes its own coefficient.
        if len(ring_vars) == 1 and not left.primes and not right.primes:
            d = diff[ring_vars[0]]
            if g == 0 or d % g:
                return "p", g
        return None
    for q in set(left.primes) | set(right.primes):
        d = left.primes[q] - right.primes[q]
        if d and (g == 0 or d % g):
            return q, g
    return None


def check(record):
    lhs, rhs = (s.strip() for s in record.split("≅"))
    L, R = read(lhs), read(rhs)
    if "root" in (L[0], R[0]):
        (ln, ld), (rn, rd) = squared(L), squared(R)
    else:
        (ln, ld), (rn, rd) = fraction(L), fraction(R)
    left, right = ln * rd, rn * ld          # cross-multiply: ln/ld = rn/rd
    if left == right:
        return "holds", "same normal form for every choice"
    sep = separated_by_parity(left, right)
    if sep:
        q, g = sep
        return "never", f"τ{q} appears a number of times that differs by a non-multiple of {g} on the two sides, for every choice"
    atoms = sorted(set(left.atoms) | set(right.atoms))
    choices = [[2, 3, 5, 7, 11] if a.startswith("p") else [1, 2, 3, 4, 5, 6, 8, 9, 10, 12] for a in atoms]
    yes = no = None
    for vals in product(*choices):
        env = dict(zip(atoms, vals))
        ok = left.value(env) == right.value(env)
        yes = yes or (env if ok else None)
        no = no or (env if not ok else None)
        if yes and no:
            return "depends", f"true at {yes}, false at {no}"
    return ("holds?" if yes else "never?"), "no invariant found; only small choices were tried"


if __name__ == "__main__":
    for rec in sys.argv[1:]:
        verdict, why = check(rec)
        print(f"{rec:28} {verdict:8} {why}")
