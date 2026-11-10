"""Prototype: N records with no marks, read as positions on the circle.

Rules:

  p          any prime, the same p everywhere in a record
  N          any natural (N >= 1), the same N everywhere in a record
  τ2, τp     rings take only primes; a word τaτb… is one ring of size a·b…
  →k, →N, →p spin that many clicks; repeated arrows multiply (→a→b is a·b clicks)
  →          a full spin: as many clicks as the ring that follows
  →→a        a full spin in front of an arrow stacks that arrow a full spin:
             on τp, →→N is →N stacked p times, which is N^p clicks

A side →…W is a position on the circle: clicks / |W|, counting full turns as
home. A bare word W is home. ≅ compares positions.

  holds    proved for every choice: the difference is a whole number of turns
  depends  true for some choices and false for others (witnesses given)
  never?   false for every choice tried (no proof)

  python3 nodial.py '<record>' …
"""

import sys
from collections import Counter
from fractions import Fraction
from itertools import product

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]


def lex(side):
    out, i = [], 0
    while i < len(side):
        c = side[i]
        if c.isspace():
            i += 1
            continue
        j = i + 1
        while j < len(side) and (side[j].isdigit() or side[j] in "Np"):
            j += 1
        body = side[i + 1:j]
        if c == "→":
            out.append(("spin", body or None))
        elif c == "τ":
            assert body and (body == "p" or body.isdigit()), f"τ{body}: rings take only primes"
            if body.isdigit():
                n = int(body)
                assert n == 1 or all(n % d for d in range(2, int(n ** 0.5) + 1)), f"τ{n}: rings take only primes"
            out.append(("ring", body))
        else:
            raise SyntaxError(f"unexpected {c!r} in {side!r}")
        i = j
    return out


# A polynomial in N and p: Counter mapping (power of N, power of p) to an integer coefficient.
def poly_const(c):
    return Counter({(0, 0): c}) if c else Counter()


def poly_mul(a, b):
    out = Counter()
    for (n1, p1), c1 in a.items():
        for (n2, p2), c2 in b.items():
            out[(n1 + n2, p1 + p2)] += c1 * c2
    return Counter({k: v for k, v in out.items() if v})


def poly_sub(a, b):
    out = Counter(a)
    out.subtract(b)
    return Counter({k: v for k, v in out.items() if v})


def poly_eval(a, N, p):
    return sum(c * N ** i * p ** j for (i, j), c in a.items())


def read_stacked(side):
    """Numeric reader that supports stacking: returns a function (N, p) -> (clicks, ring size)."""
    toks = lex(side)
    spins = []
    while toks and toks[0][0] == "spin":
        spins.append(toks.pop(0)[1])
    labels = [t[1] for t in toks]

    def at(N, p):
        size = 1
        for l in labels:
            size *= p if l == "p" else int(l)
        val = lambda s: size if s is None else N if s == "N" else p if s == "p" else int(s)
        clicks, i = 1, 0
        while i < len(spins):
            if spins[i] is None and i + 1 < len(spins):
                clicks *= val(spins[i + 1]) ** size
                i += 2
            else:
                clicks *= val(spins[i])
                i += 1
        return clicks, size
    return at


def read(side):
    """Return (clicks, ring) as polynomials in N and p."""
    toks = lex(side)
    spins = []
    while toks and toks[0][0] == "spin":
        spins.append(toks.pop(0)[1])
    assert toks and all(t[0] == "ring" for t in toks), f"{side!r}: arrows, then one word of rings"
    ring = poly_const(1)
    for _, label in toks:
        ring = poly_mul(ring, Counter({(0, 1): 1}) if label == "p" else poly_const(int(label)))
    if not spins:
        return poly_const(0), ring
    clicks = poly_const(1)
    for s in spins:
        if s is None:
            term = ring
        elif s == "N":
            term = Counter({(1, 0): 1})
        elif s == "p":
            term = Counter({(0, 1): 1})
        else:
            term = poly_const(int(s))
        clicks = poly_mul(clicks, term)
    return clicks, ring


def divisible(diff, modulus):
    """Sufficient test that diff is a multiple of modulus for every N and p:
    modulus is a single term c·p^k, and every term of diff carries c and p^k."""
    if len(modulus) != 1:
        return False
    ((mn, mp), mc), = modulus.items()
    return mn == 0 and all(i >= mn and j >= mp and c % mc == 0 for (i, j), c in diff.items())


def check_stacked(lhs, rhs):
    L, R = read_stacked(lhs), read_stacked(rhs)
    yes = no = None
    for N, p in product(range(1, 31), PRIMES):
        (cl, rl), (cr, rr) = L(N, p), R(N, p)
        ok = (cl * rr - cr * rl) % (rl * rr) == 0
        yes = yes or ({"N": N, "p": p} if ok else None)
        no = no or ({"N": N, "p": p} if not ok else None)
    if yes and no:
        return "depends", f"true at {yes}, false at {no}"
    return ("holds?" if yes else "never?"), "every choice tried agrees; no proof (stacking)"


def check(record):
    lhs, rhs = (s.strip() for s in record.split("≅"))
    if any(a is None and b[0] == "spin" for side in (lhs, rhs) for a, b in zip([t[1] if t[0] == "spin" else 0 for t in lex(side)], lex(side)[1:])):
        return check_stacked(lhs, rhs)
    (cl, rl), (cr, rr) = read(lhs), read(rhs)
    diff = poly_sub(poly_mul(cl, rr), poly_mul(cr, rl))      # cl/rl − cr/rr, times rl·rr
    modulus = poly_mul(rl, rr)
    if divisible(diff, modulus):
        return "holds", "the two positions differ by whole turns for every choice"
    yes = no = None
    for N, p in product(range(1, 31), PRIMES):
        ok = poly_eval(diff, N, p) % poly_eval(modulus, N, p) == 0
        yes = yes or ({"N": N, "p": p} if ok else None)
        no = no or ({"N": N, "p": p} if not ok else None)
    if yes and no:
        return "depends", f"true at {yes}, false at {no}"
    return ("holds?" if yes else "never?"), "every choice tried agrees; no proof"


if __name__ == "__main__":
    for rec in sys.argv[1:]:
        verdict, why = check(rec)
        print(f"{rec:22} {verdict:8} {why}")
