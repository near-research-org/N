"""Flowers (unordered rooted trees: a center with what is around it) and the counting numbers.

Matula–Göbel: a lone center is 1; a center whose petals are flowers T1 … Tk is
p(T1)·…·p(Tk), where p(n) is the n-th prime. This is a bijection between flowers
(up to isomorphism, no order, no labels) and the positive integers.
  - merging two flowers at their center    = multiplication
  - putting a new center around a flower    = the prime indexed by it
  - the next number (+1)                    = no simple move on flowers
"""
from functools import lru_cache
from sympy import factorint, prime, primepi

@lru_cache(None)
def flower(n):
    """Canonical text form: ( … ) is a center, its contents are its petals, sorted."""
    if n == 1:
        return "()"
    petals = []
    for p, e in factorint(n).items():
        petals += [flower(int(primepi(p)))] * e
    return "(" + "".join(sorted(petals)) + ")"

def number(f):
    """Read a flower back into a count."""
    inner, depth, cur, out = f[1:-1], 0, "", 1
    for ch in inner:
        cur += ch
        depth += 1 if ch == "(" else -1
        if depth == 0:
            out *= prime(number(cur))
            cur = ""
    return out

for n in range(1, 17):
    f = flower(n)
    assert number(f) == n
    print(f"{n:>3}  {f}")
def petals(f):
    """The flowers around a flower's center."""
    out, depth, cur = [], 0, ""
    for ch in f[1:-1]:
        cur += ch
        depth += 1 if ch == "(" else -1
        if depth == 0:
            out.append(cur)
            cur = ""
    return out

# merging two flowers at their center multiplies
for a, b in [(6, 10), (4, 9), (7, 7)]:
    merged = "(" + "".join(sorted(petals(flower(a)) + petals(flower(b)))) + ")"
    print(f"merge {a} and {b} at the center: {merged} = {number(merged)}")
# a new center around a flower is the prime indexed by it
for n in [1, 2, 3, 4, 10]:
    print(f"a center around {n}: ({flower(n)}) = {number('(' + flower(n) + ')')}")
# the next number: no simple move
for n in [7, 8, 9, 15, 16]:
    print(f"{n} {flower(n)}  ->  {n + 1} {flower(n + 1)}")
