"""Why single-glyph involutions leave a positive fraction unmatched: large glyphs isolate.

For a glyph P > sqrt(N), the words m*P (m <= N/P) form a copy of G_{N/P}
(multiplying by P preserves single-glyph edges) and their only edges out of the
copy are m*P -> m, landing in [1, sqrt N). Hence

  def(N) >= sum_{sqrt N < P <= N} def(floor(N/P)) - floor(sqrt N)       (copy bound)
  def(N) >= sum_{sqrt N < P <= N} |L(N/P)|      - floor(sqrt N)         (walk bound)
  def(N) >= #{primes in (N/2, N]} - 1                                    (simplest)

and the same isolation holds for moves "add/remove an odd number of copies of one
glyph". This script checks the three bounds against the true deficiency, and also
computes the deficiency for the wider move set n <-> n*p^(odd).
"""
import numpy as np
from common import liouville
from extra_moves import edges_glyph, deficiency


def edges_odd_powers(N, primes):
    out = []
    for p in primes[primes <= N]:
        q = int(p)
        while q <= N:
            n = np.arange(1, N // q + 1)
            out.append((n, n * q))
            q *= int(p) * int(p)
    return out


if __name__ == "__main__":
    M = 10 ** 6
    lam, primes = liouville(M)
    L = np.cumsum(lam.astype(np.int64))
    # deficiency table for small x (needed by the copy bound)
    small = {}
    for x in range(1, 1001):
        small[x] = deficiency(x, lam, edges_glyph(x, lam, primes)) if x > 1 else 1
    print("N  def  copy_bound  walk_bound  primes(N/2,N]-1  def_oddpowers")
    for N in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
        d = deficiency(N, lam, edges_glyph(N, lam, primes))
        r = int(np.sqrt(N))
        P = primes[(primes > r) & (primes <= N)]
        x = N // P
        copyb = sum(small[int(v)] for v in x) - r
        walkb = int(np.abs(L[x]).sum()) - r
        simple = int(((primes > N // 2) & (primes <= N)).sum()) - 1
        dop = deficiency(N, lam, edges_odd_powers(N, primes))
        print(N, d, copyb, walkb, simple, dop, flush=True)
