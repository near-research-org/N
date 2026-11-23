"""G + C_h at large N: does adding chain steps of length <= h reach the floor |L(N)|?"""
import sys
import numpy as np
from common import liouville
from extra_moves import edges_glyph, edges_chain, edges_split, deficiency
N = int(sys.argv[1])
lam, primes = liouville(N)
L = np.cumsum(lam.astype(np.int64))
g = edges_glyph(N, lam, primes)
print("N", N, "|L|", abs(int(L[N])), flush=True)
for h in [int(x) for x in sys.argv[2].split(",")]:
    print("h", h, "def(G+C_h)", deficiency(N, lam, g + edges_chain(N, lam, h)), flush=True)
if len(sys.argv) > 3:
    lpf = np.ones(N + 1, dtype=np.int64)
    for p in primes:
        lpf[p::p] = p
    for c in [float(x) for x in sys.argv[3].split(",")]:
        print("split c", c, "def(G+S)", deficiency(N, lam, g + edges_split(N, lam, primes, lpf, c)), flush=True)
