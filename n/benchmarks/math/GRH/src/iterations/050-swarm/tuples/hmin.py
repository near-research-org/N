"""Smallest chain-step length h such that glyph moves + chain steps n<->n+j (j<=h)
reach the floor |L(N)| (maximum matching)."""
import sys
import numpy as np
from common import liouville
from extra_moves import edges_glyph, edges_chain, deficiency
Nmax = int(sys.argv[1])
lam, primes = liouville(Nmax)
L = np.cumsum(lam.astype(np.int64))
for N in [int(x) for x in sys.argv[2].split(",")]:
    g = edges_glyph(N, lam, primes)
    row = []
    for h in range(1, 40):
        d = deficiency(N, lam, g + edges_chain(N, lam, h))
        row.append((h, d))
        if d == abs(int(L[N])):
            break
    print("N", N, "|L|", abs(int(L[N])), "h:def", row, flush=True)
