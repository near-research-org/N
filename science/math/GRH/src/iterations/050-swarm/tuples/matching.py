"""Best possible involution that uses single-glyph moves only.

Graph G_N: vertices 1..N, edge n -- n*p whenever n*p <= N (p a glyph, i.e. prime).
Every edge joins opposite directions, so a matching in G_N IS a sign-reversing
involution whose moves are "add/remove one glyph". The fewest unmatched words is
N - 2*(maximum matching). It is always >= |L(N)|.

Question: does the single-glyph graph reach the floor |L(N)|, and how many glyphs
(primes <= y) does it need?
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from common import liouville


def deficiency(N, lam, primes, ymax=None, square_moves=False):
    plus = np.nonzero(lam[1:N + 1] == 1)[0] + 1
    minus = np.nonzero(lam[1:N + 1] == -1)[0] + 1
    idx = np.full(N + 1, -1, dtype=np.int64)
    idx[plus] = np.arange(len(plus))
    idx[minus] = np.arange(len(minus))
    rows, cols = [], []
    ps = primes[primes <= N]
    if ymax is not None:
        ps = ps[ps <= ymax]
    for p in ps:
        n = np.arange(1, N // p + 1)
        m = n * p
        a = np.where(lam[n] == 1, n, m)   # plus end
        b = np.where(lam[n] == 1, m, n)   # minus end
        rows.append(idx[a]); cols.append(idx[b])
    if not rows:
        return N
    r = np.concatenate(rows); c = np.concatenate(cols)
    G = csr_matrix((np.ones(len(r), dtype=np.int8), (r, c)), shape=(len(plus), len(minus)))
    match = maximum_bipartite_matching(G, perm_type='column')
    msize = int((match >= 0).sum())
    return N - 2 * msize


if __name__ == "__main__":
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 5
    lam, primes = liouville(Nmax)
    L = np.cumsum(lam.astype(np.int64))
    print("N, |L(N)|, deficiency(all glyphs), deficiency(y=2,3,5,7,11,13,100)")
    for N in [10, 30, 100, 300, 1000, 3000, 10 ** 4, 3 * 10 ** 4, 10 ** 5, 3 * 10 ** 5, 10 ** 6]:
        if N > Nmax:
            break
        d = deficiency(N, lam, primes)
        ys = [deficiency(N, lam, primes, ymax=y) for y in (2, 3, 5, 7, 11, 13, 100)]
        print(N, abs(int(L[N])), d, ys, flush=True)
