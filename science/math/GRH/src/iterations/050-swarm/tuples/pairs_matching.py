"""Best involution on PAIRS (a,b) in [1,N]^2 for a given move set.

Moves on a pair: apply a singleton move to one coordinate (Cartesian product
graph). Direction of (a,b) is lambda(a)lambda(b); the signed count is L(N)^2.
We compare the pair deficiency with the square of the singleton deficiency:
lifting to tuples helps only if def(pair) << def(single)^2.
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from common import liouville
from extra_moves import edges_glyph, edges_chain, deficiency as def1


def pair_def(N, lam, single_edges):
    sgn = np.outer(lam[1:N + 1], lam[1:N + 1]).ravel()  # index (a-1)*N+(b-1)
    plus = np.nonzero(sgn == 1)[0]; minus = np.nonzero(sgn == -1)[0]
    idx = np.full(N * N, -1, np.int64)
    idx[plus] = np.arange(len(plus)); idx[minus] = np.arange(len(minus))
    a_all = []
    b_all = []
    ar = np.arange(N)
    for u, v in single_edges:
        u = np.asarray(u) - 1; v = np.asarray(v) - 1
        # move in first coordinate: (u,b)-(v,b) for all b
        a_all.append((u[:, None] * N + ar[None, :]).ravel()); b_all.append((v[:, None] * N + ar[None, :]).ravel())
        # move in second coordinate
        a_all.append((ar[:, None] * N + u[None, :]).ravel()); b_all.append((ar[:, None] * N + v[None, :]).ravel())
    x = np.concatenate(a_all); y = np.concatenate(b_all)
    px = sgn[x] == 1
    r = idx[np.where(px, x, y)]; c = idx[np.where(px, y, x)]
    G = csr_matrix((np.ones(len(r), np.int8), (r, c)), shape=(len(plus), len(minus)))
    m = maximum_bipartite_matching(G, perm_type='column')
    return N * N - 2 * int((m >= 0).sum())


if __name__ == "__main__":
    lam, primes = liouville(10 ** 4)
    L = np.cumsum(lam.astype(np.int64))
    print("N  L^2  def_pair(G)  def1(G)^2  def_pair(G+C4)  def1(G+C4)^2  N^2")
    for N in [30, 100, 300, 600, 1000]:
        g = edges_glyph(N, lam, primes)
        gc = g + edges_chain(N, lam, 4)
        d1 = def1(N, lam, g); d1c = def1(N, lam, gc)
        print(N, int(L[N]) ** 2, pair_def(N, lam, g), d1 ** 2, pair_def(N, lam, gc), d1c ** 2, N * N, flush=True)
