"""What extra move must be added to single-glyph moves?

Maximum matching deficiency (fewest unmatched words of any sign-reversing
involution using only the allowed moves) on 1..N for move sets:

  G    : add/remove one glyph           n <-> n*p
  C_h  : chain steps                    n <-> n+j, 1 <= j <= h (only if directions differ)
  G+C_h: both
  G+S  : glyph moves plus "split a glyph": m*P <-> m*q*r (one glyph replaced by two),
         restricted to P = largest glyph of the word and q*r in [P/c, c*P]
         (a size-local substitution)
"""
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from common import liouville


def build(N, lam):
    plus = np.nonzero(lam[1:N + 1] == 1)[0] + 1
    minus = np.nonzero(lam[1:N + 1] == -1)[0] + 1
    idx = np.full(N + 1, -1, dtype=np.int64)
    idx[plus] = np.arange(len(plus)); idx[minus] = np.arange(len(minus))
    return plus, minus, idx


def edges_glyph(N, lam, primes):
    out = []
    for p in primes[primes <= N]:
        n = np.arange(1, N // p + 1)
        out.append((n, n * p))
    return out


def edges_chain(N, lam, h):
    out = []
    for j in range(1, h + 1):
        n = np.arange(1, N - j + 1)
        m = n + j
        keep = lam[n] != lam[m]
        out.append((n[keep], m[keep]))
    return out


def edges_split(N, lam, primes, lpf, c=2.0):
    """m*P <-> m*q*r with P = largest prime of mP, q<=r primes, qr in [P/c, cP], mqr<=N."""
    out_a, out_b = [], []
    ps = primes[primes <= N]
    # semiprimes qr <= N by value
    semis = []
    small = ps[ps <= int(N ** 0.5) + 1]
    for q in small:
        rs = ps[(ps >= q) & (ps <= N // q)]
        semis.append(q * rs)
    semis = np.sort(np.concatenate(semis)) if semis else np.array([], dtype=np.int64)
    for P in ps:
        lo, hi = int(np.ceil(P / c)), int(c * P)
        sq = semis[(semis >= lo) & (semis <= hi)]
        if len(sq) == 0:
            continue
        mmax = N // P
        m = np.arange(1, mmax + 1)
        m = m[lpf[m] <= P]  # P is the largest glyph of mP
        if len(m) == 0:
            continue
        A = (m[:, None] * P)
        B = (m[:, None] * sq[None, :])
        ok = B <= N
        out_a.append(np.broadcast_to(A, B.shape)[ok]); out_b.append(B[ok])
    if out_a:
        return [(np.concatenate(out_a), np.concatenate(out_b))]
    return []


def deficiency(N, lam, edge_lists):
    plus, minus, idx = build(N, lam)
    rr, cc = [], []
    for a, b in edge_lists:
        a = np.asarray(a); b = np.asarray(b)
        pa = lam[a] == 1
        rr.append(idx[np.where(pa, a, b)]); cc.append(idx[np.where(pa, b, a)])
    r = np.concatenate(rr); c = np.concatenate(cc)
    G = csr_matrix((np.ones(len(r), dtype=np.int8), (r, c)), shape=(len(plus), len(minus)))
    G.sum_duplicates()
    m = maximum_bipartite_matching(G, perm_type='column')
    return N - 2 * int((m >= 0).sum())


if __name__ == "__main__":
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 5
    lam, primes = liouville(Nmax)
    lpf = np.ones(Nmax + 1, dtype=np.int64)
    for p in primes:
        lpf[p::p] = p
    L = np.cumsum(lam.astype(np.int64))
    print("N |L| G C1 C2 C4 C16 G+C1 G+C2 G+C4 G+S(c=2) G+S(c=1.1)")
    for N in [100, 1000, 10 ** 4, 10 ** 5, 10 ** 6]:
        if N > Nmax:
            break
        g = edges_glyph(N, lam, primes)
        row = [N, abs(int(L[N])), deficiency(N, lam, g)]
        for h in (1, 2, 4, 16):
            row.append(deficiency(N, lam, edges_chain(N, lam, h)))
        for h in (1, 2, 4):
            row.append(deficiency(N, lam, g + edges_chain(N, lam, h)))
        if N <= 10 ** 5:
            row.append(deficiency(N, lam, g + edges_split(N, lam, primes, lpf, 2.0)))
            row.append(deficiency(N, lam, g + edges_split(N, lam, primes, lpf, 1.1)))
        print(*row, flush=True)
