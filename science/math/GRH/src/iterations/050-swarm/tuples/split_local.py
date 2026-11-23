"""Two follow-ups.

(A) The smallest size-aware substitution that frees the large glyphs:
    "halve a glyph": m*P <-> m*2*r, r one of the K glyphs nearest to P/2.
    Max-matching deficiency of glyph moves + halving, versus |L(N)|.

(B) A LOCAL rule with chain steps: run the fiber rule (greedy.py), then scan the
    survivors in chain order with a stack and cancel the top against the next
    survivor when directions differ and the chain distance is <= h.
    (With h = infinity this is bracket cancellation and leaves exactly |L(N)|:
    the walk itself. Finite h measures how far the chain must reach.)
"""
import sys
import numpy as np
from common import liouville
from extra_moves import edges_glyph, deficiency
from greedy import run


def edges_halve(N, primes, K):
    ps = primes[primes <= N]
    out = []
    for P in ps:
        if P < 5:
            continue
        # K primes nearest to P/2
        j = np.searchsorted(ps, P / 2)
        cand = ps[max(0, j - K):j + K]
        cand = cand[np.argsort(np.abs(cand - P / 2))][:K]
        for r in cand:
            mmax = N // max(P, 2 * r)
            if mmax < 1:
                continue
            m = np.arange(1, mmax + 1)
            out.append((m * P, m * 2 * r))
    return out


def stack_cancel(vals, signs, h):
    st_v, st_s = [], []
    for v, s in zip(vals, signs):
        if st_v and st_s[-1] != s and v - st_v[-1] <= h:
            st_v.pop(); st_s.pop()
        else:
            st_v.append(v); st_s.append(s)
    return len(st_v)


if __name__ == "__main__":
    Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
    lam, primes = liouville(Nmax)
    L = np.cumsum(lam.astype(np.int64))
    print("(A) N |L| def(G) def(G+halve K=1) def(G+halve K=2) def(G+halve K=4)")
    for N in [10 ** 3, 10 ** 4, 10 ** 5]:  # 10^6 matching did not finish in 20 min
        if N > Nmax:
            break
        g = edges_glyph(N, lam, primes)
        row = [N, abs(int(L[N])), deficiency(N, lam, g)]
        for K in (1, 2, 4):
            row.append(deficiency(N, lam, g + edges_halve(N, primes, K)))
        print(*row, flush=True)
    print("(B) N |L| F_fiber  after stack-cancel with h = 1,2,4,8,16,64,256,inf")
    for N in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
        if N > Nmax:
            break
        alive = run(N, 1, primes, lam)
        v = np.nonzero(alive)[0] + 1
        s = lam[v]
        row = [N, abs(int(L[N])), len(v)]
        for h in (1, 2, 4, 8, 16, 64, 256, 10 ** 12):
            row.append(stack_cancel(v.tolist(), s.tolist(), h))
        print(*row, flush=True)
    print("(B') same stack-cancel on ALL words 1..N (no glyph moves at all)")
    for N in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
        if N > Nmax:
            break
        v = np.arange(1, N + 1)
        row = [N, abs(int(L[N]))]
        for h in (1, 2, 4, 8, 16, 64, 256):
            row.append(stack_cancel(v.tolist(), lam[v].tolist(), h))
        print(*row, flush=True)
