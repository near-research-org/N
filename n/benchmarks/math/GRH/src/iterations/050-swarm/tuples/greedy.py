"""Local-rule involutions on d-tuples of words <= N (d = 1, 2, 4).

Rule FIBER (one glyph at a time, glyphs taken in increasing size):
  for glyph p: group the surviving tuples by their p-free parts (the tuple with
  every copy of p erased). Inside a group the tuples differ only in how many
  copies of p each coordinate carries; total direction flips with the parity of
  the total p-count. Pair odd-total with even-total tuples inside the group
  (move: add/remove an odd number of p's, distributed over coordinates in any way).
  The surplus parity stays unmatched; keep the ones with the fewest p's ("low")
  or the most ("high"). Survivors go on to the next glyph.

This is an honest involution (every matched pair differs by an odd number of
copies of one glyph, so directions are opposite). Fixed tuples have total
signed count L(N)^d. We count them.
"""
import sys
import numpy as np
import numba as nb
from common import liouville


@nb.njit(cache=True)
def fiber_pass(alive, N, d, p, keep_high, lam, bases):
    coords = np.zeros(d, np.int64)
    base = np.zeros(d, np.int64)
    emax = np.zeros(d, np.int64)
    e = np.zeros(d, np.int64)
    buf = np.empty(4096, np.int64)
    bpar = np.empty(4096, np.int64)
    bsum = np.empty(4096, np.int64)
    for bi in range(len(bases)):
        cell = bases[bi]
        c = cell
        isbase = True
        small = False
        for i in range(d):
            v = c % N + 1
            c //= N
            coords[i] = v
            if v % p == 0:
                isbase = False
            if v * p <= N:
                small = True
        if not isbase or not small:
            continue
        for i in range(d):
            base[i] = coords[i]
            m = 0
            x = coords[i]
            while x * p <= N:
                x *= p
                m += 1
            emax[i] = m
            e[i] = 0
        # odometer over exponent vectors
        cnt = 0
        while True:
            # cell index of base * p^e
            idx = 0
            mul = 1
            s = 0
            for i in range(d):
                v = base[i]
                for _ in range(e[i]):
                    v *= p
                idx += (v - 1) * mul
                mul *= N
                s += e[i]
            if alive[idx]:
                buf[cnt] = idx
                bpar[cnt] = s & 1
                bsum[cnt] = s
                cnt += 1
            # increment
            j = 0
            while j < d:
                e[j] += 1
                if e[j] <= emax[j]:
                    break
                e[j] = 0
                j += 1
            if j == d:
                break
        if cnt < 2:
            continue
        ne = 0
        for t in range(cnt):
            if bpar[t] == 0:
                ne += 1
        no = cnt - ne
        if ne == no:
            for t in range(cnt):
                alive[buf[t]] = False
            continue
        keep_par = 0 if ne > no else 1
        nkeep = abs(ne - no)
        # order candidates of keep_par by total exponent (low or high)
        order = np.argsort(bsum[:cnt], kind='mergesort')
        if keep_high:
            order = order[::-1]
        kept = 0
        for t in range(cnt):
            q = order[t]
            if bpar[q] == keep_par and kept < nkeep:
                kept += 1
            else:
                alive[buf[q]] = False


def run(N, d, primes, lam, keep_high=False, order='up'):
    alive = np.ones(N ** d, dtype=np.bool_)
    ps = [int(p) for p in primes if p <= N]
    if order == 'down':
        ps = ps[::-1]
    vals = np.arange(1, N + 1)
    for p in ps:
        if d == 1:
            r = np.arange(1, N // p + 1, dtype=np.int64)
            fiber_pass(alive, N, d, p, keep_high, lam, (r[r % p != 0] - 1))
            continue
        pf = vals % p != 0
        sm = pf & (vals * p <= N)
        # base cells: all coords p-free, at least one coord with room for p
        allpf = pf.copy(); anysm = sm.copy()
        for _ in range(d - 1):
            allpf = np.logical_and.outer(pf, allpf).ravel()
            anysm = (np.logical_or.outer(sm, np.zeros(len(anysm), bool)) |
                     np.logical_and.outer(pf, anysm)).ravel()
        bases = np.nonzero(allpf & anysm)[0].astype(np.int64)
        fiber_pass(alive, N, d, p, keep_high, lam, bases)
    return alive


def signed(alive, N, d, lam):
    vals = lam[1:N + 1].astype(np.int64)
    A = alive.reshape((N,) * d)
    s = A.astype(np.int64)
    for ax in range(d):
        shape = [1] * d
        shape[d - 1 - ax] = N
        s = s * vals.reshape(shape)
    return int(s.sum())


if __name__ == "__main__":
    lam, primes = liouville(10 ** 7)
    L = np.cumsum(lam.astype(np.int64))
    mode = sys.argv[1] if len(sys.argv) > 1 else "1"
    if mode == "1":
        print("d=1: N |L| F_low F_high F_down  F_low/N")
        for N in [10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7]:
            a = run(N, 1, primes, lam)
            b = run(N, 1, primes, lam, keep_high=True)
            c = run(N, 1, primes, lam, order='down')
            for x in (a, b, c):
                assert signed(x, N, 1, lam) == L[N]
            print(N, abs(int(L[N])), a.sum(), b.sum(), c.sum(), round(a.sum() / N, 4), flush=True)
    elif mode == "2":
        print("d=2: N  L^2  F_pair(low)  F_single(low)^2  ratio  N^2  F_pair/N^2")
        for N in [30, 100, 300, 1000, 2000, 3000]:
            a = run(N, 2, primes, lam)
            assert signed(a, N, 2, lam) == L[N] ** 2
            s = run(N, 1, primes, lam).sum()
            print(N, int(L[N]) ** 2, a.sum(), s * s, round(a.sum() / (s * s), 4), N * N,
                  round(a.sum() / N ** 2, 5), flush=True)
    elif mode == "4":
        print("d=4: N  L^4  F_4(low)  F_single^4  ratio  N^3  N^4")
        for N in [8, 12, 16, 24, 32, 40, 50]:
            a = run(N, 4, primes, lam)
            assert signed(a, N, 4, lam) == L[N] ** 4
            s = run(N, 1, primes, lam).sum()
            print(N, int(L[N]) ** 4, a.sum(), s ** 4, round(a.sum() / s ** 4, 4), N ** 3, N ** 4, flush=True)
