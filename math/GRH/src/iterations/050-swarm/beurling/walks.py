"""Walks, identities and shift sums in Beurling systems (050-swarm/beurling).

Run:  uv run -q --with numpy --with scipy python -B walks.py X
Writes results_X.json and prints tables.
"""
import sys, json, time
import numpy as np
import systems as S

X = float(sys.argv[1]) if len(sys.argv) > 1 else 1e7
OUT = {}


def system_N(X, deleted=None, u0=None):
    primes, om, sf, inB = S.sieve_integers(X, deleted)
    n = np.nonzero(inB)[0]
    return n.astype(np.float64), om[n], sf[n], (om, sf, inB)


def analyse(name, v, om, sf, X, beta=None, extra=None):
    t0 = time.time()
    lam = (1 - 2 * om.astype(np.int32))
    mu = lam * sf
    L = np.cumsum(lam, dtype=np.int32); M = np.cumsum(mu, dtype=np.int32)
    Ncount = np.arange(1, v.size + 1, dtype=np.int64)
    sh = np.cumsum(lam[:-1] * lam[1:], dtype=np.int64)
    res = {'name': name, 'count': int(v.size)}
    # density c: least squares N(x) ~ c x on the last decade (log-spaced sample)
    xs = np.exp(np.linspace(np.log(X / 10), np.log(X), 2001))
    Nx = np.searchsorted(v, xs, 'right')
    c, d0 = np.polyfit(xs, Nx, 1)
    c = float(c); d0 = float(d0)
    res['c'] = c; res['d'] = d0
    # counting error and walk sizes at decades
    rows = []
    for e in range(2, int(round(np.log10(X))) + 1):
        lo, hi = np.searchsorted(v, 10 ** (e - 1), 'right'), np.searchsorted(v, 10 ** e, 'right')
        seg = slice(max(lo - 1, 0), hi)
        x = v[seg]
        # N(x) - c x just before and at each jump
        err = np.maximum(np.abs(Ncount[seg] - c * x - d0), np.abs(Ncount[seg] - 1 - c * x - d0))
        rows.append({'decade': e,
                     'max|N-cx|': float(err.max()),
                     'max|L|': int(np.abs(L[seg]).max()),
                     'max|M|': int(np.abs(M[seg]).max()),
                     'L(10^e)': int(L[hi - 1]), 'M(10^e)': int(M[hi - 1]),
                     'sqrt': 10 ** (e / 2)})
    res['decades'] = rows
    # exponent fits on the top two decades: log max|L| per half-decade blocks
    def fit(arr):
        pts = []
        for e in np.arange(np.log10(X) - 2.5, np.log10(X) + 1e-9, 0.5):
            lo, hi = np.searchsorted(v, 10 ** (e - 0.5)), np.searchsorted(v, 10 ** e, 'right')
            pts.append((e, np.log10(np.abs(arr[lo:hi]).max())))
        pts = np.array(pts)
        return float(np.polyfit(pts[:, 0], pts[:, 1], 1)[0])
    res['exp_L'] = fit(L); res['exp_M'] = fit(M)
    errN = np.maximum(np.abs(Ncount - c * v - d0), np.abs(Ncount - 1 - c * v - d0))
    res['exp_Nerr'] = fit(errN)
    if beta is not None:
        res['L/x^beta at decades'] = [float(L[np.searchsorted(v, 10 ** e, 'right') - 1] / 10 ** (e * beta))
                                       for e in range(3, int(np.log10(X)) + 1)]
    # positivity share of L
    res['share L>0'] = float(np.mean(L > 0))
    xs = np.exp(np.linspace(np.log(10), np.log(X), 300))
    k = np.searchsorted(v, xs, 'right') - 1
    res['curve'] = [[float(a), int(L[i]), int(M[i]), int(i + 1)] for a, i in zip(xs, k)]
    shc = np.concatenate([[0], sh])
    res['shift_curve'] = [int(shc[i]) for i in k]
    # ---- identities (pure composition) at 12 cutoffs
    cuts = np.exp(np.linspace(np.log(50), np.log(X) * 0.999, 12)) * (1 + 1e-7)
    ok_fold = ok_stack = ok_inv = True
    Nf = lambda y: np.searchsorted(v, y, 'right')
    for x in cuts:
        k = Nf(x)
        d = v[:k]
        fold = int(np.sum(lam[:k] * Nf(x / d)))
        if fold != Nf(np.sqrt(x)):
            ok_fold = False
        U = v[:Nf(np.sqrt(x))]
        idxM = Nf(x / U ** 2) - 1
        if int(np.sum(M[idxM])) != int(L[k - 1]):
            ok_stack = False
        muU = mu[:U.size]
        if int(np.sum(muU * L[idxM])) != int(M[k - 1]):
            ok_inv = False
    res['fold Σλ*1 = N(√x)'] = ok_fold
    res['stacking L = Σ M(x/UU)'] = ok_stack
    res['inverse stacking M = Σ μ(U) L(x/UU)'] = ok_inv
    # ---- chain shift law: consecutive words on the chain
    sh = np.cumsum(lam[:-1] * lam[1:], dtype=np.int64)
    res['shift'] = []
    for e in range(3, int(np.log10(X)) + 1):
        k = np.searchsorted(v, 10 ** e, 'right') - 1
        res['shift'].append({'decade': e, 'Σλλ_next': int(sh[k - 1]), 'N': int(k + 1),
                             'ratio': float(sh[k - 1] / (k + 1))})
    # ties on the chain (equal sizes up to float rounding)
    res['near-ties'] = int(np.sum(np.diff(v) <= 1e-9 * v[1:]))
    # glyph-N1 distributivity: pos(a*b) = pos(a)*pos(b)?  first failure
    pos = {}
    first = None
    small = v[:200]
    for i in range(1, 200):
        for j in range(i, 200):
            prod = small[i] * small[j]
            if prod > X: break
            k = np.searchsorted(v, prod * (1 + 1e-12), 'right')
            if abs(v[k - 1] - prod) > 1e-9 * prod:
                continue  # not a word? impossible: products of words are words
            if k != (i + 1) * (j + 1):
                first = (float(small[i]), float(small[j]), i + 1, j + 1, int(k)); break
        if first: break
    res['first pos(ab) != pos(a)pos(b)'] = first
    # unit-interval occupancy (N(x+1) - N(x) = 1 for the integers)
    xs = np.arange(1000, 2000) + 0.5
    occ = np.searchsorted(v, xs + 1) - np.searchsorted(v, xs)
    res['occupancy of [x,x+1), x in 1000.5..1999.5'] = {int(k): int(n) for k, n in zip(*np.unique(occ, return_counts=True))}
    if extra:
        res.update(extra)
    res['seconds'] = round(time.time() - t0, 1)
    return res


def run():
    t = time.time()
    # integers
    primes, omN, sfN, _ = S.sieve_integers(X)
    vN = np.arange(1, int(X) + 1, dtype=np.float64)
    OUT['N'] = analyse('N (integers)', vN, omN[1:], sfN[1:], X)
    print('N done', time.time() - t, flush=True)
    # B: integers with deleted primes
    for b in (0.8, 0.9):
        for u0 in (1.0, 1000.0):
            dels = S.deleted_primes(primes, b, X, u0)
            inB = np.ones(int(X) + 1, bool); inB[0] = False
            for q in dels:
                inB[q::q] = False
            n = np.nonzero(inB)[0]
            # the integer shift restricted to B: both n and n+1 in B
            lamN = 1 - 2 * omN.astype(np.int64)
            both = inB[1:-1] & inB[2:]
            intshift = int(np.sum((lamN[1:-1] * lamN[2:])[both]))
            ex = {'deleted primes': int(dels.size), 'first deleted': dels[:8].tolist(),
                  'Σ_{n,n+1∈B} λ(n)λ(n+1)': intshift, 'pairs n,n+1 in B': int(both.sum())}
            key = f'B({b},u0={int(u0)})'
            OUT[key] = analyse(key, n.astype(np.float64), omN[n], sfN[n], X, beta=b, extra=ex)
            print(key, 'done', time.time() - t, flush=True)
    del omN, sfN
    for b in (0.8, 0.9):
        P = S.primes_A(b, X)
        v, om, sf = S.generate(P, X)
        OUT[f'A({b})'] = analyse(f'A({b})', v, om, sf, X, beta=b,
                                 extra={'primes': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
        print('A', b, 'done', time.time() - t, flush=True)
        P = S.primes_A_jitter(b, X)
        v, om, sf = S.generate(P, X)
        OUT[f'Aj({b})'] = analyse(f'Aj({b}) jittered', v, om, sf, X, beta=b,
                                  extra={'primes': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
        print('Aj', b, 'done', time.time() - t, flush=True)
        if b == 0.8:
            P = S.primes_A_star(b, X)
            v, om, sf = S.generate(P, X)
            OUT[f'A*({b})'] = analyse(f'A*({b}) Riemann-corrected', v, om, sf, X, beta=b,
                                      extra={'primes': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
            print('A*', b, 'done', time.time() - t, flush=True)
            P = S.primes_A_poisson(b, X)
            v, om, sf = S.generate(P, X)
            OUT[f'Ap({b})'] = analyse(f'Ap({b}) Poisson primes', v, om, sf, X, beta=b,
                                      extra={'primes': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
            print('Ap', b, 'done', time.time() - t, flush=True)
    P = S.primes_C(X)
    v, om, sf = S.generate(P, X)
    OUT['C'] = analyse('C (RH-true, density-1 model)', v, om, sf, X,
                       extra={'primes': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
    print('C done', time.time() - t, flush=True)
    P = S.primes_D(X)
    v, om, sf = S.generate(P, X)
    OUT['D'] = analyse('D (doubled primes, RH-true)', v, om, sf, X,
                       extra={'primes (with multiplicity)': int(P.size), 'first primes': [round(p, 4) for p in P[:6]]})
    print('D done', time.time() - t, flush=True)
    json.dump(OUT, open(f'results_{int(X)}.json', 'w'), indent=1)


if __name__ == '__main__':
    run()
