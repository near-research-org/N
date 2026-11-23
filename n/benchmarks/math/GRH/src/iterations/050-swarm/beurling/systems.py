"""Beurling generalized number systems used in 050-swarm/beurling.

Every system is returned as (v, om, sf): sorted sizes v (float64 or int64),
level parity om (Omega mod 2, int8) and a squarefree flag sf (bool).
lambda = (-1)^om, mu = lambda * sf.

Systems
  N      : the integers 1..X (the chain of glyph N1).
  A(b)   : real primes p_k = Li_b^{-1}(k - 1/2), Li_b(x) = int_1^x (1 - u^(b-1))/log u du.
           zeta_A(s) = (s-b)/(s-1) * exp(H(s)), H holomorphic on Re s > 1/2:
           exactly one zero right of 1/2, at s = b.
  B(b)   : the integers with a thin set of primes deleted; deleted count follows
           D(x) = int_1^x (u^(b-1) - u^(-1))/log u du.
           zeta_B(s) = zeta(s) * (s-b)/s * exp(H(s)): adds a zero at s = b.
  C      : real primes p_k = Li_0^{-1}(k - 1/2): zeta_C = s/(s-1) exp(H). No zeros
           right of 1/2 (an "RH-true" Beurling system, density-1 model).
  D      : real primes q_k = Li_0^{-1}(2k - 1), each taken twice (multiplicity 2).
           zeta_D = (sqrt(s/(s-1)) exp(H/2))^2 = s/(s-1) exp(H): no zeros right
           of 1/2, but every word has a twin of the same size.
"""
import numpy as np
from scipy.special import expi

EULER = 0.5772156649015329


def Li_beta(x, b):
    t = np.log(x)
    if b == 0:
        return expi(t) - EULER - np.log(t)
    return expi(t) - expi(b * t) + np.log(b)


def dLi_beta(x, b):
    t = np.log(x)
    return (1 - x ** (b - 1.0)) / t


def invert_Li(targets, b, X):
    """x with Li_b(x) = target, for an increasing array of targets."""
    grid = np.exp(np.linspace(1e-9, np.log(X) + 0.5, 4_000_001))
    vals = Li_beta(grid, b)
    x = np.interp(targets, vals, grid)
    for _ in range(4):
        x = x - (Li_beta(x, b) - targets) / dLi_beta(x, b)
    return x


def primes_A(b, X):
    K = int(Li_beta(np.array([X]), b)[0] + 2)
    p = invert_Li(np.arange(1, K + 1) - 0.5, b, X)
    return p[p <= X]


def primes_A_jitter(b, X, seed=1):
    """p_k = Li_b^{-1}(k - U_k), U_k iid uniform(0,1): |pi(x) - Li_b(x)| <= 1 still,
    so zeta has exactly the same zero at s = b, but the primes are not a lattice."""
    rng = np.random.default_rng(seed)
    K = int(Li_beta(np.array([X]), b)[0] + 2)
    t = np.arange(1, K + 1) - rng.random(K)
    t = np.maximum(t, 1e-6)
    p = invert_Li(t, b, X)
    return np.sort(p[p <= X])


MOB = [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1,
       -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0]


def T_riemann(x, b):
    """sum_k mu(k)/k Li_b(x^(1/k)): prime count whose prime-power closure is Li_b."""
    x = np.asarray(x, dtype=np.float64)
    out = np.zeros_like(x)
    for k in range(1, 64):
        if MOB[k] == 0:
            continue
        y = x ** (1.0 / k)
        m = y > 1 + 1e-12
        out[m] += MOB[k] / k * Li_beta(y[m], b)
    return out


def primes_A_star(b, X):
    """Riemann-corrected A: Pi(x) = sum_k pi(x^(1/k))/k = Li_b(x) + O(log x), so
    zeta = (s-b)/(s-1) exp(H) with H holomorphic on Re s > 0 (no branch point at 1/2)."""
    grid = np.exp(np.linspace(1e-6, np.log(X) + 0.5, 3_000_001))
    T = T_riemann(grid, b)
    T = np.maximum.accumulate(T)  # guard (T is increasing in practice)
    K = int(T[-1] + 2)
    p = np.interp(np.arange(1, K + 1) - 0.5, T, grid)
    return p[p <= X]


def primes_A_poisson(b, X, seed=7):
    """Poisson primes with intensity (1 - u^(b-1))/log u: E(x) ~ sqrt(x/log x), so the
    zero at s = b survives almost surely (H holomorphic on Re s > 1/2)."""
    rng = np.random.default_rng(seed)
    top = Li_beta(np.array([X]), b)[0]
    t = np.cumsum(rng.exponential(1.0, int(top * 1.1 + 1000)))
    return invert_Li(t[t < top], b, X)


def primes_C(X):
    K = int(Li_beta(np.array([X]), 0)[0] + 2)
    p = invert_Li(np.arange(1, K + 1) - 0.5, 0, X)
    return p[p <= X]


def primes_D(X):
    K = int(Li_beta(np.array([X]), 0)[0] / 2 + 2)
    q = invert_Li(2.0 * np.arange(1, K + 1) - 1.0, 0, X)
    q = q[q <= X]
    return np.repeat(q, 2)


def generate(P, X):
    """All products of the primes P (sorted, multiplicity allowed) of size <= X."""
    P = np.sort(np.asarray(P, dtype=np.float64))
    r = np.sqrt(X)
    small = P[P <= r]
    large = P[P > r]
    v = np.array([1.0]); om = np.array([0], np.int8); sf = np.array([True])
    for p in small:
        m = v <= X / p
        bv, bo, bs = v[m], om[m], sf[m]
        nv, no, ns = [v], [om], [sf]
        k = 0
        while bv.size:
            k += 1
            bv = bv * p
            keep = bv <= X
            bv, bo, bs = bv[keep], bo[keep], bs[keep]
            nv.append(bv); no.append((bo + k) % 2); ns.append(bs & (k == 1))
        v = np.concatenate(nv); om = np.concatenate(no).astype(np.int8); sf = np.concatenate(ns)
    # large primes: n = p * m with m <= X/p < sqrt X
    o = np.argsort(v); v, om, sf = v[o], om[o], sf[o]
    cut = np.searchsorted(v, r, 'right')
    Sv, So, Ss = v[:cut], om[:cut], sf[:cut]
    cnt = np.searchsorted(Sv, X / large, 'right')
    tot = int(cnt.sum())
    if tot:
        starts = np.repeat(np.cumsum(cnt) - cnt, cnt)
        idx = np.arange(tot) - starts
        lv = np.repeat(large, cnt) * Sv[idx]
        lo = (So[idx] + 1) % 2
        ls = Ss[idx]
        v = np.concatenate([v, lv]); om = np.concatenate([om, lo.astype(np.int8)]); sf = np.concatenate([sf, ls])
    o = np.argsort(v, kind='stable')
    return v[o], om[o], sf[o]


def sieve_integers(X, deleted=None):
    """Integers 1..X: parity of Omega, squarefree flag, membership (deleted primes)."""
    X = int(X)
    om = np.zeros(X + 1, np.int8)
    sf = np.ones(X + 1, bool)
    isp = np.ones(X + 1, bool); isp[:2] = False
    for i in range(2, int(X ** 0.5) + 1):
        if isp[i]:
            isp[i * i::i] = False
    primes = np.nonzero(isp)[0]
    # Omega parity via smallest-prime-factor-free trick: count prime powers
    for p in primes:
        pk = p
        while pk <= X:
            om[pk::pk] ^= 1
            pk *= p
        if p * p <= X:
            sf[p * p::p * p] = False
    inB = np.ones(X + 1, bool); inB[0] = False
    if deleted is not None:
        for q in deleted:
            inB[q::q] = False
    return primes, om, sf, inB


def deleted_primes(primes, b, X, u0=1.0):
    """Primes to delete so that #deleted(x) = D_b(x) - D_b(u0) + O(small), x > u0.

    D_b(x) = int_1^x (u^(b-1) - u^(-1))/log u du = Li_0(x) - Li_b(x).
    Starting at u0 changes zeta_B only by exp(entire function): the zero at b stays.
    """
    Xa = np.array([float(X)])
    D0 = (Li_beta(np.array([u0]), 0) - Li_beta(np.array([u0]), b))[0] if u0 > 1 else 0.0
    K = int(Li_beta(Xa, 0)[0] - Li_beta(Xa, b)[0] - D0 + 2)
    grid = np.exp(np.linspace(max(np.log(u0), 1e-9), np.log(X) + 0.5, 4_000_001))
    Dv = Li_beta(grid, 0) - Li_beta(grid, b) - D0
    targets = np.interp(np.arange(1, K + 1) - 0.5, Dv, grid)
    out = []
    used = set()
    j = np.searchsorted(primes, targets)  # smallest prime >= target
    for t in j:
        while t < len(primes) and t in used:
            t += 1
        if t < len(primes):
            used.add(t); out.append(primes[t])
    return np.array(out, dtype=np.int64)
