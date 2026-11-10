"""050/freq — the frequencies j/d regrouped by reduced fraction a/q (numerical check only).

From walk_frequencies (Lean): N m(N) - 1 = sum_d mu(d)[(d-1)/(2d) + (1/d) sum_{0<j<d} e(jN/d)/(e(-j/d)-1)].
Put j/d = a/q in lowest terms, d = qk, j = ak.  sum_{k <= N/q} mu(qk)/(qk) = (mu(q)/q) m_q(N/q) with
m_q(x) = sum_{k<=x, (k,q)=1} mu(k)/k.  So

  N m(N) - 1 = (M(N) - m(N))/2 + sum_{2<=q<=N} (mu(q)/q) K_q(N) m_q(N/q),
  K_q(N) = sum_{(a,q)=1} e(aN/q)/(e(-a/q) - 1) = -c_q(N)/2 - (1/2) sum_{(a,q)=1} cot(pi a/q) sin(2 pi a N/q).

Each frequency a/q multiplies the coprime walk m_q at the reflected scale N/q; the weights K_q are
cotangent sums of Vasyunin type (the ones in the Nyman-Beurling criterion).  Also prints which q carry
the content: q <= sqrt N (long walks m_q(N/q)) versus q > sqrt N (walks below sqrt N).
Run: uv run -q --with numpy python -B fractions.py
"""
import math
import numpy as np

LIM = 20000


def mobius_sieve(n):
    mu = np.ones(n + 1, dtype=np.int64)
    isp = np.ones(n + 1, bool)
    isp[:2] = False
    for p in range(2, n + 1):
        if isp[p]:
            isp[2 * p :: p] = False
            mu[p::p] *= -1
            mu[p * p :: p * p] = 0
    mu[0] = 0
    return mu


mu = mobius_sieve(LIM)


def K(q, N):
    a = np.array([x for x in range(1, q) if math.gcd(x, q) == 1])
    return np.sum(np.exp(2j * np.pi * a * N / q) / (np.exp(-2j * np.pi * a / q) - 1))


for N in [97, 1000, 5040, 7919, 20000]:
    d = np.arange(1, N + 1)
    m = np.sum(mu[1 : N + 1] / d)
    M = mu[1 : N + 1].sum()
    lhs = N * m - 1
    U = math.isqrt(N)
    tot_small = tot_large = 0
    for q in range(2, N + 1):
        if mu[q] == 0:
            continue
        x = N // q
        k = np.arange(1, x + 1)
        cop = np.gcd(k, q) == 1
        mq = np.sum(mu[1 : x + 1][cop] / k[cop])
        term = mu[q] / q * K(q, N) * mq
        if q <= U:
            tot_small += term
        else:
            tot_large += term
    rhs = (M - m) / 2 + tot_small + tot_large
    print(f"N={N:6d}: N m - 1 = {lhs:+.10f}   regrouped = {rhs.real:+.10f} (imag {rhs.imag:.1e})"
          f"   (M-m)/2 = {(M-m)/2:+.4f}  q<=sqrtN: {tot_small.real:+.4f}  q>sqrtN: {tot_large.real:+.4f}")
