"""Shared numerics for n/experiments/math/rh-search.

Run with the search environment:  n/experiments/math/rh-search/.venv/bin/python <script>

Exact objects (same definitions as FTN.lean / n/experiments/math/GRH/RH.lean):
  mu[n]      = N.spin n            = Möbius μ(n)            (n ≥ 1)
  M[n]       = N.walk n            = Σ_{k≤n} μ(k)           (Mertens)
  sigma_q(q) = 1/2 + 1/q
  J(q, x)    = J q (log x)         = ∫_0^{log x} M(⌊e^u⌋) e^{-σ_q u} du
             = (Σ_{n≤x} μ(n) n^{-σ_q} − M(x) x^{-σ_q}) / σ_q   for integer x ≥ 1
               (this closed form is RHCore `FTNDynamics.J_eq_spin_sum_sub_boundary`)

Numerical agreement is evidence, never proof.  Use these tables to FALSIFY candidate
identities and bounds quickly before spending Lean time on them.
"""
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parent / "data"


def mobius_sieve(n):
    """Return (mu, primes): mu as int8 array of length n+1 (mu[0] = 0)."""
    mu = np.ones(n + 1, dtype=np.int8)
    mu[0] = 0
    composite = np.zeros(n + 1, dtype=bool)
    primes = []
    root = int(n ** 0.5) + 1
    for p in range(2, n + 1):
        if composite[p]:
            continue
        primes.append(p)
        mu[p::p] *= -1
        if p <= root:
            composite[p * p::p] = True
            mu[p * p::p * p] = 0
    return mu, np.array(primes, dtype=np.int64)


def tables(n=10 ** 7):
    """Cached (mu int8, M int32, primes int64) up to n."""
    DATA.mkdir(exist_ok=True)
    path = DATA / f"tables_{n}.npz"
    if path.exists():
        z = np.load(path)
        return z["mu"], z["M"], z["primes"]
    mu, primes = mobius_sieve(n)
    M = np.cumsum(mu, dtype=np.int32)
    np.savez(path, mu=mu, M=M, primes=primes)
    return mu, M, primes


def sigma_q(q):
    return 0.5 + 1.0 / q


def J_curve(q, mu, M, sigma=None):
    """J(q, x) for every integer x = 0..len(mu)-1 (entry 0 is 0). float64."""
    s = sigma_q(q) if sigma is None else sigma
    n = np.arange(len(mu), dtype=np.float64)
    n[0] = 1.0
    w = n ** (-s)
    partial = np.cumsum(mu * w)
    out = (partial - M * w) / s
    out[0] = 0.0
    return out


def J_limit_if_convergent(q, sigma=None):
    """The only possible limit: 1 / (σ ζ(σ)) for σ < 1, and 0 at σ = 1
    (RHCore `zeta_sigma_mul_J_limit_eq_one`, `J_two_limit_eq_zero`)."""
    import mpmath
    s = sigma_q(q) if sigma is None else sigma
    if abs(s - 1.0) < 1e-15:
        return 0.0
    return float(1 / (s * mpmath.zeta(s)))


def tally(S, n_max):
    """N.tally S n for n = 0..n_max, for a finite set S of primes (exact, int64)."""
    arrow = np.ones(n_max + 1, dtype=np.int64)
    arrow[0] = 0
    for p in S:
        arrow[p::p] *= -1
        arrow[p * p::p * p] = 0
    return np.cumsum(arrow)


if __name__ == "__main__":
    import sys
    n = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7
    mu, M, primes = tables(n)
    print(f"n={n}  M(n)={int(M[n])}  #primes={len(primes)}  |M|/sqrt(n) max="
          f"{float(np.max(np.abs(M[1:]) / np.sqrt(np.arange(1, n + 1)))):.4f}")
    for q in (2, 3, 5, 7, 11, 101, 1009):
        curve = J_curve(q, mu, M)
        lim = J_limit_if_convergent(q)
        marks = [10 ** k for k in range(2, 9) if 10 ** k <= n]
        vals = "  ".join(f"1e{len(str(x)) - 1}:{curve[x]:+.6f}" for x in marks)
        tail = curve[n // 2:]
        print(f"q={q:5d} sigma={sigma_q(q):.5f} limit_if_conv={lim:+.6f} | {vals} | "
              f"osc on [n/2,n]={float(tail.max() - tail.min()):.3e}")
