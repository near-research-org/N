"""Experiment 0: direct check that the trace spin with c_p = 2 cos(t log p) equals the
Dirichlet convolution 1 * mu_{it} * mu_{-it}, mu_{a}(n) = mu(n) n^{a}, for n <= 3000 and several t.
Also checks the divisor-mass identity sum_{d|n} f_t(d) = prod_{p^k||n} k (2 - c_p) >= 0.
Deterministic; no random seed.  Usage: python3 exp0_identity_check.py
"""
import cmath
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from tracecore import decompose, spin_values

N = 3000


def main():
    dec = decompose(N)
    P, K, M, primes = dec
    mu = [0] * (N + 1)
    mu[1] = 1
    for n in range(2, N + 1):
        mu[n] = 0 if K[n] > 1 else -mu[M[n]]
    divs = [[] for _ in range(N + 1)]
    for d in range(1, N + 1):
        for m in range(d, N + 1, d):
            divs[m].append(d)
    worst_conv, worst_mass, min_mass = 0.0, 0.0, float("inf")
    for t in (0.0, 1.0, 14.134725141734695, 3.3):
        f = spin_values(N, dec, lambda p: 2.0 * math.cos(t * math.log(p)))
        a = [0j] + [mu[n] * cmath.exp(1j * t * math.log(n)) for n in range(1, N + 1)]
        b = [0j] + [mu[n] * cmath.exp(-1j * t * math.log(n)) for n in range(1, N + 1)]
        ab = [0j] * (N + 1)
        for d in range(1, N + 1):
            if a[d] != 0:
                for e in range(1, N // d + 1):
                    ab[d * e] += a[d] * b[e]
        for n in range(1, N + 1):
            conv = sum(ab[d] for d in divs[n])  # (1 * ab)(n)
            worst_conv = max(worst_conv, abs(conv - f[n]))
            mass = sum(f[d] for d in divs[n])
            pred = 1.0
            m = n
            while m > 1:
                p, k = P[m], K[m]
                pred *= k * (2.0 - 2.0 * math.cos(t * math.log(p)))
                m = M[m]
            worst_mass = max(worst_mass, abs(mass - pred))
            min_mass = min(min_mass, mass)
    print(f"n <= {N}, t in (0, 1, gamma_1, 3.3)")
    print(f"max |f_t - 1*mu_it*mu_-it| = {worst_conv:.3e}")
    print(f"max |mass - prod k(2-c_p)| = {worst_mass:.3e}; min mass = {min_mass:.3e}")


if __name__ == "__main__":
    main()
