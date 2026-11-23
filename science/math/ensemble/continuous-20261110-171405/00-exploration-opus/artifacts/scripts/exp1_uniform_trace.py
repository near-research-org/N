"""Experiment 1: uniform trace c_p = c. Compare tally G_c(N) with the Selberg-Delange
main terms N (log N)^{-c} [lambda_0 + lambda_1/log N + lambda_2/log^2 N].

Dirichlet series: F_c(s) = prod_p (1 - c p^-s + p^-2s)/(1 - p^-s) = zeta(s)^{1-c} H_c(s),
H_c(s) = prod_p (1 - c p^-s + p^-2s)(1 - p^-s)^{-c}  (absolutely convergent for Re s > 1/2).
With z = 1 - c and Z(s) = ((s-1) zeta(s))^z H_c(s) / s, Selberg-Delange gives
lambda_k = Z^{(k)}(1) / (k! Gamma(z - k)).  1/Gamma(z-k) = 0 exactly when c is a positive integer.
Deterministic; no random seed.  Usage: python3 exp1_uniform_trace.py
"""
import math
import sys
import time

import mpmath as mp

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from tracecore import decompose, spin_values, tallies

NMAX = 10**6
CHECK = [10**4, 10**5, 10**6]
CS = [1.0, 1.25, 1.5, 1.75, 1.9, 1.99, 2.0]
mp.mp.dps = 20
HPRIMES = 20000  # primes below this enter H_c's Euler product; tail is O(sum p^-2) ~ 1e-5


def main():
    t0 = time.time()
    dec = decompose(NMAX)
    primes = dec[3]
    hp = [p for p in primes if p < HPRIMES]
    print(f"decompose: {time.time()-t0:.1f}s, pi(N)={len(primes)}")
    for c in CS:
        z = 1 - c
        cc = mp.mpf(c)

        def logH(s):
            return mp.fsum(mp.log(1 - cc * mp.power(p, -s) + mp.power(p, -2 * s))
                           - cc * mp.log(1 - mp.power(p, -s)) for p in hp)

        def Z(s):
            if s == 1:
                base = mp.mpf(1)
            else:
                base = (s - 1) * mp.zeta(s)
            return mp.power(base, z) * mp.exp(logH(s)) / s

        if abs(z - round(z)) < 1e-12 and round(z) <= 0:
            lam = [mp.mpf(0)] * 3
        else:
            ders = mp.diffs(Z, 1, 2)
            ders = list(ders)
            lam = [ders[k] / (mp.factorial(k) * mp.gamma(z - k)) for k in range(3)]
        f = spin_values(NMAX, dec, lambda p: c)
        tal = tallies(f, CHECK)
        print(f"\nc = {c}:  H_c(1) ~ {float(mp.exp(logH(1))):.6f}  lambda = {[float(x) for x in lam]}")
        for N in CHECK:
            L = math.log(N)
            pred = N * L ** (-c) * float(lam[0] + lam[1] / L + lam[2] / L ** 2)
            G = tal[N]
            print(f"  N={N:>8}  G={G:14.2f}  SD3={pred:14.2f}  G/sqrtN={G/math.sqrt(N):10.3f}"
                  f"  (G-SD3)/sqrtN={(G-pred)/math.sqrt(N):10.3f}")
    print(f"\ntotal {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
