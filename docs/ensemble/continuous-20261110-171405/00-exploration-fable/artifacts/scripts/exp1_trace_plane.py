"""Exp 1: the (c,b) plane of local rules a(p,n) = 1 - c[p|n] + b[p^2|n].
Euler factor (1 - c x + b x^2)/(1-x): f(p)=1-c, f(p^k)=1-c+b (k>=2).
Prediction (Selberg-Delange heuristic, not verified against literature here):
  F(s) = zeta(s)^(1-c) * H(s), H abs. convergent for Re s > 1/2.
  c=1: sparsity; c=2,3,..: RH-equivalent sqrt scale; else main term ~ H(1) N (log N)^(-c)/Gamma(1-c).
Deterministic, no seeds."""
import math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from common import *
N = 300000
spf = spf_sieve(N); rest, pr, deep = decomp(N, spf)
primes = [p for p in range(2, N + 1) if spf[p] == p]
cps = [1000, 10000, 100000, 300000]
print("N_max", N)
print("%-14s %8s %14s %12s %16s" % ("rule(c,b)", "N", "G(N)", "G/sqrt(N)", "G*(logN)^c/N"))
for (c, b, name) in [(2, 1, "mu (FTN)"), (2, 0, "(-1)^omega"), (2, 3, "c=2,b=3"), (3, 1, "c=3,b=1"),
                     (1, 1, "powerful"), (1.5, 1, "c=1.5"), (1.9, 1, "c=1.9"), (0, 1, "c=0")]:
    simple = [1.0 - c] * (N + 1); deepv = [1.0 - c + b] * (N + 1)
    out = tally_values(N, rest, pr, deep, simple, deepv, cps)
    for n in cps:
        g = out[n]
        print("%-14s %8d %14.2f %12.4f %16.6f" % (name, n, g, g / math.sqrt(n), g * math.log(n) ** c / n))
    if c not in (1, 2, 3) and b == 1:
        H1 = 1.0
        for p in primes:
            x = 1.0 / p
            H1 *= (1 - c * x + x * x) * (1 - x) ** (-c)
        print("   leading-order prediction for G*(logN)^c/N: H(1)/Gamma(1-c) = %.6f  (H(1)~%.6f; corrections O(1/log N))"
              % (H1 / math.gamma(1 - c), H1))
