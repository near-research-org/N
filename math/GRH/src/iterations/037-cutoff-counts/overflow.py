"""Where the one-gear-at-a-time prediction goes wrong at gears up to √N.

Survivors (no gear up to y) = Σ over gear combinations d | P(y), d ≤ N, of μ(d)·⌊N/d⌋.
Prediction                  = N·Π(1 − 1/p) = Σ over ALL d | P(y) of μ(d)·N/d.
So  prediction − actual = (combinations that overflow N: Σ_{d>N} μ(d)·N/d)
                        + (rounding inside N:            Σ_{d≤N} μ(d)·{N/d}).
"""
from math import prod, isqrt
import sys

for N in (10 ** 4, 10 ** 5, 10 ** 6):
    y = isqrt(N)
    spf = list(range(N + 1))
    for i in range(2, isqrt(N) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j: spf[j] = i
    primes = [p for p in range(2, y + 1) if spf[p] == p]
    fit = rounding = 0.0
    actual = 0
    for d in range(1, N + 1):
        m, mu, ok = d, 1, True
        while m > 1:
            p = spf[m]; m //= p
            if m % p == 0 or p > y: ok = False; break
            mu = -mu
        if not ok: continue
        fit += mu * N / d
        rounding += mu * (N / d - N // d)
        actual += mu * (N // d)
    predicted = N * prod(1 - 1 / p for p in primes)
    overflow = predicted - fit
    print(f"N={N:>8}: actual {actual:>6}  prediction {predicted:9.1f}  gap {predicted - actual:8.1f}"
          f"  = overflowing combinations {overflow:8.1f} + rounding inside N {rounding:7.1f}")
