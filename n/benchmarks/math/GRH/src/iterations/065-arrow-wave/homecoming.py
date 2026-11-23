"""At the homecoming speed 0 the wave is the walk. Unfolding (046) writes it as
L(N) = Σ_{k ≤ N} μ(k)·⌊√(N/k)⌋: class arrows applied to the see-through counts at every scale.
Splitting ⌊x⌋ = x − {x} gives a smooth part √N·Σ μ(k)/√k and a sawtooth Σ μ(k)·{√(N/k)}."""
import numpy as np
from math import isqrt

def mobius_and_arrows(N):
    mu = np.ones(N + 1, dtype=np.int64); lam = np.ones(N + 1, dtype=np.int64)
    mu[0] = lam[0] = 0
    sieve = np.ones(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            mu[p::p] *= -1
            mu[p * p::p * p] = 0
            q = p
            while q <= N:
                lam[q::q] *= -1
                q *= p
    return mu, lam

N = 10 ** 6
mu, lam = mobius_and_arrows(N)
L = np.cumsum(lam)
k = np.arange(1, N + 1)
for n in [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]:
    kk = k[:n]
    unfold = int(np.sum(mu[1:n + 1] * np.array([isqrt(n // int(x)) for x in kk])))
    smooth = np.sqrt(n) * np.sum(mu[1:n + 1] / np.sqrt(kk))
    saw = np.sum(mu[1:n + 1] * (np.sqrt(n / kk) % 1))
    print(f"N = {n:>7}: walk {L[n]:>6}  unfolded {unfold:>6}   smooth part {smooth:10.2f}   "
          f"sawtooth part {saw:10.2f}   (smooth − sawtooth = {smooth - saw:8.2f}),  √N = {np.sqrt(n):.0f}")
