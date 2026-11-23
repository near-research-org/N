"""The 1/2 in RH, read with no priors.

Every word splits uniquely into class (squarefree part) times a see-through word UU.
So the direction walk L is the class walk M stacked over see-through words:
    L(N) = sum over U with UU <= N of M(N // UU)
and the folded walk (direction summed over sub-words) is exactly the number of
see-through words, isqrt(N). This script checks the stacking identity and
measures how far the unfolded walks get, in units of the folded walk.
"""
import sys
from math import isqrt
import numpy as np

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7

# smallest-prime-factor sieve -> Omega parity (lambda) and mu
spf = np.zeros(N + 1, dtype=np.int32)
for p in range(2, isqrt(N) + 1):
    if spf[p] == 0:
        idx = np.arange(p * p, N + 1, p)
        m = spf[idx] == 0
        spf[idx[m]] = p
r = np.arange(N + 1, dtype=np.int32)
spf[spf == 0] = r[spf == 0]

lam = np.ones(N + 1, dtype=np.int8)
mu = np.ones(N + 1, dtype=np.int8)
lam[0] = mu[0] = 0
for n in range(2, N + 1):
    p = spf[n]
    q = n // p
    lam[n] = -lam[q]
    mu[n] = 0 if q % p == 0 else -mu[q]

L = np.cumsum(lam, dtype=np.int64)
M = np.cumsum(mu, dtype=np.int64)

# stacking identity at sample points
rng = np.random.default_rng(0)
for n in list(rng.integers(1, N, 200)) + [N]:
    n = int(n)
    s = sum(int(M[n // (u * u)]) for u in range(1, isqrt(n) + 1))
    assert s == L[n], n
    t = sum(int(mu[u]) * int(L[n // (u * u)]) for u in range(1, isqrt(n) + 1))
    assert t == M[n], n
print(f"L(N) = sum_{{UU<=N}} M(N//UU) and M(N) = sum_{{UU<=N}} mu(U) L(N//UU): "
      f"checked at 201 points up to {N}")

sq = np.sqrt(np.arange(N + 1, dtype=np.float64))
sq[0] = 1
for name, W in (("direction walk L", L), ("class walk M", M)):
    ratio = np.abs(W[1:]) / sq[1:]
    i = int(np.argmax(ratio)) + 1
    print(f"{name}: max |walk|/isqrt = {ratio.max():.3f} at N = {i}; "
          f"positive at {int((W[1:] > 0).sum())} of {N} cutoffs")
# the see-through main term: L(N) ~ isqrt(N) / zeta(1/2), 1/zeta(1/2) = -0.6848
for k in range(3, 8):
    x = 10 ** k
    print(f"N=10^{k}: L={int(L[x])}, M={int(M[x])}, isqrt={isqrt(x)}, "
          f"L/isqrt={int(L[x]) / isqrt(x):+.3f}, mean L/isqrt up to N={np.mean(L[1:x + 1] / sq[1:x + 1]):+.3f}")
