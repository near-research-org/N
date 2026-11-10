"""008: do fermion inequalities (exclusion) bound RH's pair floor? Primes as fermions with energies log p
(the primon gas): states up to energy log N are squarefree n <= N, each with fermion sign mu(n).

(1) What exclusion controls: unsigned counts. Fermion states up to N vs boson states: 6/pi^2 of them
    (a proved exclusion fact, the kind degeneracy pressure and Lieb-Thirring use).
(2) What RH needs: the signed sum. The average sign <mu> over fermion states up to N. RH: it shrinks like
    N^(-1/2 + eps) = e^{-(1/2) x energy}: a sign 'free-energy gap' of exactly 1/2 per unit of log N.
(3) The pair floor split: Q = N (sum_{a<=U} mu(a)/a)^2 - F,  F = sum mu(a) mu(b) {N/(ab)}.
    The first part is a square (positive); all of RH's difficulty is the fractional part F.
"""
import math, numpy as np
X = 10**7
mu = np.ones(X + 1, np.int8); isp = np.ones(X + 1, bool); isp[:2] = False
for p in range(2, X + 1):
    if isp[p]:
        if p*p <= X: isp[p*p::p] = False
        mu[p::p] *= -1
        if p*p <= X: mu[p*p::p*p] = 0
mu[0] = 0
sq = np.cumsum(np.abs(mu[1:]).astype(np.int64)); M = np.cumsum(mu[1:].astype(np.int64))
print("(1) exclusion (unsigned): fermion states / all states up to N")
for N in (10**3, 10**5, 10**7):
    print(f"    N = {N:>9}: {sq[N-1]/N:.6f}   (6/pi^2 = {6/math.pi**2:.6f})")
print("(2) the sign (signed): average fermion sign |M(N)| / (number of fermion states), and its decay exponent")
Ns = np.unique(np.geomspace(10**3, X, 400).astype(int))
avg = np.abs(M[Ns - 1])/sq[Ns - 1]
ex = np.polyfit(np.log(Ns), np.log(np.maximum(np.abs(M[Ns - 1]), 1)), 1)[0]
print(f"    largest |M(N)|/sqrt(N) for 1e3 <= N <= 1e7: {np.max(np.abs(M[999:])/np.sqrt(np.arange(1000, X + 1))):.3f};  growth exponent of |M(N)| fitted: {ex:.3f}  (RH: 1/2)")
print("(3) the pair floor split, Q = N m(U)^2 - F:")
for N in (10**4, 10**5, 10**6):
    U = math.isqrt(N); m = mu[1:U + 1].astype(np.int64); idx = np.arange(1, U + 1)
    mU = float(np.sum(m/idx)); A, B = np.meshgrid(idx, idx, indexing="ij"); W = np.outer(m, m)
    frac = (N/(A*B)) - (N//(A*B)); F = float(np.sum(W*frac)); sqpart = N*mU*mU
    print(f"    N = {N:>8}: square part {sqpart:10.2f}   fractional part F {F:10.2f}   Q = {sqpart - F:9.2f}   F/sqrt(N) {F/math.sqrt(N):+.3f}")
