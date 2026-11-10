"""Are the births' sign wobbles the same at every size, like the early universe's ripples?

The CMB's ripples (1 part in 100,000) have nearly equal strength at every size: power per doubling
of size scales as size^(n_s - 1), n_s = 0.9649 +- 0.0042 (Planck 2018), so slightly stronger on large scales.
The births' signs: M(x) = sum of mu(n) for n <= x. RH says M(x)/sqrt(x) stays bounded by x^eps, and
(assuming the zeros are simple) its strength per doubling of x is constant on average: equal power
at every size, n = 1. Measure the power per doubling up to 1e8 and fit a tilt.
"""
import numpy as np, math
N = 10**8
mu = np.ones(N + 1, dtype=np.int8); mu[0] = 0
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
for p in primes:
    mu[p::p] *= -1
    if p*p <= N: mu[p*p::p*p] = 0
M = np.cumsum(mu, dtype=np.int64)
x = np.arange(N + 1, dtype=np.float64); x[0] = 1
W2 = (M.astype(np.float64)**2)/x
ks, pw = [], []
for k in range(10, 27):
    lo, hi = 2**k, min(2**(k + 1), N)
    if hi <= lo: break
    xs = np.arange(lo, hi); w = 1/xs.astype(np.float64)       # average over log x (dx/x)
    pw.append(float(np.sum(W2[lo:hi]*w)/np.sum(w))); ks.append(k)
    print(f"  doubling 2^{k}-2^{k+1}: mean (M/sqrt x)^2 = {pw[-1]:.4f}")
sl = np.polyfit(np.array(ks)*math.log(2), np.log(pw), 1)[0]
# scatter: tilt fitted on two halves
h = len(ks)//2
s1 = np.polyfit(np.array(ks[:h])*math.log(2), np.log(pw[:h]), 1)[0]; s2 = np.polyfit(np.array(ks[h:])*math.log(2), np.log(pw[h:]), 1)[0]
print(f"fitted tilt of the births' wobble: power per doubling ~ x^{sl:+.3f} (halves: {s1:+.3f}, {s2:+.3f}); equal power at every size is 0")
print(f"CMB ripples: n_s - 1 = -0.035 +- 0.004 (stronger on large scales)")
