"""The births' wobble seen only within the deciding reach sqrt(N) (009, 079): does the reach tilt it?

Within the reach the births' pairing gives Q(N) = sum_{a,b <= sqrt N} mu(a) mu(b) floor(N/(ab)) = 2 M(sqrt N) - M(N)
(exact: 009). Compare its power per doubling with the plain wobble M(N), and fit a tilt.
CMB: n_s - 1 = -0.035 +- 0.004.
"""
import numpy as np, math
N = 10**8
mu = np.ones(N + 1, dtype=np.int8); mu[0] = 0
sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
for p in np.nonzero(sieve)[0]:
    mu[p::p] *= -1
    if p*p <= N: mu[p*p::p*p] = 0
M = np.cumsum(mu, dtype=np.int64)
x = np.arange(N + 1, dtype=np.int64); r = np.sqrt(np.maximum(x, 1)).astype(np.int64)
Qv = 2*M[r] - M
res = {}
for name, A in (("plain M", M), ("within the reach, Q", Qv)):
    ks, pw = [], []
    for k in range(10, 27):
        lo, hi = 2**k, min(2**(k + 1), N)
        xs = np.arange(lo, hi, dtype=np.float64); w = 1/xs
        pw.append(float(np.sum(A[lo:hi].astype(np.float64)**2/xs*w)/np.sum(w))); ks.append(k)
    L = np.array(ks)*math.log(2)
    sl = np.polyfit(L, np.log(pw), 1)[0]
    boot = []
    rng = np.random.default_rng(0)
    for _ in range(400):
        idx = rng.integers(0, len(ks), len(ks)); boot.append(np.polyfit(L[idx], np.log(np.array(pw)[idx]), 1)[0])
    res[name] = (sl, np.std(boot))
    print(f"{name:22s}: tilt {sl:+.3f} +- {np.std(boot):.3f} (per doubling: {', '.join(f'{p:.3f}' for p in pw[::4])} ...)")
d = res["within the reach, Q"][0] - res["plain M"][0]
print(f"the reach changes the tilt by {d:+.3f}; CMB needs -0.035. The reach adds 2M(sqrt N), whose share falls as N^(-1/4): a fading correction, not a steady tilt")
