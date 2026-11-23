# Construct 4: direction counted on alternate glyphs (p_1, p_3, p_5, ... = 2, 5, 11, 17, ...).
# W_A(x) = sum_{n<=x} (-1)^{Omega_A(n)}.  Dirichlet series F = zeta(2s)^{1/2} H(s), no zeros, no poles.
# Compare the detrended oscillation of W_A(x)/sqrt x with that of L(x)/sqrt x and a random half.
import numpy as np, sys, math
from common import primes_upto
N = int(float(sys.argv[1]))
P = primes_upto(N)
omA = np.zeros(N+1, np.int8); om = np.zeros(N+1, np.int8); omR = np.zeros(N+1, np.int8)
rnd = np.random.default_rng(7).random(len(P)) < 0.5
for i, p in enumerate(P):
    p = int(p); pk = p
    while pk <= N:
        om[pk::pk] += 1
        if i % 2 == 0: omA[pk::pk] += 1
        if rnd[i]: omR[pk::pk] += 1
        pk *= p
def walk(a):
    s = (1 - 2*(a & 1)).astype(np.int8); s[0] = 0
    return np.cumsum(s, dtype=np.int64)
# H(1/2) = prod_p ((sqrt p + 1)/(sqrt p - 1))^{eps_p/2}, eps_p = -1 on alternate glyphs, +1 otherwise
eps = np.where(np.arange(len(P)) % 2 == 0, -1.0, 1.0)
sp = np.sqrt(P.astype(float)); terms = eps/2*np.log((sp+1)/(sp-1))
logH = np.cumsum(terms); H = math.exp(0.5*(logH[-1] + logH[-2]))   # average of two partial sums (pairing)
print(f"H(1/2) = {H:.5f}  (partial products at last two primes: {math.exp(logH[-2]):.5f}, {math.exp(logH[-1]):.5f})")
xs = np.unique(np.geomspace(1e4, N, 3000).astype(np.int64))
u = np.log(xs)
for name, a in (("alternate glyphs", omA), ("all glyphs (L)", om), ("random half", omR)):
    W = walk(a)[xs]; r = W/np.sqrt(xs)
    pred = H*math.sqrt(2)/np.sqrt(np.pi*u) if name == "alternate glyphs" else None
    # detrend: least squares on smooth basis in 1/u (main term + secondary terms)
    B = np.vstack([u**-0.5, u**-1.5, u**-2.5, np.ones_like(u), 1/u]).T
    coef, *_ = np.linalg.lstsq(B, r, rcond=None); res = r - B @ coef
    s = f"{name:17s}: r=W/sqrt x at 1e4,1e6,1e8 = {r[0]:+.3f} {r[np.searchsorted(xs,10**6)]:+.3f} {r[-1]:+.3f};"
    if pred is not None: s += f" main-term prediction {pred[0]:.3f} {pred[np.searchsorted(xs,10**6)]:.3f} {pred[-1]:.3f};"
    q = len(u)//3
    s += f" detrended rms on thirds of log-range: {np.sqrt(np.mean(res[:q]**2)):.4f} {np.sqrt(np.mean(res[q:2*q]**2)):.4f} {np.sqrt(np.mean(res[2*q:]**2)):.4f}"
    print(s)
