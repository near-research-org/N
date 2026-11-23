"""Exp 2: prime-dependent angle flow theta_p = r*log p, c_p = 2cos(r log p).
F_r(s) = zeta(s)/(zeta(s+ir) zeta(s-ir)).  Prediction: G_r(N) = N/|zeta(1+ir)|^2 + E_r(N),
E_r = O(sqrt N)-scale off resonance; at r = gamma (zero ordinate) a double pole at s=1/2 gives
E_r ~ 2 zeta(1/2)/|zeta'(rho)|^2 * sqrt(N) log N (leading order only).  Deterministic."""
import math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from common import *
import mpmath as mp
N = 200000
spf = spf_sieve(N); rest, pr, deep = decomp(N, spf)
primes = [p for p in range(2, N + 1) if spf[p] == p]
logp = {p: math.log(p) for p in primes}
g1, g2, g3 = [float(mp.im(mp.zetazero(k))) for k in (1, 2, 3)]
grid = [0.0, 1.0, 5.0, 10.0] + [round(13.6 + 0.05 * i, 2) for i in range(23)] + [g1, 17.5, 19.0, g2, 23.0, g3]
grid = sorted(set(grid))
cps = [20000, 200000]
z12 = float(mp.zeta(0.5))
print("N=%d zeta(1/2)=%.6f gamma1=%.6f gamma2=%.6f gamma3=%.6f" % (N, z12, g1, g2, g3))
print("%10s %12s %14s %14s | %14s %14s" % ("r", "dens", "E(2e4)/sqrtN", "E(2e5)/sqrtN", "E/(sqrtN logN)@2e4", "@2e5"))
for r in grid:
    simple = [0.0] * (N + 1); deepv = [0.0] * (N + 1)
    for p in primes:
        c = 2 * math.cos(r * logp[p]); simple[p] = 1 - c; deepv[p] = 2 - c
    out = tally_values(N, rest, pr, deep, simple, deepv, cps)
    dens = 0.0 if r == 0 else 1.0 / float(abs(mp.zeta(mp.mpc(1, r))) ** 2)
    row = []
    for n in cps:
        E = out[n] - dens * n
        row.append((E / math.sqrt(n), E / (math.sqrt(n) * math.log(n))))
    tag = ""
    for k, g in ((1, g1), (2, g2), (3, g3)):
        if abs(r - g) < 1e-9:
            zp = abs(mp.diff(mp.zeta, mp.mpc(0.5, g)))
            tag = "  <- zero %d; leading prediction E/(sqrtN logN) -> %.4f" % (k, 2 * z12 / float(zp) ** 2)
    print("%10.5f %12.6f %14.4f %14.4f | %14.4f %14.4f%s" % (r, dens, row[0][0], row[1][0], row[0][1], row[1][1], tag))
