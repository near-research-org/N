"""Exp 4. (a) Full double-pole residue of zeta(s) N^s /(s zeta(s+ig) zeta(s-ig)) at s=1/2 for g = gamma_k,
compared with the measured E_g(N) = G_g(N) - N/|zeta(1+ig)|^2.
(b) Gaussian r-average around gamma_1: I(N) = int w(r) E_r(N) dr, w(r)=exp(-(r-gamma_1)^2/(2 sw^2)).
Heuristic prediction (pinch of rho_1 with its conjugate): I(N) ~ 2 pi zeta(1/2)/|zeta'(rho_1)|^2 * sqrt(N),
a NON-oscillating term.  Deterministic; trapezoid rule step 0.01 on |r-gamma_1| <= 4 sw."""
import math, sys, os
sys.path.insert(0, os.path.dirname(__file__))
from common import *
import mpmath as mp
mp.mp.dps = 20
N = 200000
spf = spf_sieve(N); rest, pr, deep = decomp(N, spf)
primes = [p for p in range(2, N + 1) if spf[p] == p]
logp = [0.0] * (N + 1)
for p in primes: logp[p] = math.log(p)
cps = [2000, 20000, 200000]
def E(r):
    simple = [0.0] * (N + 1); deepv = [0.0] * (N + 1)
    for p in primes:
        c = 2 * math.cos(r * logp[p]); simple[p] = 1 - c; deepv[p] = 2 - c
    out = tally_values(N, rest, pr, deep, simple, deepv, cps)
    dens = 1.0 / float(abs(mp.zeta(mp.mpc(1, r))) ** 2)
    return [out[n] - dens * n for n in cps]
def residue(g, n):
    f = lambda th: (lambda s: mp.zeta(s) * mp.power(n, s) / (s * mp.zeta(s + 1j * g) * mp.zeta(s - 1j * g))
                    * 0.2 * mp.exp(1j * th))(0.5 + 0.2 * mp.exp(1j * th))
    return float(mp.re(mp.quad(f, mp.linspace(0, 2 * mp.pi, 9)) / (2 * mp.pi)))
print("(a) resonance: measured E vs full residue at s=1/2")
print("%4s %10s %14s %14s %12s" % ("zero", "N", "E measured", "residue", "diff/sqrtN"))
gam = [mp.im(mp.zetazero(k)) for k in (1, 2, 3)]
for k, g in enumerate(gam, 1):
    Ev = E(float(g))
    for n, e in zip(cps, Ev):
        res = residue(g, n)
        print("%4d %10d %14.2f %14.2f %12.4f" % (k, n, e, res, (e - res) / math.sqrt(n)))
print("(b) Gaussian r-average around gamma_1")
g1 = float(gam[0]); zp2 = float(abs(mp.diff(mp.zeta, mp.mpc(0.5, gam[0]))) ** 2); z12 = float(mp.zeta(0.5))
for sw in (0.3,):
    h = 0.01; K = int(round(4 * sw / h)); I = [0.0] * len(cps)
    for j in range(-K, K + 1):
        r = g1 + j * h; w = math.exp(-(j * h) ** 2 / (2 * sw * sw)) * h
        Ev = E(r)
        for i in range(len(cps)): I[i] += w * Ev[i]
    pred = 2 * math.pi * z12 / zp2
    print("sw=%.2f  prediction I/sqrtN -> %.4f" % (sw, pred))
    for n, v in zip(cps, I):
        print("   N=%7d  I=%12.2f  I/sqrtN=%9.4f" % (n, v, v / math.sqrt(n)))
