"""Experiment 2: arithmetic angles theta_p = t log p, i.e. c_p = p^{it} + p^{-it} = 2 cos(t log p).

Exact identity (Euler factors): F_t(s) = sum f_t(n) n^-s = zeta(s) / (zeta(s-it) zeta(s+it)).
Perron main term: residue at s = 1 gives N / |zeta(1+it)|^2.
If t = gamma is a zero ordinate (rho = 1/2 + i gamma), zeta(s+i gamma) and zeta(s-i gamma) both vanish
at s = 1/2: a REAL double pole with leading Laurent coefficient a = zeta(1/2)/|zeta'(rho)|^2 < 0.
Predicted extra non-oscillating term: sqrt(N) * (a (2 log N - 4) + 2 h'(1/2)).

Part A: scan t in [10, 40] at N = 1e5; report D(t) = (G_t(N) - N/|zeta(1+it)|^2)/(sqrt N log N).
Part B: at N = 1e6 and t = gamma_1, gamma_2 compare the double-pole prediction.
Deterministic; no random seed.  Usage: python3 exp2_arithmetic_angle.py [A|B]
"""
import math
import sys
import time

import mpmath as mp

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from tracecore import decompose, spin_values

mp.mp.dps = 20


def tally_t(N, dec, t):
    f = spin_values(N, dec, lambda p: 2.0 * math.cos(t * math.log(p)))
    return math.fsum(f[1:N + 1])


def main_term(N, t):
    return N / float(abs(mp.zeta(1 + 1j * t)) ** 2)


def part_a():
    N = 10**5
    dec = decompose(N)
    t0 = time.time()
    rows = []
    t = 10.0
    while t <= 40.0 + 1e-9:
        G = tally_t(N, dec, t)
        D = (G - main_term(N, t)) / (math.sqrt(N) * math.log(N))
        rows.append((t, G, D))
        t = round(t + 0.05, 10)
    print(f"# Part A: N={N}, {len(rows)} t-values, {time.time()-t0:.1f}s")
    print("# t  G_t(N)  D(t)=(G-N/|zeta(1+it)|^2)/(sqrtN logN)")
    for r in rows:
        print(f"{r[0]:.2f} {r[1]:.3f} {r[2]:.4f}")
    # local minima below -1 (dips)
    print("# local minima of D with D < -1.0:")
    for i in range(1, len(rows) - 1):
        if rows[i][2] < rows[i - 1][2] and rows[i][2] < rows[i + 1][2] and rows[i][2] < -1.0:
            print(f"#   t={rows[i][0]:.2f} D={rows[i][2]:.3f}")
    print("# first zero ordinates:", [float(mp.im(mp.zetazero(k))) for k in range(1, 7)])


def double_pole_term(N, gamma):
    rho = mp.mpc(0.5, gamma)
    z1 = mp.zeta(rho, derivative=1)
    z2 = mp.zeta(rho, derivative=2)
    u = 1 / z1
    up = -z2 / (2 * z1 ** 2)
    v, vp = mp.conj(u), mp.conj(up)
    a = mp.zeta(0.5) * u * v
    hp = mp.zeta(0.5, derivative=1) * u * v + mp.zeta(0.5) * (up * v + u * vp)
    return float(mp.re(a)), float(mp.re(hp)), float(mp.re(mp.sqrt(N) * (a * (2 * mp.log(N) - 4) + 2 * hp)))


def part_b():
    N = 10**6
    dec = decompose(N)
    for k in (1, 2):
        g = float(mp.im(mp.zetazero(k)))
        for t in (g, g + 0.5):
            G = tally_t(N, dec, t)
            mt = main_term(N, t)
            line = f"k={k} t={t:.6f}: G={G:.2f} main={mt:.2f} G-main={G-mt:.2f} (G-main)/sqrtN={(G-mt)/1000:.3f}"
            if t == g:
                a, hp, pred = double_pole_term(N, g)
                line += f"  a={a:.4f} h'={hp:.4f} doublePolePred={pred:.2f} ratio={(G-mt)/pred:.3f}"
            print(line)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "A"
    part_a() if which == "A" else part_b()
