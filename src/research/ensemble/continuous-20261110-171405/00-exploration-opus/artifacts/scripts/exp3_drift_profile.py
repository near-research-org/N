"""Experiment 3: profile in N of the signed drift at t = gamma_1, versus the oscillating Mertens walk (t = 0).
R(N) = (G_t(N) - N/|zeta(1+it)|^2) / sqrtN, compared with the double-pole prediction / sqrtN.
Deterministic; no random seed.  Usage: python3 exp3_drift_profile.py
"""
import math
import sys

import mpmath as mp

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from tracecore import decompose, spin_values, tallies
from exp2_arithmetic_angle import double_pole_term, main_term

NMAX = 10**6
CHECK = sorted({int(round(10 ** (3 + 0.25 * k))) for k in range(13)})


def main():
    dec = decompose(NMAX)
    g = float(mp.im(mp.zetazero(1)))
    fg = spin_values(NMAX, dec, lambda p: 2.0 * math.cos(g * math.log(p)))
    f0 = spin_values(NMAX, dec, lambda p: 2.0)
    tg, t0 = tallies(fg, CHECK), tallies(f0, CHECK)
    print(f"# t = gamma_1 = {g:.9f}")
    print("# N  R_gamma(N)  pred/sqrtN  ratio  |  M(N)/sqrtN")
    for N in CHECK:
        R = (tg[N] - main_term(N, g)) / math.sqrt(N)
        pred = double_pole_term(N, g)[2] / math.sqrt(N)
        print(f"{N:>8} {R:9.3f} {pred:9.3f} {R/pred:7.3f}  | {t0[N]/math.sqrt(N):7.3f}")


if __name__ == "__main__":
    main()
