"""What record would a joint (mixed) second moment give?

Hypothesis H(eta) (and H'(th) below): for detector lengths N1 = U^r, N2 = U^m with s = r + m in [1, 3/2],
    sum_psi |M(psi) S(psi)|^2  <<  U^(s - eta)        (large sieve gives U + U^s, i.e. eta = 0)
Then #{|M|^2 >= U^(delta r), |S|^2 >= U^(delta m)} <= U^(s - eta - delta s): mixed count exponent
mix(s) = s(1 - delta) - eta, with no prime-sum (x) saving. The zero may pick any length s >= t, so
    short(t) = sup_{s >= t} min(sep(s), mix(s)),    R = min_t max(long(t), short(t)).
R is put into Liu's exponent system (049 levers.py) in place of the closed form.
Grid error is removed by using  R_closed + (R_grid_with_mix - R_grid_without_mix).
"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

alpha = 5 / 6
dg = np.linspace(1e-4, alpha, 240)[:, None, None]
xg = np.linspace(0, 0.5, 41)[None, :, None]
sg = np.linspace(1.0, 1.5, 2001)[None, None, :]


def sep(s, d, x, kappa):
    c = 2 / (3 * kappa)
    r = ((2 - c * x) * s + c * x / 2 - x) / (3 - (1 + c) * x)
    r = np.clip(r, s - 0.5, np.minimum(s, 1.0))
    FI = x + (1 - x) * r
    m = s - r
    FS = 2 * m * (1 - c * x / 2) + c * x / 2
    return 1 - d * np.minimum(FI, FS)


def R_grid(kappa, eta, theta=1.0):
    g = sep(sg, dg, xg, kappa)
    if eta is not None:
        g = np.minimum(g, 1 + theta * (sg - 1) - dg * sg - eta)
    short = np.maximum.accumulate(g[..., ::-1], axis=-1)[..., ::-1]   # sup over s >= t
    long = 1 - alpha + (alpha - dg) * sg
    return np.maximum(short, long).min(axis=-1)


def R_closed(kappa):
    c = 2 / (3 * kappa); d, x = dg[..., 0], xg[..., 0]
    D = 3 - (1 + c) * x; P = (2 - c * x) * (1 - x); J = (alpha - d) * D + d * P
    return 1 - d + (alpha - d) * d * P / (2 * J)


def record(eta, iters=3, theta=1.0):
    kappa = 0.74991
    for _ in range(iters):
        Rc = R_closed(kappa)
        R = Rc if eta is None else Rc + (R_grid(kappa, eta, theta) - R_grid(kappa, None))
        d, x = dg[..., 0], xg[..., 0]

        def maxE(b, l):
            h = (1 + b + 3 * l) / 2
            return (-0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)).max()

        def worst(l):
            return minimize_scalar(lambda b: maxE(b, l), bounds=(-0.2, 0.4), method="bounded",
                                   options={"xatol": 1e-10}).fun
        B = 11 / 12 - brentq(worst, 0.05, 0.4, xtol=1e-12) / 4
        kappa = min(1.0, max(13 / 18, 2 * B - 1))   # bootstrap: kappa >= 2B - 1
    return B, kappa


if __name__ == "__main__":
    B0, k0 = record(None)
    print(f"no mixed moment: theta = {B0:.6f}  (Liu 0.874957; grid 240x41)")
    for eta in [0.0, 0.01, 0.02, 0.022, 0.025, 0.03, 0.04, 0.05, 0.1, 0.2, 1.0]:
        B, k = record(eta)
        print(f"H(eta={eta:5.3f}): theta = {B:.6f}  (dtheta = {B - B0:+.6f}, kappa = {k:.5f})")
    print("\nH'(th): sum|MS|^2 << U^(1 + th (s - 1))   (th = 1: large sieve; th = 0: what the proxy family shows)")
    for th in [1.0, 0.9, 0.85, 0.83, 0.8, 0.75, 0.5, 0.25, 0.0]:
        B, k = record(0.0, theta=th)
        print(f"H'(th={th:4.2f}): theta = {B:.6f}  (dtheta = {B - B0:+.6f})")
