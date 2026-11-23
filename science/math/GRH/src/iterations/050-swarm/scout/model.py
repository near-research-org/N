"""Generic count exponent from a list of moment "tools", plugged into Liu's
exponent comparison system (copied from 049/levers.py, density.py).

A selected zero of class (δ, x) gives, for any cutoff t in [1, 3/2] that we choose,
a split (r, m) chosen by the zero, with
    t - 1/2 <= r <= t,  0 <= m <= 1/2,  r + m >= t,
and |M_r|^2 >= U^(δ r), |S_m|^2 >= U^(δ m), selected prime sums with
|Q|^2 >= U^(2 x δ z) per unit prime length z (Liu (5.3)-(5.5), (10.1)-(10.2)).
Each tool turns these into a count exponent; the count is
    R(δ, x) = min_t  max_(r, m)  min_tools  count(r, m).
Lengths are in base U (family size U, conductor ~ U).

Tools available today (Liu §9-10, §29, §34.1):
  I  Möbius second moment (9.1)  : r <= 1:  1 - δ r - 2xδ z,  z = gM (1 - r)/2
     sixth-power amplification (9.3): r >= 1: a(r) - δ r, a(r) = 1 - α + α r, α = 5/6
  S  unweighted fourth moment (9.4): 1 - 2δ m - 2xδ z,  z = gS (1 - 2m)/(6κ)
Hypothetical tools (what a new estimate would give):
  J  joint second moment  Σ_u |M_r S_m Q|^2 << U^(1+η)  when r + γ m + 2z <= 1
  K  k-th power moment     Σ_u |S_m|^(2k)  << U^(1+η)  when k m <= 1
All prime lengths are capped by the available selected length ℓ/h (≈ 0.206).
"""
import numpy as np
from scipy.optimize import brentq, minimize_scalar

TG = np.linspace(1.0, 1.5, 251)         # detector cutoff t
SG = np.linspace(0.0, 0.5, 501)         # m = t - r on the boundary r + m = t


def tools(d, x, kappa, r, m, alpha, gM, gS, cap, joint, kmom):
    zM = np.minimum(gM * np.clip(1 - r, 0, None) / 2, cap)
    eI = np.where(r <= 1, 1 - d * r - 2 * x * d * zM, 1 - alpha + alpha * r - d * r)
    zS = np.minimum(gS * (1 - 2 * m) / (6 * kappa), cap)
    e = np.minimum(eI, 1 - 2 * d * m - 2 * x * d * zS)
    if joint is not None:
        gam, eta, gJ = joint[:3]
        beyond = joint[3] if len(joint) > 3 else None
        room = 1 - r - gam * m
        zJ = np.minimum(gJ * np.clip(room, 0, None) / 2, cap)
        eJ = np.where(room >= -1e-12, 1 + eta - d * (r + m) - 2 * x * d * zJ, np.inf)
        if beyond == "amp":   # sixth-power lift of the joint moment past the diagonal
            s_ = r + gam * m
            eJ = np.minimum(eJ, np.where(s_ > 1, 1 - alpha + alpha * s_ + eta - d * (r + m), np.inf))
        e = np.minimum(e, eJ)
    if kmom is not None:
        k, eta = kmom
        e = np.minimum(e, np.where(k * m <= 1 + 1e-12, 1 + eta - k * d * m, np.inf))
    return e


def count_grid(dl, xs, kappa, alpha=5 / 6, gM=1.0, gS=1.0, cap=0.2056,
               joint=None, kmom=None, full2d=False):
    """R(δ, x) on dl × xs.  joint = (γ, η, gJ) or None; kmom = (k, η) or None.
    Default: the zero takes r + m = t (all tools below are nonincreasing in r and m);
    full2d=True also lets it take r + m = t + s, s in [0, 1/2] (slow, for checks)."""
    t = TG[:, None]; m = SG[None, :]; r = t - m
    out = np.empty((len(dl), len(xs)))
    for i, d in enumerate(dl):
        for j, x in enumerate(xs):
            e = tools(d, x, kappa, r, m, alpha, gM, gS, cap, joint, kmom)
            best = e.max(axis=1)
            if full2d:
                for s in np.linspace(0, 0.5, 51)[1:]:
                    rr, mm = t - m, m + s
                    ok = mm <= 0.5 + 1e-12
                    e2 = np.where(ok, tools(d, x, kappa, rr, mm, alpha, gM, gS, cap, joint, kmom), -np.inf)
                    best = np.maximum(best, e2.max(axis=1))
            out[i, j] = best.min()
    return out


def closed(d, x, kappa, alpha=5 / 6):
    c = 2 / (3 * kappa); D = 3 - (1 + c) * x; P = (2 - c * x) * (1 - x)
    J = (alpha - d) * D + d * P
    return 1 - d + (alpha - d) * d * P / (2 * J)


DL = np.linspace(0.01, 5 / 6, 84)
XS = np.linspace(0, 0.5, 11)


def record(Rfun, kmin=13 / 18):
    """Smallest B = 11/12 - ℓ/4 with max E <= 0; Rfun(kappa) -> R on DL × XS."""
    cache = {}

    def Rk(kappa):
        key = round(kappa, 4)
        if key not in cache:
            cache[key] = Rfun(key)
        return cache[key]

    d = DL[:, None]; x = XS[None, :]

    def worst(l):
        B = 11 / 12 - l / 4
        kappa = min(1.0, max(kmin, 2 * B - 1))
        R = Rk(kappa)
        def maxE(b):
            h = (1 + b + 3 * l) / 2
            return (-0.25 + b / 6 + 1.25 * l + (0.5 + l) * d + l * x * d - h * (1 - R)).max()
        return minimize_scalar(maxE, bounds=(-0.2, 0.4), method="bounded",
                               options={"xatol": 1e-10}).fun
    l = brentq(worst, 0.05, 0.45, xtol=1e-9)
    return 11 / 12 - l / 4


if __name__ == "__main__":
    k = 0.74991
    for d, x in [(0.38858, 0.5), (0.2, 0.3), (0.6, 0.5), (0.3, 0.0)]:
        R = count_grid([d], [x], k)[0, 0]
        print(f"δ={d}, x={x}: grid R = {R:.5f}, closed = {closed(d, x, k):.5f}")
    base = record(lambda kap: count_grid(DL, XS, kap))
    clo = record(lambda kap: closed(DL[:, None], XS[None, :], kap))
    print(f"record from grid count: {base:.6f};  from closed form on same grid: {clo:.6f}")
