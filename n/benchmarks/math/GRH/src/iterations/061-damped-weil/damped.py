"""The damped Weil family: Q_a(f) = Weil(h · e^(−a|u|)), h = f * f, for a ≥ 0.

Spectrally Q_a(f) = Σ_ρ (ĥ * P_a)(γ_ρ), P_a the Poisson kernel of width a. So under RH every
Q_a is positive with a margin that does not depend on the support. Q_0 is Weil's form.
In glyph terms the damping shrinks every glyph word's weight from n^(−1/2) to n^(−1/2−a).

t-space (Zhu's normalisation, as in 055/weilform.py):
  Q_a(f) = 2·Ĥ(i/2) + (1/π) ∫_0^∞ F(t)² Ψ_a(t) dt,
  Ψ_a(t) = Re ψ(1/4 + a/2 + it/2) − log π − Σ_{log n < 2L} 2 w(n) n^(−1/2−a) cos(t log n),
  Ĥ(i/2) = 2 ∫_0^{2L} h(s) e^(−a s) cosh(s/2) ds   (computed in u-space: kink at 0).
"""
import sys
import numpy as np
from scipy.special import psi, eval_gegenbauer
from scipy.optimize import brentq
from numpy.linalg import eigvalsh
sys.path.insert(0, "../055-periodicity")
from weilform import integer_system

def basis(J, L, nx=768):
    xs, ws = np.polynomial.legendre.leggauss(nx)
    js = np.arange(0, 2 * J, 2)
    raw = lambda x: np.array([(1 - x ** 2) ** 4 * eval_gegenbauer(j, 8.5, x) for j in js])
    c = 1 / np.sqrt(L * (raw(xs) ** 2 * ws).sum(1))
    def phi(u):                                       # rows = basis functions at points u
        x = np.clip(u / L, -1, 1)
        return c[:, None] * raw(x) * (np.abs(u) <= L)
    return phi, xs, ws

def pole_term(phi, L, a, ns=160, nv=160):
    """Ĥ(i/2) as a J×J matrix: 2 ∫_0^{2L} h_jk(s) e^(−as) cosh(s/2) ds."""
    sg, sw = np.polynomial.legendre.leggauss(ns)
    s = L * (sg + 1); sw = L * sw                     # s ∈ [0, 2L]
    vg, vw = np.polynomial.legendre.leggauss(nv)
    M = 0
    for si, wi in zip(s, sw):
        lo, hi = si - L, L                            # v ∈ [s − L, L]
        v = (hi - lo) / 2 * vg + (hi + lo) / 2; w = (hi - lo) / 2 * vw
        h = (phi(v) * w) @ phi(si - v).T              # h_jk(s)
        M = M + wi * np.exp(-a * si) * np.cosh(si / 2) * (h + h.T) / 2
    return 2 * M

def form(L, system, a, J=16, T=None, nodes=16):
    phi, xs, ws = basis(J, L)
    Phi = phi(L * xs)
    T = T or 400.0 / L
    panels = int(4 * T)
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    edges = np.linspace(0, T, panels + 1)
    t = ((edges[:-1, None] + edges[1:, None]) / 2 + (edges[1:, None] - edges[:-1, None]) / 2 * xg).ravel()
    wt = ((edges[1:, None] - edges[:-1, None]) / 2 * wg).ravel()
    F = (Phi * (L * ws)) @ np.cos(L * np.outer(xs, t))
    tform = lambda weight: (F * (weight * wt)) @ F.T / np.pi
    A = 2 * pole_term(phi, L, a) + tform(psi(0.25 + a / 2 + 0.5j * t).real - np.log(np.pi))
    P = 0
    for size, wgt in system:
        if np.log(size) < 2 * L:
            P = P + tform(2 * wgt * size ** (-0.5 - a) * np.cos(t * np.log(size)))
    return A - P, (F, Phi, ws)

def lam(L, system, a, J=16):
    return eigvalsh(form(L, system, a, J)[0])[0]

def resized(base, d, S):
    out = []
    for size, w in integer_system(S + 0.6):
        if abs(w - np.log(base)) < 1e-12:
            k = round(np.log(size) / np.log(base)); nb = base * (1 + d)
            out.append((nb ** k, np.log(nb)))
        else:
            out.append((size, w))
    return out

def window(base, L, a, J=16):
    f = lambda d: lam(L, resized(base, d, 2 * L), a, J)
    lo = next((brentq(f, x, 0.0, xtol=1e-10) for x in (-1e-4, -1e-3, -1e-2, -0.1, -0.3) if f(x) < 0), None)
    hi = next((brentq(f, 0.0, x, xtol=1e-10) for x in (1e-3, 1e-2, 0.1, 0.5, 1.5) if f(x) < 0), None)
    return lo, hi

if __name__ == "__main__":
    # check: at a = 0 the u-space pole term equals 2 F(i/2)², and λ_min matches 055
    L = 0.5; phi, xs, ws = basis(16, L)
    Fi = (phi(L * xs) * (L * ws)) @ np.cosh(L * xs / 2)
    print("pole-term check (a=0):", np.abs(pole_term(phi, L, 0.0) - np.outer(Fi, Fi)).max())
    print("λ_min at a=0, S=1.0:", lam(L, integer_system(1.0), 0.0), "(055: 1.1e-6)")
