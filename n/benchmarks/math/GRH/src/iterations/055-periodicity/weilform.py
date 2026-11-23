"""Weil's quadratic form on even test functions supported in [−L, L] (Zhu's normalisation):

  Q(f) = 2·F(i/2)² + (1/π) ∫_0^∞ F(t)² Ψ(t) dt,
  Ψ(t) = Re ψ(1/4 + it/2) − log π − Σ_{glyph words n, log n < 2L} 2 w(n) n^(−1/2) cos(t log n),

with F(t) = ∫ f(u) e^{itu} du and w(n) = Λ(n) for the integers. RH ⇒ Q ≥ 0.

A "glyph system" lists (size, weight) for each glyph word n = p^k, so the periodicity of
any glyph can be broken: resize ◆ to 2(1+δ), drop or reweight ◆◆, and so on.
Basis: φ_j(u) = (1 − x²)^4 P_j(x), x = u/L, even j. F is exact via spherical Bessel."""
import numpy as np
from numpy.polynomial import legendre as Leg
from scipy.special import spherical_jn, psi
from scipy.linalg import eigh
from numpy.linalg import eigvalsh

def integer_system(Smax):
    """Glyph words n = p^k with log n < Smax: list of (size n, weight log p)."""
    out = []
    nmax = int(np.exp(Smax)) + 1
    for p in range(2, nmax + 1):
        if all(p % q for q in range(2, int(p ** 0.5) + 1)):
            q = p
            while np.log(q) < Smax:
                out.append((float(q), np.log(p)))
                q *= p
    return out

def form(L, system, J=16, T=None, panels=None, nodes=16, nx=768):
    """Orthonormal basis φ_j = c_j (1 − x²)^4 C_j^{(8.5)}(x), even j < 2J (Gegenbauer weight
    (1 − x²)^8 makes them orthogonal in plain L²). F by Gauss–Legendre in x."""
    from scipy.special import eval_gegenbauer
    xs, ws = np.polynomial.legendre.leggauss(nx)
    js = np.arange(0, 2 * J, 2)
    Phi = np.array([(1 - xs ** 2) ** 4 * eval_gegenbauer(j, 8.5, xs) for j in js])
    norms = np.sqrt(L * (Phi ** 2 * ws).sum(1))
    Phi /= norms[:, None]                                 # ∫ φ_j φ_k du = δ_jk
    T = T or 400.0 / L
    panels = panels or int(4 * T)
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    edges = np.linspace(0, T, panels + 1)
    t = ((edges[:-1, None] + edges[1:, None]) / 2 + (edges[1:, None] - edges[:-1, None]) / 2 * xg).ravel()
    wt = ((edges[1:, None] - edges[:-1, None]) / 2 * wg).ravel()
    F = (Phi * (L * ws)) @ np.cos(L * np.outer(xs, t))    # even φ ⇒ F real
    Fi = (Phi * (L * ws)) @ np.exp(-L * xs / 2)
    arch = psi(0.25 + 0.5j * t).real - np.log(np.pi)
    def tform(weight):
        return (F * (weight * wt)) @ F.T / np.pi
    A = 2 * np.outer(Fi, Fi) + tform(arch)
    P = np.zeros_like(A)
    for size, wgt in system:
        if np.log(size) < 2 * L:
            P += tform(2 * wgt / np.sqrt(size) * np.cos(t * np.log(size)))
    return A, P, np.eye(len(js))

def lam_min(L, system, **kw):
    A, P, G = form(L, system, **kw)
    return eigvalsh(A - P)[0], eigvalsh(A)[0]

if __name__ == "__main__":
    for L, J in [(0.3466, 12), (0.5, 12), (0.5, 16), (0.5493, 16), (0.6, 16)]:
        sysI = integer_system(2 * L)
        lm, la = lam_min(L, sysI, J=J)
        print(f"L={L:.4f} (S={2*L:.4f}, glyph words {[int(s) for s,_ in sysI]})  J={J}: "
              f"λ_min(Q) = {lm:.3e}   λ_min(chain side alone) = {la:.3e}")
