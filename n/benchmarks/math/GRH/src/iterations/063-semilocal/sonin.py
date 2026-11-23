"""Sonin decomposition of Weil's form, semilocally (Connes–Consani, arXiv:2006.13771, Thm 7).

Even test f on [−L, L], F(t) = ∫ f e^{itu} du, autocorrelation c = f ⋆ f supported in [−S, S],
S = 2L. In Zhu's normalisation (055 weilform):

  Weil  Q   = 2F(i/2)² + (1/π)∫_0^∞ F² [2θ'(t)] dt − Σ_n Λ(n) n^(−1/2) 2c(log n),
  Sonin Son = (1/π)∫_0^∞ F² [2θ'(t)] dt + E,   E = ∫ c(u) ε(e^|u|) du   (Thm 7: Son ≥ 0),
  R = Q − Son = 2F(i/2)² − E − (glyph terms).

Connes–Consani prove R ≥ 0 on {F(i/2) = F(0) = 0} for S ≤ log 2 (no glyph enters), hence Weil
positivity there. The semilocal question: does R stay ≥ 0 once glyphs enter?"""
import sys
import numpy as np
from scipy.special import eval_gegenbauer, psi
from prolate import eps

def basis(L, J, nx):
    xs, ws = np.polynomial.legendre.leggauss(nx)
    js = np.arange(0, 2 * J, 2)
    Phi = np.array([(1 - xs ** 2) ** 4 * eval_gegenbauer(j, 8.5, xs) for j in js])
    Phi /= np.sqrt(L * (Phi ** 2 * ws).sum(1))[:, None]
    return xs, ws, Phi

def tgrid(T, panels, nodes=16):
    xg, wg = np.polynomial.legendre.leggauss(nodes)
    e = np.linspace(0, T, panels + 1)
    t = ((e[:-1, None] + e[1:, None]) / 2 + (e[1:, None] - e[:-1, None]) / 2 * xg).ravel()
    wt = ((e[1:, None] - e[:-1, None]) / 2 * wg).ravel()
    return t, wt

def forms(L, primes, J=16, nx=768, Tmul=3.0, nu=600):
    """Matrices (arch, pole, E, glyph terms per prime) on the even basis."""
    xs, ws, Phi = basis(L, J, nx)
    T = Tmul * 400.0 / L
    t, wt = tgrid(T, int(4 * T))
    F = (Phi * (L * ws)) @ np.cos(L * np.outer(xs, t))
    Fi = (Phi * (L * ws)) @ np.exp(-L * xs / 2)
    F0 = (Phi * (L * ws)).sum(1)
    tf = lambda wgt: (F * (wgt * wt)) @ F.T / np.pi
    arch = tf(psi(0.25 + 0.5j * t).real - np.log(np.pi))
    pole = 2 * np.outer(Fi, Fi)
    # ε̂ of ε truncated to [−S, S] (exact on autocorrelations supported there)
    S = 2 * L
    q, qw = np.polynomial.legendre.leggauss(nu)
    u, uw = (q + 1) / 2 * S, qw * S / 2
    ehat = 2 * (np.cos(np.outer(t, u)) * (eps(np.exp(u)) * uw)).sum(1)
    E = tf(ehat)
    G = {}
    for p in primes:
        Pm = np.zeros_like(arch)
        k = 1
        while k * np.log(p) < S:
            n = p ** k
            Pm += tf(2 * np.log(p) / np.sqrt(n) * np.cos(t * np.log(n)))
            k += 1
        G[p] = Pm
    return arch, pole, E, G, Fi, F0

def restrict(M, cons):
    """M on the orthogonal complement of the constraint vectors."""
    Qb, _ = np.linalg.qr(np.array(cons).T, mode="complete")
    N = Qb[:, len(cons):]
    return N.T @ M @ N

PR = [2, 3, 5, 7, 11, 13]

if __name__ == "__main__":
    J = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    print(f"J = {J}; λ_min on {{F(i/2)=0, F(0)=0}}  (and on {{F(i/2)=0}} in brackets)")
    print(f"{'S':>6} {'Son':>11} {'R0=−E':>11} {'R full':>11} {'Weil Q':>11}   glyphs")
    for S in [0.4, 0.6, 0.6931, 0.8, 0.9, 1.0, 1.0986, 1.2, 1.4, 1.6, 1.8, 2.0]:
        L = S / 2
        arch, pole, E, G, Fi, F0 = forms(L, PR, J=J)
        Pall = sum(G[p] for p in PR if np.log(p) < S)
        Son = arch + E
        R0 = -E
        R = -E - Pall
        Q = arch + pole - Pall
        lm = lambda M, c: np.linalg.eigvalsh(restrict(M, c))[0]
        c2, c1 = [Fi, F0], [Fi]
        print(f"{S:6.4f} {lm(Son,c2):11.3e} {lm(R0,c2):11.3e} {lm(R,c2):11.3e} {lm(Q,c2):11.3e}"
              f"   {[p for p in PR if np.log(p) < S]}   [Son {np.linalg.eigvalsh(Son)[0]:.2e}, R {lm(R,c1):.2e}]",
              flush=True)
