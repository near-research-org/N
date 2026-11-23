"""Weil's explicit formula, two sides (Guinand–Weil for ζ):

  Σ_γ h(γ) = h(i/2) + h(−i/2) − g(0)·log π + (1/2π)∫ h(r) Re ψ(1/4 + ir/2) dr
             − 2 Σ_n Λ(n) n^(−1/2) g(log n),

with h(r) = ∫ g(u) e^{iru} du, g even. Chain side = pole + log π + archimedean;
glyph side = the prime-power sum. With g = φ∗φ̃, h = |φ̂|² ≥ 0, so RH ⇒ RHS ≥ 0."""
import numpy as np
from scipy.special import psi
from scipy.integrate import quad

def mangoldt(nmax):
    lam = np.zeros(nmax + 1)
    sieve = np.ones(nmax + 1, bool); sieve[:2] = False
    for p in range(2, nmax + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            q = p
            while q <= nmax:
                lam[q] = np.log(p); q *= p
    return lam

def rhs(g, h, umax, rmax=4000.0):
    pole = 2 * quad(lambda u: g(u) * np.cosh(u / 2), -umax, umax, limit=400)[0]
    logpi = -g(0.0) * np.log(np.pi)
    arch = quad(lambda r: h(r) * psi(0.25 + 0.5j * r).real, -rmax, rmax, limit=2000)[0] / (2 * np.pi)
    nmax = int(np.exp(umax)) + 1
    lam = mangoldt(nmax)
    n = np.nonzero(lam)[0]
    prime = -2 * np.sum(lam[n] / np.sqrt(n) * np.array([g(np.log(k)) for k in n]))
    return pole, logpi, arch, prime

if __name__ == "__main__":
    # check with a Gaussian pair: g(u) = e^{-u²/(2s²)}/(s√(2π)), h(r) = e^{-s² r²/2}
    import mpmath
    import sys
    s = float(sys.argv[1]) if len(sys.argv) > 1 else 0.1
    g = lambda u: np.exp(-u * u / (2 * s * s)) / (s * np.sqrt(2 * np.pi))
    h = lambda r: np.exp(-s * s * r * r / 2)
    parts = rhs(g, h, umax=12 * s, rmax=60 / s)
    zeros = [float(mpmath.zetazero(k).imag) for k in range(1, 150)]
    lhs = 2 * sum(h(gm) for gm in zeros)     # ±γ
    print("pole, log π, archimedean, primes:", [round(x, 6) for x in parts])
    print(f"s = {s}: RHS = {sum(parts):.10f}   Σ over zeros = {lhs:.10f}")
