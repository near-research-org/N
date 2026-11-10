"""Weil's quadratic form on test functions supported in [−a/2, a/2].

Q_a(φ) = Σ_γ |φ̂(γ)|² (RH ⇒ ≥ 0) = A(φ) − P(φ), where
  A = chain side: poles + log π + archimedean (Γ factor),
  P = glyph side: 2 Σ_{n ≤ e^a} Λ(n) n^(−1/2) (φ∗φ̃)(log n), split into
      P_odd (n = p, p³, …: odd level) and P_see (n = p², p⁴, …: see-through).
Basis: φ_j = (1 − x²)^4 P_j(x), x = 2u/a, Legendre P_j, j < J."""
import sys
import numpy as np
from numpy.polynomial import legendre
from scipy.special import psi

def mangoldt_split(nmax):
    odd = np.zeros(nmax + 1); see = np.zeros(nmax + 1)
    sieve = np.ones(nmax + 1, bool); sieve[:2] = False
    for p in range(2, nmax + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            q, k = p, 1
            while q <= nmax:
                (odd if k % 2 else see)[q] = np.log(p); q *= p; k += 1
    return odd, see

def forms(a, J=12, nu=4001, nr=20001, rmax=None):
    u = np.linspace(-a / 2, a / 2, nu); du = u[1] - u[0]
    x = 2 * u / a
    basis = np.array([(1 - x * x) ** 4 * legendre.legval(x, [0] * j + [1]) for j in range(J)])
    basis /= np.sqrt((basis ** 2).sum(1) * du)[:, None]
    # autocorrelations g_jk(v) on v ∈ [−a, a], symmetrised
    v = np.arange(-(nu - 1), nu) * du
    G = np.empty((J, J, v.size))
    for j in range(J):
        for k in range(J):
            G[j, k] = np.correlate(basis[j], basis[k], mode="full") * du
    G = (G + G[:, :, ::-1]) / 2
    G = (G + G.transpose(1, 0, 2)) / 2
    # chain side
    pole = 2 * (G * np.cosh(v / 2)).sum(-1) * du
    logpi = -G[:, :, nu - 1] * np.log(np.pi)
    rmax = rmax or 400 * 8 / a
    r = np.linspace(-rmax, rmax, nr); dr = r[1] - r[0]
    F = basis @ np.exp(1j * np.outer(u, r)) * du               # φ̂_j(r)
    w = psi(0.25 + 0.5j * r).real
    arch = np.real((F * w) @ F.conj().T) * dr / (2 * np.pi)
    A = pole + logpi + arch
    # glyph side
    nmax = int(np.exp(a)) + 1
    odd, see = mangoldt_split(nmax)
    def prime_form(lam):
        n = np.nonzero(lam)[0]
        if n.size == 0:
            return np.zeros((J, J))
        idx = np.clip(np.round((np.log(n) + a) / du).astype(int), 0, v.size - 1)
        return 2 * (G[:, :, idx] * (lam[n] / np.sqrt(n))).sum(-1)
    return A, prime_form(odd), prime_form(see)

if __name__ == "__main__":
    for a in [float(t) for t in sys.argv[1:]] or [0.5, 0.69, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.0]:
        A, Po, Ps = forms(a)
        Q = A - Po - Ps
        ev, vecs = np.linalg.eigh(Q)
        q = vecs[:, 0]
        Aq, Poq, Psq = q @ A @ q, q @ Po @ q, q @ Ps @ q
        evA = np.linalg.eigvalsh(A)[0]
        print(f"a={a:4.2f}  min eig Q={ev[0]:+.3e}  (A's min {evA:.3e})  at the minimiser: "
              f"A={Aq:.4f}  P_odd={Poq:+.4f}  P_see={Psq:+.4f}  glyph/chain={(Poq+Psq)/Aq:.4f}")
