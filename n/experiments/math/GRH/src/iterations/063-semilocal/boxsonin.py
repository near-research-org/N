"""Sonin spaces in a box, archimedean and semilocal (S = {∞, p, …}).

Work on L²([1, X], dx) ≅ L²([0, U], du), x = e^u, φ(x) = e^(−u/2) h(u); then the scaling
ϑ(f) is convolution in u and the Mellin transform is ĥ(s) = ∫ h e^(−isu) du.

Archimedean Sonin space (Connes–Consani): {φ: φ = 0 on [0, 1], Fφ = 0 on [0, 1]}. On
L²[1, ∞) its projection is exactly

  Π_∞ = P − P Π_{V₂} P − Σ_n τ_n² |Pη_n⟩⟨Pη_n|,   V₂ = F L²[0, 1],  τ_n² = λ_n²/(1 − λ_n²).

Semilocal Sonin space (Connes–Consani–Moscovici, arXiv:2310.18423, Thm 4.6): on the slice
L²(R)_ev of L²(X_S)^{K_S} it is T·(archimedean), T = Π_{p∈S} (1 − p^(−1/2) ϑ(p)), i.e.
h ↦ h(u) − p^(−1/2) h(u − log p) for each glyph.

Trace densities (Son(f) = (1/2π)∫ f̂(s) κ(s) ds):
  κ_∞(s) = Σ_k |σ̂_k(s)|²,      κ_S(s) = v(s)* B⁻¹ v(s),  v_k = (Tσ_k)^, B = Gram(Tσ_k),
with σ_k the box Sonin states. Check: κ_∞ = 2θ'(s) + ε̂(s) (Thm 7)."""
import numpy as np
from numpy.polynomial import legendre as Leg
from prolate import eta, lam, eps

def legbasis(U, N, u):
    """Orthonormal Legendre basis on [0, U] at points u, shape (N, len(u))."""
    z = 2 * u / U - 1
    V = Leg.legvander(z, N - 1).T
    return V * np.sqrt((2 * np.arange(N) + 1) / U)[:, None]

def sonin_box(X=40.0, N=350, nu=2400, npq=400, thresh=0.5):
    U = np.log(X)
    q, qw = Leg.leggauss(nu)
    u, uw = (q + 1) / 2 * U, qw * U / 2
    H = legbasis(U, N, u)                              # h_i(u_k)
    # Φ_i(p) = 2 ∫ h_i(u) e^{u/2} cos(2π p e^u) du on p ∈ [0, 1]
    pq, pw = Leg.leggauss(npq)
    p, pw = (pq + 1) / 2, pw / 2
    Hw = H * (uw * np.exp(u / 2))
    Phi = 2 * Hw @ np.cos(2 * np.pi * np.outer(np.exp(u), p))
    MV = (Phi * pw) @ Phi.T
    A = Hw @ eta(np.exp(u))                            # ⟨φ_i, P η_n⟩
    tau2 = lam ** 2 / (1 - lam ** 2)
    MP = (A * tau2) @ A.T
    C = np.eye(N) - MV - MP
    c, W = np.linalg.eigh(C)
    keep = c > thresh
    return dict(U=U, u=u, uw=uw, H=H, c=c, W=W[:, keep], ck=c[keep], N=N)

def hat_on(hvals, u, uw, s):
    """ĥ(s) = ∫ h(u) e^{−isu} du for rows of hvals sampled at quadrature nodes u."""
    return (hvals * uw) @ np.exp(-1j * np.outer(u, s))

def kappa(box, s, glyphs=()):
    """Trace density of the archimedean (glyphs = ()) or semilocal Sonin space.

    Uses exact shift overlaps (projection_probe.product_density). An earlier version
    integrated the shifted states with one Gauss rule across their jumps, which moved the
    semilocal remainders by up to 0.008 (caught by Codex, CODEX-RESULTS.md)."""
    from projection_probe import product_density
    return product_density(box, tuple(glyphs))(np.atleast_1d(s))

def theta2(s):
    from scipy.special import psi
    return psi(0.25 + 0.5j * s).real - np.log(np.pi)

def eps_hat(s, umax=5.0, n=500, c=0.32):
    """ε̂(s) = 2∫_0^∞ ε(e^u) cos(su) du; beyond umax, ε ≈ e^(−u/2) − c e^(−3u/2) (fitted)."""
    q, qw = Leg.leggauss(n)
    u, uw = (q + 1) / 2 * umax, qw * umax / 2
    e = eps(np.exp(u))
    head = 2 * (np.cos(np.outer(s, u)) * (e * uw)).sum(1)
    tail = lambda a: 2 * np.real(np.exp((-a + 1j * s) * umax) / (a - 1j * s))
    return head + tail(0.5) - c * tail(1.5)

if __name__ == "__main__":
    import sys
    X = float(sys.argv[1]) if len(sys.argv) > 1 else 40.0
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 350
    box = sonin_box(X, N)
    print(f"X = {X}, N = {N}: {box['W'].shape[1]} Sonin states (eigenvalue > 1/2)")
    s = np.array([0.0, 2, 5, 10, 15, 20, 30, 40, 60, 80, 100, 140])
    k0 = kappa(box, s)
    ex = theta2(s) + eps_hat(s)
    k2 = kappa(box, s, (2,))
    w2 = -2 * sum(np.log(2) * 2 ** (-k / 2) * np.cos(k * s * np.log(2)) for k in range(1, 60))
    for i in range(len(s)):
        print(f"s={s[i]:6.1f}  κ_∞ box {k0[i]:9.5f}  exact 2θ'+ε̂ {ex[i]:9.5f}   "
              f"κ_S(∞,2) {k2[i]:9.5f}  κ_∞+glyph2 {k0[i]+w2[i]:9.5f}  diff {k2[i]-k0[i]-w2[i]:+.5f}")
