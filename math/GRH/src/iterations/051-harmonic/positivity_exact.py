"""Weil's form Q_a = A − P_odd − P_see with exact autocorrelations.
φ_j(u) = (1 − x²)^4 P_j(x), x = 2u/a: polynomials in u, so g_jk(v) = ∫ φ_j(t) φ_k(t − v) dt
is integrated exactly; Gauss–Legendre quadrature for the pole and Fourier pieces."""
import sys
import numpy as np
from numpy.polynomial import Polynomial as Poly, legendre
from scipy.special import psi
from positivity import mangoldt_split

def basis_polys(a, J):
    x = Poly([0, 2 / a])
    w = (1 - x * x) ** 4
    ps = []
    for j in range(J):
        c = np.zeros(j + 1); c[j] = 1
        Pj = Poly(legendre.leg2poly(c))(x)
        ps.append(w * Pj)
    # L² normalise on [−a/2, a/2]
    out = []
    for p in ps:
        n2 = (p * p).integ()
        out.append(p / np.sqrt(n2(a / 2) - n2(-a / 2)))
    return out

def autocorr(pj, pk, v, a):
    """g_jk(v) = ∫ pj(t) pk(t − v) dt over the overlap of the two supports."""
    lo, hi = max(-a / 2, v - a / 2), min(a / 2, v + a / 2)
    if hi <= lo:
        return 0.0
    q = (pj * pk(Poly([-v, 1]))).integ()
    return q(hi) - q(lo)

def forms(a, J=12):
    ps = basis_polys(a, J)
    def gsym(v):
        M = np.array([[autocorr(ps[j], ps[k], v, a) for k in range(J)] for j in range(J)])
        Mm = np.array([[autocorr(ps[j], ps[k], -v, a) for k in range(J)] for j in range(J)])
        M = (M + Mm) / 2
        return (M + M.T) / 2
    # pole: 2 ∫_{−a}^{a} g(v) cosh(v/2) dv = 4 ∫_0^a g cosh  (g symmetric)
    xg, wg = np.polynomial.legendre.leggauss(80)
    pole = np.zeros((J, J))
    for xi, wi in zip(xg, wg):
        vv = a / 2 * (xi + 1)
        pole += 4 * wi * a / 2 * gsym(vv) * np.cosh(vv / 2)
    logpi = -gsym(0.0) * np.log(np.pi)
    # archimedean: (1/2π) ∫ h(r) Re ψ(1/4 + ir/2) dr with h = φ̂_j conj φ̂_k
    xu, wu = np.polynomial.legendre.leggauss(600)
    uu = a / 2 * xu; wuu = a / 2 * wu
    Phi = np.array([p(uu) for p in ps])                    # J × nodes
    rmax = 3000.0 / a
    xr, wr = np.polynomial.legendre.leggauss(6000)
    rr = rmax * (xr + 1) / 2; wrr = rmax / 2 * wr          # r ∈ [0, rmax], double it (h even part)
    F = (Phi * wuu) @ np.exp(1j * np.outer(uu, rr))        # J × nr
    wpsi = psi(0.25 + 0.5j * rr).real
    arch = 2 * np.real((F * (wpsi * wrr)) @ F.conj().T) / (2 * np.pi)
    A = pole + logpi + arch
    nmax = int(np.exp(a)) + 1
    odd, see = mangoldt_split(nmax)
    def prime_form(lam):
        out = np.zeros((J, J))
        for n in np.nonzero(lam)[0]:
            out += 2 * lam[n] / np.sqrt(n) * gsym(np.log(n))
        return out
    return A, prime_form(odd), prime_form(see)

if __name__ == "__main__":
    J = 12
    for a in [float(t) for t in sys.argv[1:]] or [0.5, 0.69, 1.0, 1.5, 2.0, 3.0, 4.0]:
        A, Po, Ps = forms(a, J)
        Q = A - Po - Ps
        ev, vecs = np.linalg.eigh(Q)
        q = vecs[:, 0]
        print(f"a={a:4.2f}  min eig Q={ev[0]:+.3e}  min eig A={np.linalg.eigvalsh(A)[0]:+.3e}"
              f"  minimiser: A={q@A@q:+.5f} P_odd={q@Po@q:+.5f} P_see={q@Ps@q:+.5f}", flush=True)
