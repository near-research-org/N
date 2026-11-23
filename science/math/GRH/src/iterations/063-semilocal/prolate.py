"""Connes–Consani's archimedean correction ε(ρ) (arXiv:2006.13771, Thm 7), from the even
prolate functions of bandwidth 2π on [0, 1] (inner product ∫_0^∞, Fourier kernel 2cos(2πxy)).

  A φ(x) = 2 ∫_0^1 cos(2πxy) φ(y) dy,   A ξ_n = λ_n ξ_n,   η_n = F ξ_n (all y ≥ 0),
  ε(ρ) = Σ_n ρ^(1/2)/(1 − λ_n²) ∫_{1/ρ}^1 η_n(v) η_n(ρv) dv   (ρ ≥ 1),  ε(1/ρ) = ε(ρ).

(Uses ξ_n = η_n/λ_n on [0, 1] and ζ_n = 1_{y≥1} η_n/√(1 − λ_n²).)"""
import numpy as np

M = 160
x, w = np.polynomial.legendre.leggauss(M)
x, w = (x + 1) / 2, w / 2
K = 2 * np.cos(2 * np.pi * np.outer(x, x))
sw = np.sqrt(w)
lam, V = np.linalg.eigh(sw[:, None] * K * sw[None, :])
order = np.argsort(-np.abs(lam))
lam, V = lam[order], V[:, order]
NMAX = 7                                   # λ_7 ≈ 1e−8: later modes are negligible
lam, V = lam[:NMAX], V[:, :NMAX]
xi = V / sw[:, None]                       # ξ_n at the nodes, ∫_0^1 ξ_n² = 1

_fine = {}
def _nodes(M):
    """Gauss nodes on [0, 1] with ξ_n interpolated by Nyström (ξ_n = A ξ_n / λ_n)."""
    if M not in _fine:
        xf, wf = np.polynomial.legendre.leggauss(M)
        xf, wf = (xf + 1) / 2, wf / 2
        xif = ((2 * np.cos(2 * np.pi * np.outer(xf, x)) * w) @ xi) / lam
        _fine[M] = (xf, wf, xif)
    return _fine[M]

def eta(y):
    """η_n(y) = 2∫_0^1 ξ_n(x) cos(2πxy) dx, shape (len(y), NMAX); nodes grow with y."""
    y = np.atleast_1d(y)
    M = max(M_BASE := 160, int(8 * y.max()) + 40)
    xf, wf, xif = (x, w, xi) if M <= M_BASE else _nodes(M)
    out = np.empty((len(y), NMAX))
    for i in range(0, len(y), 4096):
        out[i:i + 4096] = (2 * np.cos(2 * np.pi * np.outer(y[i:i + 4096], xf)) * wf) @ xif
    return out

def eps(rho):
    """ε(ρ) for an array of ρ ≥ 1."""
    rho = np.atleast_1d(rho)
    out = np.zeros(len(rho))
    for i, r in enumerate(rho):
        if r <= 1:
            continue
        # η_n(ρv) has ~ρ periods on [1/ρ, 1]: split into panels
        P = max(1, int(np.ceil(4 * r)))
        edges = np.linspace(1 / r, 1, P + 1)
        qq, qqw = np.polynomial.legendre.leggauss(24)
        v = ((edges[:-1, None] + edges[1:, None]) / 2 + (edges[1:, None] - edges[:-1, None]) / 2 * qq).ravel()
        vw = ((edges[1:, None] - edges[:-1, None]) / 2 * qqw).ravel()
        e1, e2 = eta(v), eta(r * v)
        out[i] = np.sqrt(r) * ((e1 * e2 * vw[:, None]).sum(0) / (1 - lam ** 2)).sum()
    return out

if __name__ == "__main__":
    print("λ_n:", " ".join(f"{l:.7g}" for l in lam[:6]))
    e1 = eta(np.array([1.0]))[0]
    print("Σ λ² ξ(1)² =", (e1 ** 2).sum(), " (expect 2)")
    print("ε'(1+) = Σ η_n(1)²/(1−λ²) =", (e1 ** 2 / (1 - lam ** 2)).sum(), " (expect 22.9965)")
    h = 1e-5
    print("numerical ε'(1+):", eps(np.array([1 + h]))[0] / h)
    for r in [1.1, 1.5, 2, 3, 5, 10, 30]:
        print(f"ε({r}) = {eps(np.array([r]))[0]:.6f}")
