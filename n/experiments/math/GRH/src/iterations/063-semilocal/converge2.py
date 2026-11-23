"""Sonin convergence, with exact shift overlaps (projection_probe.product_density).

For S = {∞}, {∞,2}, {∞,2,3}, {∞,2,3,5}, {∞,2,3,5,7}: the semilocal Sonin density κ_S,
the remainder R_S = Q − Son_S on {F(i/2) = F(0) = 0}, ‖E_S‖ on {F(i/2) = 0}, and whether κ_S
concentrates on the zeros of ζ. Box states: compression eigenvalues > 0.5 (this matches the
exact archimedean density 2θ' + ε̂ to ~5e−4; a 0.9999 cut drops genuine Sonin states)."""
import sys
import numpy as np
from scipy.special import psi
from boxsonin import sonin_box, eps_hat
from projection_probe import product_density
from sonin import basis, restrict, tgrid

X = float(sys.argv[1]) if len(sys.argv) > 1 else 120.0
N = int(sys.argv[2]) if len(sys.argv) > 2 else 600
SETS = [(), (2,), (2, 3), (2, 3, 5), (2, 3, 5, 7)]
box = sonin_box(X, N, nu=2400, npq=400, thresh=0.5)
t, wt = tgrid(250., 1000)
K = {}
for g in SETS:
    dens = product_density(box, g)
    K[g] = np.concatenate([dens(t[i:i + 400]) for i in range(0, len(t), 400)])
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
ex = th2 + eps_hat(t)
np.savez(f"kappa2_X{int(X)}.npz", t=t, wt=wt, ex=ex, **{"k" + "_".join(map(str, g)): K[g] for g in SETS})
print(f"X={X} N={N}: {box['W'].shape[1]} states; max|κ_∞ − exact| (t ≤ 125) = "
      f"{np.abs(K[()] - ex)[t < 125].max():.2e}; min κ = {min(K[g].min() for g in SETS):.2e}", flush=True)

for Ssup in [0.6, 0.75, 1.0, 1.4, 1.8]:
    L = Ssup / 2
    xs, ws, Phi = basis(L, 12, 768)
    F = (Phi * (L * ws)) @ np.cos(L * np.outer(xs, t))
    Fi = (Phi * (L * ws)) @ np.exp(-L * xs / 2)
    F0 = (Phi * (L * ws)).sum(1)
    tf = lambda wgt: (F * (wgt * wt)) @ F.T / np.pi
    glyph = np.zeros_like(t)
    for p in [2, 3, 5, 7, 11, 13]:
        k = 1
        while k * np.log(p) < Ssup:
            glyph += 2 * np.log(p) * p ** (-k / 2) * np.cos(k * t * np.log(p))
            k += 1
    Q = 2 * np.outer(Fi, Fi) + tf(th2 - glyph)
    print(f"support {Ssup}: Weil λ_min (ideal) = {np.linalg.eigvalsh(restrict(Q, [Fi, F0]))[0]:.3e}")
    for g in SETS:
        Son = tf(K[g])
        ev = np.linalg.eigvalsh(restrict(Q - Son, [Fi, F0]))
        Eop = np.linalg.eigvalsh(restrict(Son - Q, [Fi]))
        print(f"   S = {{∞{''.join(',' + str(p) for p in g)}}}:  R_S λ_min {ev[0]:+.3e}  #neg {np.sum(ev < -1e-6)}"
              f"   ‖E_S‖ {np.abs(Eop).max():.3e}", flush=True)
