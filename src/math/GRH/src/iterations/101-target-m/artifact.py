"""Is the birth-2 deficit an artifact? (exploratory). Two checks at support 1.0 and log 3:
(1) accuracy of the box's archimedean Sonin density against the exact 2theta' + eps_hat, by band of t;
(2) the in-phase remainder's minimum as the basis grows (J = 8, 12, 16, 20)."""
import sys
from pathlib import Path
sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / '063-semilocal')]
import numpy as np
from scipy.special import psi
from scipy.linalg import null_space
from signed import density_signed
from boxsonin import sonin_box, eps_hat
from sonin import basis, tgrid

X = float(sys.argv[1]); N = int(sys.argv[2])
box = sonin_box(X, N, nu=2400, npq=400, thresh=0.5)
t, wt = tgrid(250., 1000)
k_inf = np.concatenate([density_signed(box, (), ())(t[i:i + 400]) for i in range(0, len(t), 400)])
k_2 = np.concatenate([density_signed(box, (2,), (1,))(t[i:i + 400]) for i in range(0, len(t), 400)])
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
exact = th2 + eps_hat(t)
for a, b in [(0, 30), (30, 60), (60, 125), (125, 190), (190, 250)]:
    m = (t >= a) & (t < b)
    print(f"X={X}: |kappa_inf - exact| on [{a},{b}): max {np.abs(k_inf - exact)[m].max():.2e}, "
          f"mean signed {np.mean((k_inf - exact)[m]):+.2e}", flush=True)
for Ssup in [1.0, float(np.log(3))]:
    L = Ssup / 2
    row = f"support {Ssup:.4f}:"
    for J in [8, 12, 16, 20]:
        xs, ws, Phi = basis(L, J, 768)
        Wm = Phi * (L * ws)
        F = Wm @ np.cos(L * np.outer(xs, t))
        Fi = Wm @ np.exp(-L * xs / 2); F0 = Wm.sum(1)
        glyph = 2 * np.log(2) * 2 ** -0.5 * np.cos(t * np.log(2))
        R = 2 * np.outer(Fi, Fi) + (F * ((th2 - glyph - k_2) * wt)) @ F.T / np.pi
        B = null_space(np.array([Fi, F0]))
        ev = np.linalg.eigvalsh(B.T @ R @ B)
        Rx = 2 * np.outer(Fi, Fi) + (F * ((th2 - glyph - (k_2 - k_inf + exact)) * wt)) @ F.T / np.pi
        evx = np.linalg.eigvalsh(B.T @ Rx @ B)
        row += f"  J={J}: {ev[0]:+.4e} (exact arch part: {evx[0]:+.4e})"
    print(row, flush=True)
