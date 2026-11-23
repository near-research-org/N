"""Where is the missing ~0.013 at the birth 2? (exploratory, finite box; not a proof)

For support S in (0.9, 1.0, log 3): the bottom eigenvector of Q - Son_{inf,2} (in-phase, 063) on
{F(i/2) = F(0) = 0}; its energy split by rhythm band; and whether one more vanishing condition
(Weil's criterion allows finitely many, Connes-Consani Prop. C.1) closes the gap."""
import sys
from pathlib import Path
sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / '063-semilocal')]
import numpy as np
from scipy.special import psi
from scipy.linalg import null_space
from signed import density_signed
from boxsonin import sonin_box
from sonin import basis, tgrid

X = float(sys.argv[1]); N = int(sys.argv[2])
box = sonin_box(X, N, nu=2400, npq=400, thresh=0.5)
t, wt = tgrid(250., 1000)
d = density_signed(box, (2,), (1,))
kap = np.concatenate([d(t[i:i + 400]) for i in range(0, len(t), 400)])
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
bands = [0, 2, 4, 6, 8, 10.5, 15, 30, 250]

def restricted_min(Q, cons):
    B = null_space(np.array(cons))
    ev, V = np.linalg.eigh(B.T @ Q @ B)
    return ev[0], B @ V[:, 0]

for Ssup in [0.9, 1.0, float(np.log(3))]:
    L = Ssup / 2
    xs, ws, Phi = basis(L, 12, 768)
    Wm = Phi * (L * ws)
    F = Wm @ np.cos(L * np.outer(xs, t))
    Fi = Wm @ np.exp(-L * xs / 2); F0 = Wm.sum(1)
    glyph = 2 * np.log(2) * 2 ** -0.5 * np.cos(t * np.log(2))
    integrand = th2 - glyph - kap
    R = 2 * np.outer(Fi, Fi) + (F * (integrand * wt)) @ F.T / np.pi
    e, v = restricted_min(R, [Fi, F0])
    H = v @ F
    contrib = (H**2 * integrand * wt) / np.pi
    parts = [contrib[(t >= a) & (t < b)].sum() for a, b in zip(bands[:-1], bands[1:])]
    print(f"support {Ssup:.4f}: min {e:+.4e}; energy by rhythm band "
          + " ".join(f"[{a},{b}):{p:+.4f}" for a, b, p in zip(bands[:-1], bands[1:], parts)), flush=True)
    peak = t[np.argmax(H**2 * wt)]
    print(f"   |H|^2 peaks at t = {peak:.2f};  sign of integrand there: {np.sign(np.interp(peak, t, integrand)):+.0f}")
    for name, tc in [("ring point 2pi/log2", 2*np.pi/np.log(2)), ("t = 3.31", 3.31), ("t = 5", 5.0), ("t = 7", 7.0),
                     ("peak", peak)]:
        Fc = Wm @ np.cos(L * xs * tc)
        e2, _ = restricted_min(R, [Fi, F0, Fc])
        print(f"   + vanishing at {name:<20} (t = {tc:6.3f}): min {e2:+.4e}")
