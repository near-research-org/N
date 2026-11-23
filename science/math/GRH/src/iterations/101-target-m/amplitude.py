"""Amplitude of the birth's modulation (exploratory): the cos(t log 2) component of
kappa_{inf,2} - kappa_inf, band by band, against Weil's fixed birth amplitude 2 log 2 / sqrt 2."""
import sys
from pathlib import Path
sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[1] / '063-semilocal')]
import numpy as np
from scipy.special import psi
from signed import density_signed
from boxsonin import sonin_box
from sonin import tgrid

box = sonin_box(120., 600, nu=2400, npq=400, thresh=0.5)
t, wt = tgrid(250., 1000)
k0 = np.concatenate([density_signed(box, (), ())(t[i:i + 400]) for i in range(0, len(t), 400)])
k2 = np.concatenate([density_signed(box, (2,), (1,))(t[i:i + 400]) for i in range(0, len(t), 400)])
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
weil = 2 * np.log(2) / np.sqrt(2)
print(f"Weil's birth amplitude: {weil:.4f} at every rhythm")
for a, b in [(10, 30), (30, 60), (60, 100), (100, 140), (140, 180)]:
    m = (t >= a) & (t < b)
    A = np.vstack([np.ones(m.sum()), np.cos(t[m] * np.log(2)), np.sin(t[m] * np.log(2))]).T
    c, *_ = np.linalg.lstsq(A * np.sqrt(wt[m])[:, None], (k2 - k0)[m] * np.sqrt(wt[m]), rcond=None)
    print(f"t in [{a},{b}): Sonin birth modulation amplitude {abs(c[1]):.4f} (cos {c[1]:+.4f}), "
          f"mean shift {c[0]:+.4f}; mean density 2theta' {np.mean(th2[m]):.3f}")
