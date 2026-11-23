"""Semilocal Sonin density with signed birth coefficients (shared by targetm.py and deficit.py)."""
import sys
from itertools import product
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor, cho_solve
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "063-semilocal"))
from projection_probe import compressed_shift, fourier_vectors  # noqa: E402

def density_signed(box, glyphs, signs):
    states = box["W"]
    logs = np.log(np.asarray(glyphs, dtype=float))
    rs = np.asarray(signs, dtype=float) * np.asarray(glyphs, dtype=float) ** -0.5
    G = np.prod(1 + rs**2) * np.eye(states.shape[1])
    for choices in product([-1, 0, 1], repeat=len(glyphs)):
        shift = np.dot(choices, logs)
        if shift <= 0:
            continue
        coefficient = np.prod([1 + r*r if j == 0 else -r for j, r in zip(choices, rs)])
        A = compressed_shift(box, states, shift)
        G += coefficient * (A + A.T)
    factor = cho_factor(G)
    def density(t):
        v = fourier_vectors(box, states, t)
        mult = np.prod(1 - rs[:, None] * np.exp(-1j * logs[:, None] * t), axis=0)
        return abs(mult)**2 * np.sum(v.conj() * cho_solve(factor, v), axis=0).real
    return density

