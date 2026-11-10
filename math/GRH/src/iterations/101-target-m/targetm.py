"""Test of 084's Target M (exploratory, finite box; not a proof).

Target M: E'(f) = Q(f) - Son'(f) >= 0 for support <= log 3, on {F(i/2) = F(0) = 0}, where Son' is the
semilocal Sonin trace with the birth 2 read once (084 Lemma 3): its factor 1 - 2^(-1/2) theta(2)
(in-phase points) becomes 1 + 2^(-1/2) theta(2) (anti-phase points). Same box, grid and form as
063/converge2.py; the only change is the sign of the birth's coefficient."""
import sys
from itertools import product
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.special import psi
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "063-semilocal"))
from boxsonin import sonin_box, eps_hat
from projection_probe import compressed_shift, fourier_vectors
from sonin import basis, restrict, tgrid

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

X = float(sys.argv[1]); N = int(sys.argv[2])
box = sonin_box(X, N, nu=2400, npq=400, thresh=0.5)
t, wt = tgrid(250., 1000)
CASES = {"inf": ((), ()), "inf,2 (in-phase, 063)": ((2,), (1,)), "inf,2' (Target M)": ((2,), (-1,))}
K = {}
for name, (g, s) in CASES.items():
    d = density_signed(box, g, s)
    K[name] = np.concatenate([d(t[i:i + 400]) for i in range(0, len(t), 400)])
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
print(f"X={X} N={N}: {box['W'].shape[1]} states", flush=True)
for Ssup in [0.6, 0.75, 0.9, 1.0, float(np.log(3))]:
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
            glyph += 2 * np.log(p) * p ** (-k / 2) * np.cos(k * t * np.log(p)); k += 1
    Q = 2 * np.outer(Fi, Fi) + tf(th2 - glyph)
    line = f"support {Ssup:.4f}: Weil min {np.linalg.eigvalsh(restrict(Q, [Fi, F0]))[0]:+.4e}"
    for name in CASES:
        ev = np.linalg.eigvalsh(restrict(Q - tf(K[name]), [Fi, F0]))
        line += f" | {name}: {ev[0]:+.4e}"
    print(line, flush=True)
