"""Structure of positivity at the first birth (exploratory): even sector, where A = B, so the home and
mirror term is the rank-one 2 A(h)^2. The rest, M = J + K - C_inf - sqrt2 log2 tau, couples distinct
points only with negative weights (jumps, killing, the birth's jump), so its lowest state is positive
(Perron-Frobenius). Weil positivity <=> (i) M >= 0 off its lowest state, and (ii) the rank-one home term
pays the lowest state's deficit: 2 A^T M^{-1} A <= -1 when M has one negative eigenvalue."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from numpy.polynomial import legendre as Lg
from jump import forms, Cinf

K = 32
for L2 in [2.0, 2.27, 2.4, 2.6, 2.8, 3.0]:
    a = np.log(L2) / 2
    J, Km, G, A, B, T = forms(a, K)
    idx = [k for k in range(K) if k % 2 == 0]
    for name, birth in [("with birth 2", 1.0), ("space only  ", 0.0)]:
        M = (J + Km - Cinf * G - birth * np.sqrt(2) * np.log(2) * T)[np.ix_(idx, idx)]
        a_vec = A[idx]
        ev, V = np.linalg.eigh(M)
        # lowest state on a grid: is it positive?
        u = np.linspace(-a, a, 401)
        Pk = np.array([Lg.legval(u / a, np.eye(K)[k]) * np.sqrt((2 * k + 1) / (2 * a)) for k in idx])
        h0 = V[:, 0] @ Pk; h0 *= np.sign(h0[200])
        secular = 2 * a_vec @ np.linalg.solve(M, a_vec)
        full = np.linalg.eigvalsh(M + 2 * np.outer(a_vec, a_vec))[0]
        print(f"L^2 {L2:4.2f} {name}: M eigenvalues {ev[0]:+.4e}, {ev[1]:+.4e}; lowest state positive: "
              f"{bool((h0 > 0).all())} (min/max {h0.min() / h0.max():+.3f}); 2 a M^-1 a = {secular:+.6f}; "
              f"full min {full:+.3e}", flush=True)
