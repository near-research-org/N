"""Both parity sectors of Weil's form at the first birth (exploratory numerics, accurate quadrature of 103).

Even sector: A = B, the home/mirror term is +2A^2.  Odd sector: A = -B, it is -2A^2.
Reduction theorem (README): even:  Q >= 0  <=>  M_e has at most one negative eigenvalue and
1 + 2 a^T M_e^{-1} a <= 0;   odd:  Q >= 0  <=>  M_o >= 0 and 2 a^T M_o^{-1} a <= 1."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "103-certify"))
import numpy as np
from accurate import matrices, Cinf

for L2 in [2.27, 2.6, 3.0]:
    a = np.log(L2) / 2
    for K, ns, nts in [(64, 800, (240, 1/48)), (96, 2000, (600, 1/120))]:
        G, J, Km, T, A, B = matrices(a, K, ns=ns, nts=nts)
        M = J + Km - Cinf * G - np.sqrt(2) * np.log(2) * T
        ev_idx = [k for k in range(K) if k % 2 == 0]; od_idx = [k for k in range(K) if k % 2 == 1]
        Me = M[np.ix_(ev_idx, ev_idx)]; ae = A[ev_idx]
        Mo = M[np.ix_(od_idx, od_idx)]; ao = A[od_idx]
        e_e = np.linalg.eigvalsh(Me); e_o = np.linalg.eigvalsh(Mo)
        sec_e = 1 + 2 * ae @ np.linalg.solve(Me, ae)
        sec_o = 2 * ao @ np.linalg.solve(Mo, ao)
        q_e = np.linalg.eigvalsh(Me + 2 * np.outer(ae, ae))[0]
        q_o = np.linalg.eigvalsh(Mo - 2 * np.outer(ao, ao))[0]
        print(f"L^2 {L2}: K={K}  EVEN: M lowest two {e_e[0]:+.6f} {e_e[1]:+.4e}; 1+2aM^-1a {sec_e:+.4e}; Q min {q_e:+.4e}"
              f"  |  ODD: M lowest {e_o[0]:+.4e}; 2aM^-1a {sec_o:.10f}; Q min {q_o:+.4e}", flush=True)
