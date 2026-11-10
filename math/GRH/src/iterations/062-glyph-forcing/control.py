import numpy as np
from numpy.linalg import eigvalsh
from forcing import form, integer_system, lam
for S in (0.80, 0.85, 1.0, 1.1):
    row = []
    for J in (48, 96):
        A, P, _ = form(S / 2, integer_system(S), J=J)
        row.append(eigvalsh(A - P)[0])
    print(f"full Weil S={S}: λ_min J=48 {row[0]:+.4e}   J=96 {row[1]:+.4e}   | W_0 J=96 {lam(0, S, 96):+.4e}", flush=True)
