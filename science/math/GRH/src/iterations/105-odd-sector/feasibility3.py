"""Can the lower form reach (ii)? Q_e >= Q_T,e = M_T,e + 2 a a^T, so (ii) would follow from 1 + 2<a, M_T,e^{-1} a> <= 0."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from feasibility2 import block
for T in [100, 400, 1600, 3200]:
    N = int(1.6 * np.log(3) / 2 * T) + 40
    cT, Me, Ae = block(T, N, 0)
    print(f"T = {T:5d}: 1 + 2<a, M_T^-1 a> = {1 + 2 * Ae @ np.linalg.solve(Me, Ae):+.4e}  (needs <= 0; unrestricted value -4.25e-8)", flush=True)
