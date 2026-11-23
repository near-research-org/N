import numpy as np
from scipy.optimize import brentq
from forcing import lam, PR
for k, (a, b) in ((0, (0.70, 0.85)), (1, (1.10, 1.17))):
    for J in (40, 48):
        Sstar = brentq(lambda S: lam(k, S, J), a, b, xtol=1e-6)
        print(f"W_{k} J={J}: S* = {Sstar:.5f}  λ = e^(S*/2) = {np.exp(Sstar/2):.5f}  (S* − log {PR[k]} = {Sstar-np.log(PR[k]):+.5f})", flush=True)
