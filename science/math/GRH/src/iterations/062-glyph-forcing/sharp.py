"""Is the chain-alone threshold S*_0 converging to log 2 as the basis grows?"""
import numpy as np
from scipy.optimize import brentq
from forcing import lam
for k, (a, b) in ((0, (0.70, 0.83)), (1, (1.10, 1.16))):
    for J in (64, 80, 96):
        f = lambda S: lam(k, S, J)
        if f(a) < 0:
            print(f"W_{k} J={J}: already negative at S={a}", flush=True); continue
        Sstar = brentq(f, a, b, xtol=1e-6)
        print(f"W_{k} J={J}: S* = {Sstar:.5f}   (S* − log p = {Sstar - np.log([2, 3][k]):+.5f})", flush=True)
