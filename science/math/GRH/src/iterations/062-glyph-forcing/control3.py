import numpy as np
from numpy.linalg import eigvalsh
from scipy.optimize import brentq
from forcing import form, system_k
def lamk(k, S, J, nx):
    A, P, _ = form(S / 2, system_k(k, S), J=J, T=3 * 400 / (S / 2), nx=nx)
    return eigvalsh(A - P)[0]
for k, (a, b), Js in ((0, (0.70, 0.85), (80,)), (1, (1.10, 1.17), (48, 64, 80))):
    for J in Js:
        Ss = brentq(lambda S: lamk(k, S, J, 2048), a, b, xtol=1e-5)
        print(f"W_{k} J={J} (T×3, nx=2048): S* = {Ss:.5f}  (S* − log {[2,3][k]} = {Ss - np.log([2,3][k]):+.5f}, λ = {np.exp(Ss/2):.4f})", flush=True)
