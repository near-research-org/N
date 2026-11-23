import numpy as np
from numpy.linalg import eigvalsh
from scipy.optimize import brentq
from forcing import form, integer_system, system_k
def lamk(k, S, J, T, nx):
    A, P, _ = form(S / 2, system_k(k, S), J=J, T=T, nx=nx)
    return eigvalsh(A - P)[0]
for J, Tm, nx in ((48, 1, 768), (48, 3, 1536), (64, 1, 768), (64, 3, 1536)):
    S = 0.8; L = S / 2; T = Tm * 400 / L
    A, P, _ = form(L, integer_system(S), J=J, T=T, nx=nx)
    full = eigvalsh(A - P)[0]
    Ss = brentq(lambda S: lamk(0, S, J, Tm * 400 / (S / 2), nx), 0.70, 0.85, xtol=1e-5)
    print(f"J={J} T×{Tm} nx={nx}: full Weil λ_min(S=0.8) = {full:+.3e}   S*_0 = {Ss:.5f}", flush=True)
