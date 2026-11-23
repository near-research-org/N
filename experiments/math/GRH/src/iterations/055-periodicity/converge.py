import time, mpmath as mp
from hiprec import lam_min, integer_system
for S in (1.6, 2.0):
    for J in (24, 32, 40, 48):
        t0 = time.time()
        lm = lam_min(S / 2, integer_system(S), J=J)
        print(f"S={S} J={J}: λ_min = {mp.nstr(lm, 6)}  ({time.time()-t0:.0f}s)", flush=True)
