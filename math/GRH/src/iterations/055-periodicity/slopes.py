"""Hellmann–Feynman view of rigidity: dλ_min/dδ when one glyph is resized, at the integers.
Positive slope = shrinking that glyph lowers the positivity margin first."""
import mpmath as mp
from hiprec import lam_min, integer_system
from hiscan import system_resized

J = 32
h = mp.mpf("1e-40")
for S in (1.2, 1.4, 1.6, 1.8, 2.0):
    L = mp.mpf(S) / 2
    lam0 = lam_min(L, integer_system(S), J=J)
    row = []
    for base in (2, 3, 5, 7):
        if mp.log(base) >= S: continue
        up = lam_min(L, system_resized(S, base, h), J=J)
        dn = lam_min(L, system_resized(S, base, -h), J=J)
        d = (up - dn) / (2 * h)
        row.append(f"glyph {base}: dλ/dδ = {mp.nstr(d, 3):>10}  (edge ≈ {mp.nstr(-lam0/d, 2)})")
    print(f"S={S}: λ_min = {mp.nstr(lam0, 3)}", flush=True)
    for r in row: print("   " + r, flush=True)
