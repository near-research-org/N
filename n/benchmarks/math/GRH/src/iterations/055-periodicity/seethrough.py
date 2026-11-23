"""Break composition on the see-through word ◆◆: keep ◆ = 2, move only the word 4 to
4(1+δ) (its weight log 2 unchanged). Compare with moving ◆ (which moves 4 as 2²)."""
import numpy as np
from scipy.optimize import brentq
from weilform import lam_min, integer_system

def sys_move4(d, S):
    return [((4 * (1 + d)) if abs(s - 4) < 1e-9 else s, w) for s, w in integer_system(S + 0.5)]

def sys_move2(d, S):
    out = []
    for s, w in integer_system(S + 0.5):
        if abs(w - np.log(2)) < 1e-12:
            k = round(np.log(s) / np.log(2)); out.append(((2 * (1 + d)) ** k, np.log(2 * (1 + d))))
        else:
            out.append((s, w))
    return out

def drop4(S):
    return [(s, w) for s, w in integer_system(S + 0.5) if abs(s - 4) > 1e-9]

J = 32
for L in (0.70, 0.72):
    S = 2 * L
    f4 = lambda d: lam_min(L, sys_move4(d, S), J=J)[0]
    f2 = lambda d: lam_min(L, sys_move2(d, S), J=J)[0]
    lam0 = f4(0.0)
    e4 = (brentq(f4, -1e-2, 0, xtol=1e-14) if f4(-1e-2) < 0 else None,
          brentq(f4, 0, 0.3, xtol=1e-14) if f4(0.3) < 0 else None)
    e2 = (brentq(f2, -1e-3, 0, xtol=1e-14) if f2(-1e-3) < 0 else None,
          brentq(f2, 0, 1e-3, xtol=1e-14) if f2(1e-3) < 0 else None)
    print(f"S = {S:.2f} (words {[int(s) for s, _ in integer_system(S)]}): λ_min = {lam0:.3e}")
    fmt = lambda x: "none in range" if x is None else f"{x:+.3e}"
    print(f"   move ◆ (and ◆◆ with it): admissible δ ∈ [{fmt(e2[0])}, {fmt(e2[1])}]")
    print(f"   move only ◆◆ = 4:        admissible δ ∈ [{fmt(e4[0])}, {fmt(e4[1])}]")
    print(f"   drop the ◆◆ term:        λ_min = {lam_min(L, drop4(S), J=J)[0]:+.3e}")
