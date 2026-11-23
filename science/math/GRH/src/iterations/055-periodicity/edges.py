"""Admissible sizes of a glyph: the interval of p around its true size on which the Weil
form stays positive, found by bisection, for growing windows."""
import numpy as np
from scipy.optimize import brentq
from weilform import lam_min, integer_system

def system_with(base, newsize, S):
    out = []
    for size, w in integer_system(S + 0.5):
        if abs(w - np.log(base)) < 1e-12:
            k = round(np.log(size) / np.log(base))
            out.append((newsize ** k, np.log(newsize)))
        else:
            out.append((size, w))
    return out

def edges(base, L, J):
    f = lambda d: lam_min(L, system_with(base, base * (1 + d), 2 * L), J=J)[0]
    lam0 = f(0.0)
    lo = brentq(f, -1e-3, 0.0, xtol=1e-12) if f(-1e-3) < 0 else None
    hi = brentq(f, 0.0, 1e-2, xtol=1e-12) if f(1e-2) < 0 else None
    return lam0, lo, hi

for base, L in [(2, 0.5), (2, np.log(3) / 2 - 1e-9), (2, 0.6), (3, 0.6), (2, 0.65), (3, 0.65)]:
    for J in (24, 32):
        lam0, lo, hi = edges(base, L, J)
        print(f"glyph {base}, S = {2*L:.4f}, J = {J}: λ_min = {lam0:.3e}, "
              f"admissible δ ∈ [{lo:+.3e}, {hi:+.3e}]  (width {hi - lo:.2e})")
