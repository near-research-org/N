"""Weight forcing for the second glyph: base = chain + ◆ (true weights), new glyph of size q
with free weight w on all its powers."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from numpy.linalg import eigvalsh
from forcing import form, system_k

def w_interval(q, S, J=32):
    A, P2, _ = form(S / 2, system_k(1, S), J=J)
    _, B, _ = form(S / 2, [(q ** j, 1.0) for j in range(1, 40) if j * np.log(q) < S], J=J)
    lam = lambda w: eigvalsh(A - P2 - w * B)[0]
    r = minimize_scalar(lambda w: -lam(w), bounds=(0, 3), method="bounded", options={"xatol": 1e-8})
    if -r.fun <= 0: return None, r.x, -r.fun
    lo = brentq(lam, -1.0, r.x, xtol=1e-11) if lam(-1.0) < 0 else -1.0
    hi = brentq(lam, r.x, 5.0, xtol=1e-11) if lam(5.0) < 0 else 5.0
    return (lo, hi), r.x, -r.fun

for S in (1.2, 1.25):
    print(f"S = {S}  (true: q = 3, w = log 3 = {np.log(3):.6f})")
    for q in [2.5, 2.8, 2.95, 2.99, 3.0, 3.01, 3.05, 3.2]:
        if np.log(q) >= S: continue
        iv, wb, lb = w_interval(q, S)
        print(f"   q={q:.3f}: " + (f"w ∈ [{iv[0]:.6f}, {iv[1]:.6f}]" if iv else f"no w works (best λ={lb:+.2e})"), flush=True)
