"""Does positivity force the glyph's weight too? First glyph: size q (words q, q², …), common
weight w. For each q the admissible w form an interval (λ_min is concave in w)."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from numpy.linalg import eigvalsh
from forcing import form

def parts(q, S, J=24):
    A, _, _ = form(S / 2, [], J=J)
    _, B, _ = form(S / 2, [(q ** j, 1.0) for j in range(1, 40) if j * np.log(q) < S], J=J)
    return A, B            # Q = A − w·B

def w_interval(q, S, J=24):
    A, B = parts(q, S, J)
    lam = lambda w: eigvalsh(A - w * B)[0]
    r = minimize_scalar(lambda w: -lam(w), bounds=(0, 3), method="bounded", options={"xatol": 1e-7})
    wbest, lbest = r.x, -r.fun
    if lbest <= 0: return None, wbest, lbest
    lo = brentq(lam, -1.0, wbest, xtol=1e-10) if lam(-1.0) < 0 else -1.0
    hi = brentq(lam, wbest, 5.0, xtol=1e-10) if lam(5.0) < 0 else 5.0
    return (lo, hi), wbest, lbest

if __name__ == "__main__":
    for S in (0.9, 1.0):
        print(f"S = {S}  (true glyph: q = 2, w = log 2 = {np.log(2):.6f})")
        for q in np.concatenate([np.linspace(1.3, np.exp(S) - 0.01, 25), [1.999, 2.0, 2.001, 2.005]]):
            iv, wb, lb = w_interval(q, S)
            tag = "  ← integers" if q == 2.0 else ""
            print(f"   q={q:.4f}: " + (f"w ∈ [{iv[0]:.6f}, {iv[1]:.6f}]  best w={wb:.5f} (λ={lb:.2e})" if iv
                  else f"no w works (best λ={lb:+.2e} at w={wb:.4f})") + tag, flush=True)
