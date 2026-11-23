import numpy as np
from scipy.optimize import brentq
from force_scan import lam_with
for k, S, p in ((0, 0.9, 2), (0, 1.0, 2), (1, 1.2, 3), (1, 1.25, 3)):
    f = lambda q: lam_with(k, q, S)
    vals = {q: f(q) for q in (p - 1e-3, p, p + 1e-3)}
    print(f"W_{k}+q, S={S}: " + "  ".join(f"λ(q={q:.4f})={v:+.2e}" for q, v in vals.items()))
    if f(p) > 0:
        lo = brentq(f, p - 0.05, p, xtol=1e-9) if f(p - 0.05) < 0 else None
        hi = brentq(f, p, p + 0.05, xtol=1e-9) if f(p + 0.05) < 0 else None
        print(f"   admissible window: q ∈ [{lo:.6f}, {hi:.6f}]  (relative [{lo/p-1:+.2e}, {hi/p-1:+.2e}])", flush=True)
