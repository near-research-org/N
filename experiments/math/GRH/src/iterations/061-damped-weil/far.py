import numpy as np
from damped import lam, window
from weilform import integer_system
z = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832]
for a in (0.1,):
    pred = 4 * a * (0.0230957 - sum(1/g**2 - 1/(a*a+g*g) for g in z))   # 4a Σ 1/(a²+γ²), first terms corrected
    print(f"a={a}: RH prediction λ_min → {pred:.4e}")
    for S in (2.5, 3.0, 3.5):
        for J in (24, 32):
            lm = lam(S / 2, integer_system(S), a, J); lo, hi = window(2, S / 2, a, J)
            print(f"{a:5.2f} {S:4.1f} {J:3d} {lm:11.4e}   [{lo:+.3e}, {hi:+.3e}]", flush=True)
