import numpy as np
from damped import lam, window
from weilform import integer_system
print(f"{'a':>5} {'S':>4} {'J':>3} {'λ_min':>11}   ◆ window")
for a in (0.02, 0.05, 0.1, 0.25):
    for S in (1.0, 1.3, 1.6, 1.8, 2.0):
        for J in (16, 24):
            lm = lam(S / 2, integer_system(S), a, J)
            lo, hi = window(2, S / 2, a, J)
            f = lambda x: "none" if x is None else f"{x:+.3e}"
            print(f"{a:5.2f} {S:4.1f} {J:3d} {lm:11.3e}   [{f(lo)}, {f(hi)}]", flush=True)
