"""Break ◆'s periodicity: resize the first glyph to p = 2(1+δ) (its words p, p², … move
together, Beurling-style) and measure positivity at support S = log 3."""
import sys
import numpy as np
from weilform import lam_min, integer_system

def system_with(p2):
    """Integer glyph words below S, but with glyph 2 resized to p2 (weights log p2)."""
    out = []
    for size, w in integer_system(3.0):
        if abs(w - np.log(2)) < 1e-12:      # a power of 2: 2^k ↦ p2^k
            k = round(np.log(size) / np.log(2))
            out.append((p2 ** k, np.log(p2)))
        else:
            out.append((size, w))
    return out

L = np.log(3) / 2 - 1e-9
print("convergence at S = log 3 (only ◆ enters):")
for J in (12, 16, 20, 24, 28, 32):
    print(f"  J={J}: λ_min = {lam_min(L, system_with(2.0), J=J)[0]:.4e}")
J = int(sys.argv[1]) if len(sys.argv) > 1 else 24
print(f"\nresize ◆ to 2(1+δ), J={J}:")
for d in [-1e-2, -3e-3, -1e-3, -3e-4, -1e-4, -3e-5, 0.0, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2]:
    lm = lam_min(L, system_with(2 * (1 + d)), J=J)[0]
    print(f"  δ = {d:+.0e}  p = {2*(1+d):.6f}  λ_min = {lm:+.4e}  {'POSITIVE' if lm > 0 else 'negative'}")
