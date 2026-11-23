"""Admissible resizing windows of single glyphs at large supports, 96-digit arithmetic."""
import sys, time, mpmath as mp
from hiprec import lam_min, integer_system

def system_resized(S, base, d, only_word=None):
    out = []
    for size, w in integer_system(S + 0.6):
        if only_word is not None:
            out.append(((only_word * (1 + d)) if size == only_word else size, w)); continue
        k = 0; q = size
        while q % base == 0: q //= base; k += 1
        if q == 1 and k > 0:                       # a power of the glyph
            newb = base * (1 + d)
            out.append((newb ** k, mp.log(newb)))
        else:
            out.append((size, w))
    return out

def edge(f, a, b, iters=60):
    fa, fb = f(a), f(b)
    if fa * fb > 0: return None
    for _ in range(iters):
        m = (a + b) / 2; fm = f(m)
        if fa * fm <= 0: b, fb = m, fm
        else: a, fa = m, fm
    return (a + b) / 2

J = int(sys.argv[1]) if len(sys.argv) > 1 else 40
for S in (1.6, 1.8, 2.0):
    lam0 = lam_min(mp.mpf(S) / 2, integer_system(S), J=J)
    print(f"S={S}: λ_min = {mp.nstr(lam0, 4)}  glyph words {[int(s) for s, _ in integer_system(S)]}", flush=True)
    for base in (2, 3, 5):
        if mp.log(base) >= S: continue
        f = lambda d: lam_min(mp.mpf(S) / 2, system_resized(S, base, d), J=J)
        lo = edge(f, mp.mpf(-1e-3), mp.mpf(0)); hi = edge(f, mp.mpf(0), mp.mpf(1e-2))
        print(f"   resize glyph {base}: δ ∈ [{mp.nstr(lo, 3)}, {mp.nstr(hi, 3)}]", flush=True)
    if mp.log(4) < S:
        f = lambda d: lam_min(mp.mpf(S) / 2, system_resized(S, 2, d, only_word=4), J=J)
        lo = edge(f, mp.mpf(-1e-2), mp.mpf(0)); hi = edge(f, mp.mpf(0), mp.mpf(0.3))
        print(f"   move only ◆◆=4: δ ∈ [{mp.nstr(lo, 3)}, {mp.nstr(hi, 3)}]", flush=True)
