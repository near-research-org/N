"""t-aspect check: psi(n) = n^(-it), t on a grid of [T, 2T] with spacing h, lengths N1 = T^r*, N2 = T^m*.
Same statistics as joint.py/analyze.py: mixed moment ratios, tail joint/independence, worst-split thresholds.
Usage: python taspect.py T [h]"""
import sys, numpy as np
from joint import mobius, RSTAR, MSTAR, DELTA

T = float(sys.argv[1]); h = float(sys.argv[2]) if len(sys.argv) > 2 else 0.5
N1, N2 = int(round(T ** RSTAR)), int(round(T ** MSTAR))
mu, _ = mobius(2 * N1 + 2)
ts = np.arange(T, 2 * T, h)

def poly(coef, N):
    n = np.arange(N + 1, 2 * N + 1); c = coef[n].astype(float); keep = c != 0
    n, c, ln = n[keep], c[keep], np.log(n[keep])
    out = np.empty(len(ts), dtype=complex)
    for i in range(0, len(ts), 2000):
        out[i:i + 2000] = np.exp(-1j * np.outer(ts[i:i + 2000], ln)) @ c
    return out / np.sqrt(N)

a = np.abs(poly(mu, N1)) ** 2
b = np.abs(poly(np.ones(2 * N2 + 2), N2)) ** 2
lam = None
print(f"T={T:g}, grid spacing {h} ({len(ts)} points), N1={N1}, N2={N2}, N1*N2/T = {N1*N2/T:.2f}")
for k in (1, 2, 3):
    print(f"  E|M|^2k|S|^2k/(E|M|^2k E|S|^2k), k={k}: {(a**k*b**k).mean()/((a**k).mean()*(b**k).mean()):.3f}")
print(f"  E|M|^2={a.mean():.4f} E|S|^2={b.mean():.4f} E|S|^4={(b*b).mean():.3f}")
Nf = len(a)
for p in [0.1, 0.03, 0.01, 0.003, 0.001]:
    A, B = a >= np.quantile(a, 1 - p), b >= np.quantile(b, 1 - p)
    print(f"  p={p:g}: joint {(A&B).sum()} / indep {A.sum()*B.sum()/Nf:.3g} = {(A&B).sum()/(A.sum()*B.sum()/Nf):.2f}")
V1, V2 = N1 ** DELTA, N2 ** DELTA
print(f"  worst-split thresholds V1={V1:.1f}, V2={V2:.2f}: #M={np.sum(a>=V1)}, #S={np.sum(b>=V2)}, joint={np.sum((a>=V1)&(b>=V2))}"
      f"; max|M|^2={a.max():.2f}, max|M|^2 on S-large set={a[b>=V2].max() if np.any(b>=V2) else float('nan'):.2f}")
