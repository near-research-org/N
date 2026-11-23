"""Does the semilocal Sonin density κ_S concentrate on the zeros of ζ as places are added?"""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys
d = np.load(sys.argv[1] if len(sys.argv) > 1 else "kappa2_X120.npz")
t = d["t"]
Z = np.array([14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719,
              43.327073, 48.005151, 49.773832, 52.970321, 56.446248, 59.347044, 60.831779,
              65.112544, 67.079811, 69.546402, 72.067158, 75.704691, 77.144840, 79.337375,
              82.910381, 84.735493, 87.425275, 88.809111, 92.491899, 94.651344, 95.870634,
              98.831194, 101.317851])
names = ["k", "k2", "k2_3", "k2_3_5", "k2_3_5_7"]
labels = ["{∞}", "{∞,2}", "{∞,2,3}", "{∞,2,3,5}", "{∞,2,3,5,7}"]
order = np.argsort(t)
t = t[order]
mid = (Z[:-1] + Z[1:]) / 2
print("mean κ at zeros vs at midpoints between consecutive zeros (t ≤ 102):")
for n, lab in zip(names, labels):
    k = d[n][order]
    kz = np.interp(Z, t, k)
    km = np.interp(mid, t, k)
    # counting function N_S(T) = (1/2π)∫_0^T κ
    Nc = np.concatenate([[0], np.cumsum(np.diff(t) * (k[1:] + k[:-1]) / 2)]) / (2 * np.pi)
    Ntrue = np.array([np.sum(Z < x) for x in t])
    sel = (t > 10) & (t < 100)
    print(f"  {lab:14s} κ(zeros) {kz.mean():6.3f}   κ(mid) {km.mean():6.3f}   ratio {kz.mean()/km.mean():5.2f}"
          f"   rms(N_S − N) on [10,100]: {np.sqrt(np.mean((Nc[sel] - Ntrue[sel] - 0.0) ** 2)):.3f}")
fig, ax = plt.subplots(2, 1, figsize=(11, 7), sharex=True)
for n, lab in zip(names, labels):
    k = d[n][order]
    ax[0].plot(t, k, lw=1, label=lab)
    Nc = np.concatenate([[0], np.cumsum(np.diff(t) * (k[1:] + k[:-1]) / 2)]) / (2 * np.pi)
    ax[1].plot(t, Nc, lw=1, label=lab)
ax[1].step(np.concatenate([[0], Z]), np.arange(len(Z) + 1), where="post", color="k", lw=1.2, label="N(T), zeros")
for z in Z:
    ax[0].axvline(z, color="0.8", lw=0.6, zorder=0)
ax[0].set_ylabel("Sonin density κ_S(t)")
ax[1].set_ylabel("(1/2π)∫κ_S  vs  N(T)")
ax[1].set_xlabel("t")
ax[0].set_xlim(0, 100)
ax[1].set_ylim(0, 31)
ax[0].legend(fontsize=8, ncol=5)
ax[1].legend(fontsize=8, ncol=3)
fig.tight_layout()
fig.savefig(sys.argv[2] if len(sys.argv) > 2 else "sonin_density.png", dpi=110)

# compare with the semilocal Weil symbol w_S = 2θ' − Σ_{p∈S} glyph terms (partial Euler product)
from scipy.special import psi
th2 = psi(0.25 + 0.5j * t).real - np.log(np.pi)
sets = [(), (2,), (2, 3), (2, 3, 5), (2, 3, 5, 7)]
print("\nsemilocal Weil symbol w_S (not positive) and the gap E_S = κ_S − w_S:")
for n, lab, g in zip(names, labels, sets):
    w = th2.copy()
    for p in g:
        w -= 2 * sum(np.log(p) * p ** (-k / 2) * np.cos(k * t * np.log(p)) for k in range(1, 80))
    k = d[n][order]
    sel = (t > 10) & (t < 100)
    wz, wm = np.interp(Z, t, w).mean(), np.interp(mid, t, w).mean()
    Nw = np.concatenate([[0], np.cumsum(np.diff(t) * (w[1:] + w[:-1]) / 2)]) / (2 * np.pi)
    Ntrue = np.array([np.sum(Z < x) for x in t])
    print(f"  {lab:14s} w(zeros) {wz:6.3f}  w(mid) {wm:6.3f}  ratio {wz/wm:5.2f}  min w {w[sel].min():7.3f}"
          f"  rms(N_w − N) {np.sqrt(np.mean((Nw[sel] - Ntrue[sel]) ** 2)):.3f}"
          f"  |  rms(κ−w) {np.sqrt(np.mean((k[sel] - w[sel]) ** 2)):.3f}  mean(κ−w) {np.mean(k[sel] - w[sel]):+.3f}")

print("\ncounting functions with the constant offset removed (tracks S(T) = N(T) − θ(T)/π − 1 fluctuations):")
for n, lab, g in zip(names, labels, sets):
    k = d[n][order]
    sel = (t > 10) & (t < 100)
    Nc = np.concatenate([[0], np.cumsum(np.diff(t) * (k[1:] + k[:-1]) / 2)]) / (2 * np.pi)
    Ntrue = np.array([np.sum(Z < x) for x in t])
    dev = Nc[sel] - Ntrue[sel]
    smooth = np.concatenate([[0], np.cumsum(np.diff(t) * (th2[1:] + th2[:-1]) / 2)]) / (2 * np.pi)
    S_T = Ntrue[sel] - smooth[sel]
    S_S = Nc[sel] - smooth[sel]
    corr = np.corrcoef(S_T, S_S)[0, 1]
    print(f"  {lab:14s} rms(N_S − N − mean) {np.sqrt(np.mean((dev - dev.mean()) ** 2)):.3f}"
          f"   corr(N_S − θ/π, N − θ/π) {corr:+.3f}")
