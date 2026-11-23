"""050/freq — analysis of the frequency runs (output of ./freq).

Decomposition (exact, N > 1):
    N m(N) - 1 = M(N)/2 + F + L,      L = sum_{sqrt N < d <= N} mu(d) psi*(N/d)
    L = sum_j BAND_j + (tail above 2^JB)
    BAND_j = -sum_{U<d<=N} mu(d) sum_{2^j <= h < 2^{j+1}} sin(2 pi h N/d)/(pi h)
Regions in the (h, d) plane:
    I(c)   : h <= c d^2/N            (phase hN/d moves < c turns per unit d: no Poisson dual)
    R(th)  : h <= d^(3-2 th)/(2 pi N) (height T = 2 pi h N/d below d^{2(1-th)})
Run: uv run -q --with numpy python -B analyze.py run1.txt [run2.txt ...]
"""
import sys
import numpy as np

CUTS = ["I(1/4)", "I(1)", "I(4)", "R(7/8)", "R(3/4)", "R(1/2)"]


def parse(fn):
    out = []
    lines = open(fn).read().split("\n")
    i = 0
    while i < len(lines):
        if not lines[i].startswith("N "):
            i += 1
            continue
        t = lines[i].split()
        rec = dict(N=int(t[1]), U=int(t[3]), M=int(t[5]), Nm=float(t[7]), F=float(t[9]), L=float(t[11]),
                   check=float(t[13]))
        rec["hard"] = np.array([float(x) for x in lines[i + 1].split()[1:]])
        rec["sm"] = np.array([float(x) for x in lines[i + 2].split()[1:]])
        rec["os"] = np.array([float(x) for x in lines[i + 3].split()[1:]])
        rec["band"] = np.array([float(x) for x in lines[i + 4].split()[1:]])
        out.append(rec)
        i += 5
    return out


def main():
    recs = []
    for fn in sys.argv[1:]:
        recs += parse(fn)
    recs.sort(key=lambda r: r["N"])
    Ns = np.array([r["N"] for r in recs], float)
    print(f"{len(recs)} cutoffs, N in [{Ns.min():.2e}, {Ns.max():.2e}]; max |exact check| = "
          f"{max(abs(r['check']) for r in recs):.1e}")
    T = np.array([r["Nm"] - 1 for r in recs])
    half = np.array([r["M"] / 2 for r in recs])
    F = np.array([r["F"] for r in recs])
    L = np.array([r["L"] for r in recs])
    sq = np.sqrt(Ns)
    q4 = Ns**0.25

    def fit(y, sel=None):  # exponent of rms growth: fit log|y| ~ a log N on running rms in windows
        sel = np.ones(len(Ns), bool) if sel is None else sel
        x, v = np.log(Ns[sel]), y[sel]
        # rms in 4 log-windows
        edges = np.linspace(x.min(), x.max() + 1e-9, 5)
        px, py = [], []
        for a, b in zip(edges[:-1], edges[1:]):
            m = (x >= a) & (x < b)
            if m.sum() >= 3:
                px.append(x[m].mean())
                py.append(np.log(np.sqrt((v[m] ** 2).mean())))
        return np.polyfit(px, py, 1)[0] if len(px) >= 2 else np.nan

    print("\n== 1. pieces of N m(N) - 1, rms / N^(1/2) and growth exponent")
    rows = [("N m(N) - 1", T), ("M(N)/2  (frequency 0)", half), ("F  (d <= sqrt N)", F), ("L  (d > sqrt N)", L)]
    for name, y in rows:
        print(f"   {name:26s} rms/sqrtN = {np.sqrt(((y/sq)**2).mean()):.4f}   exponent {fit(y):.3f}")
    print("   corr(L, N m - 1) =", round(np.corrcoef(L, T)[0, 1], 4), "  corr(M/2, N m - 1) =",
          round(np.corrcoef(half, T)[0, 1], 4))

    hard = np.array([r["hard"] for r in recs])
    print("\n== 2. regions in the (h, d) plane: content on each side, rms / N^(1/4) and exponent")
    print("      (the complement of a region = L - region; its rms is compared with N^(1/4))")
    for k, name in enumerate(CUTS):
        if hard.shape[1] <= k:
            continue
        inside, outside = hard[:, k], L - hard[:, k]
        print(f"   {name:7s}: inside rms/sqrtN = {np.sqrt(((inside/sq)**2).mean()):.4f} (exp {fit(inside):.3f}),"
              f"  outside rms/N^(1/4) = {np.sqrt(((outside/q4)**2).mean()):.3f} (exp {fit(outside):.3f}),"
              f"  share of L = {np.dot(inside, L)/np.dot(L, L):.4f}")

    Hmin = min(len(r["sm"]) for r in recs)
    sm = np.array([r["sm"][:Hmin] for r in recs])
    os_ = np.array([r["os"][:Hmin] for r in recs])
    H = sm.shape[1]
    print(f"\n== 3. single frequencies h = 1..{H} on the long range: smooth side (d >= sqrt(hN)) vs oscillating side")
    print("    h   rms(smooth)/sqrtN  rms(osc)/N^(1/4)  share of L (regression)  corr with L")
    for h in [1, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32, 48, 64]:
        if h > H:
            continue
        s, o = sm[:, h - 1], os_[:, h - 1]
        tot = s + o
        print(f"   {h:3d}  {np.sqrt(((s/sq)**2).mean()):10.4f}  {np.sqrt(((o/q4)**2).mean()):14.4f}"
              f"  {np.dot(tot, L)/np.dot(L, L):16.4f}  {np.corrcoef(tot, L)[0,1]:12.3f}")
    allsm, allos = sm.sum(1), os_.sum(1)
    print(f"   sum h<=H: smooth rms/sqrtN = {np.sqrt(((allsm/sq)**2).mean()):.4f}, osc rms/N^(1/4) = "
          f"{np.sqrt(((allos/q4)**2).mean()):.4f} (exp {fit(allos):.3f})")
    tri = np.abs(sm + os_).sum(1)
    print(f"   triangle loss: rms(sum_h |W_h|) / rms(L) (h <= H) = {np.sqrt((tri**2).mean()/(L**2).mean()):.2f}")

    band = [r["band"] for r in recs]
    if all(len(b) for b in band):
        B = np.array(band)
        J = B.shape[1]
        print(f"\n== 4. dyadic bands [2^j, 2^(j+1)) on the long range (N >= 1e8 subset)")
        sel = Ns >= 1e8
        tail = L - B.sum(1)
        print(f"   tail above 2^{J}: max |tail| = {np.abs(tail).max():.2e}")
        print("    j   band       rms/sqrtN   share of L   corr with L   rms * 2^(j/2)/sqrtN")
        cum = np.zeros(sel.sum())
        for j in range(J):
            y = B[sel, j]
            cum += y
            r = np.sqrt(((y / sq[sel]) ** 2).mean())
            if j < 24 or abs(r) > 1e-4:
                print(f"   {j:2d}  [{2**j}, {2**(j+1)})".ljust(24) +
                      f"{r:9.4f}  {np.dot(y, L[sel])/np.dot(L[sel], L[sel]):10.4f}  {np.corrcoef(y, L[sel])[0,1]:10.3f}"
                      f"  {r*2**(j/2):10.3f}")
        print("   cumulative share of L carried by bands j < J0 (N >= 1e8):")
        c = np.cumsum(B[sel], 1)
        for J0 in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20]:
            if J0 <= J:
                resid = L[sel] - c[:, J0 - 1]
                print(f"     h < 2^{J0:<2d} ({2**J0:>7d}): share {np.dot(c[:,J0-1], L[sel])/np.dot(L[sel], L[sel]):.4f},"
                      f"  rms(L - partial)/rms(L) = {np.sqrt((resid**2).mean()/(L[sel]**2).mean()):.4f},"
                      f"  rms(L - partial)/N^(1/4) = {np.sqrt(((resid/q4[sel])**2).mean()):.3f}")
        # where is the cut-off frequency? first j beyond which the remaining rms is below N^(1/4)
        print("   per N: smallest J0 with |L - bands_{<J0}| <= N^(1/4), compared with N^(1/4), N^(1/2):")
        for r_, b in zip(recs, band):
            if r_["N"] in (recs[0]["N"],) or r_["N"] >= 1e8 and r_["N"] % 7 == 0 or r_ is recs[-1]:
                pass
        for idx in range(0, len(recs), max(1, len(recs) // 10)):
            r_ = recs[idx]
            b = np.array(r_["band"])
            res = r_["L"] - np.cumsum(b)
            J0 = next((j + 1 for j in range(len(b)) if np.all(np.abs(res[j:]) <= r_["N"] ** 0.25)), None)
            print(f"     N={r_['N']:.3e}: J0 = {J0} (2^J0 = {2**J0 if J0 else None}),  N^(1/4) = {r_['N']**0.25:.0f}")

    # explicit-formula prediction per band
    try:
        Z = np.load("zeros.npz")
        rho, dz, zb, zc = Z["rho"], Z["dz"], Z["band"], Z["ch"]
        print(f"\n== 5. explicit formula with {len(rho)} zeros: predicted vs measured (N >= 1e8)")
        sel = Ns >= 1e8
        Nn = Ns[sel]
        ph = np.exp(np.outer(np.log(Nn), rho))  # N^rho
        predL = 2 * np.real(ph @ ((1 / (rho - 1) - 1 / (2 * rho)) / dz))
        print(f"   L: corr {np.corrcoef(predL, L[sel])[0,1]:.4f}, rms(meas - pred)/N^(1/4) = "
              f"{np.sqrt((((L[sel]-predL)/q4[sel])**2).mean()):.3f}")
        if all(len(b) for b in band):
            for j in range(8):
                pred = 2 * np.real(ph @ (zb[:, j] / dz))
                meas = B[sel, j]
                print(f"   band {j} [{2**j},{2**(j+1)}): rms meas/sqrtN {np.sqrt(((meas/sq[sel])**2).mean()):.4f},"
                      f" pred {np.sqrt(((pred/sq[sel])**2).mean()):.4f}, corr {np.corrcoef(pred, meas)[0,1]:.3f}")
        for h in [1, 2, 3, 4, 8, 16]:
            pred = 2 * np.real(ph @ (zc[:, h - 1] / dz))
            meas = sm[sel, h - 1] + os_[sel, h - 1]
            print(f"   h={h:2d}: rms meas/sqrtN {np.sqrt(((meas/sq[sel])**2).mean()):.4f}, pred "
                  f"{np.sqrt(((pred/sq[sel])**2).mean()):.4f}, corr {np.corrcoef(pred, meas)[0,1]:.3f}")
        # per-zero spreading over frequencies
        g = rho.imag
        print("   per zero: |c_h| is largest near h = gamma/2pi; sum_h |c_h| / |sum_h c_h| grows like sqrt(gamma):")
        for k in [0, 9, 49, 99, 199, 299]:
            if k < len(rho):
                hpk = np.argmax(np.abs(zc[k])) + 1
                print(f"     gamma={g[k]:7.2f}: gamma/2pi = {g[k]/2/np.pi:6.2f}, argmax_h |c_h| (h<=64) = {hpk},"
                      f"  |band sums| j=0..6: " + " ".join(f"{abs(x)/abs(1/(rho[k]-1)-1/(2*rho[k])):.2f}" for x in zb[k, :7]))
    except FileNotFoundError:
        pass

    print("\n== 6. sample cutoffs (all pieces / N^(1/2))")
    for r_ in recs[:: max(1, len(recs) // 6)] + [recs[-1]]:
        sN = r_["N"] ** 0.5
        hd = r_["hard"]
        print(f"   N={r_['N']:.3e}: Nm-1={(r_['Nm']-1)/sN:+.4f}  M/2={r_['M']/2/sN:+.4f}  F={r_['F']/sN:+.4f}  "
              f"L={r_['L']/sN:+.4f}  I(1)={hd[1]/sN:+.4f}  L-I(1)={(r_['L']-hd[1])/sN:+.4f}"
              + (f"  R(7/8)={hd[3]/sN:+.4f}" if len(hd) > 3 else ""))


main()
