"""050/mirror — the pairing d <-> N/d split at its fixed point U = isqrt(N).

Run: uv run -q --with numpy --with mpmath python -B mirror.py
Sections
  A  exact hyperbola identities (fold, class identity, divisor count, two squares)
  B  the two halves of  sum_{d<=N} mu(d) floor(N/d) = 1  up to N = 1e14
  C  explicit-formula prediction for the short half (first 100 zeros)
  D  the analytic mirror: Riemann-Siegel sum has exactly isqrt(t/2pi) terms;
     the two halves of the approximate functional equation, sigma = 0.3, 0.5, 0.7
  E  theta from the fold: 1 + 2 sum fold(m) e^{-pi m t} is self-dual under t <-> 1/t
  F  Voronoi / Hardy: the leftover of the pairing count is a sum over words n of the
     same count, at frequency 2 sqrt(nN) = min over ab = nN of a + b
"""
import math
import time
import numpy as np
import mpmath as mp

T0 = time.time()
LIM = 10**7


def sieve(n):
    spf_mu = np.ones(n + 1, dtype=np.int8)
    omega = np.zeros(n + 1, dtype=np.int8)  # Omega(n), with multiplicity
    isp = np.ones(n + 1, dtype=bool)
    isp[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if isp[p]:
            isp[p * p :: p] = False
    primes = np.nonzero(isp)[0]
    for p in primes:
        p = int(p)
        spf_mu[::p] *= -1
        if p * p <= n:
            spf_mu[:: p * p] = 0
        q = p
        while q <= n:
            omega[::q] += 1
            q *= p
    mu = spf_mu.astype(np.int64)
    mu[0] = 0
    lam = np.where(omega % 2 == 0, 1, -1).astype(np.int64)
    lam[0] = 0
    return mu, lam


mu, lam = sieve(LIM)
Mcum = np.cumsum(mu)  # M(x) = Mcum[x]
Lcum = np.cumsum(lam)
print(f"sieve to {LIM:.0e} done ({time.time()-T0:.1f}s)")
print("check M(1e7) =", Mcum[LIM], " L(1e7) =", Lcum[LIM])

isqrt = math.isqrt

# ---------------------------------------------------------------- A
print("\n== A. exact identities (hyperbola split at U = isqrt N)")
Ns = sorted(set([1, 2, 3, 4, 10, 99, 100, 101] + [int(x) for x in np.unique(np.logspace(1, 7, 200).astype(np.int64))]))
bad = {"mu": 0, "lam": 0, "long": 0, "div": 0, "r2": 0}


def chi4(d):
    return np.where(d % 2 == 0, 0, np.where(d % 4 == 1, 1, -1))


def X4(y):  # sum_{d<=y} chi4(d)
    return np.where((y % 4 == 1) | (y % 4 == 2), 1, 0)


for N in Ns:
    U = isqrt(N)
    d = np.arange(1, U + 1)
    q = N // d
    # class identity
    lhs = int((mu[1 : U + 1] * q).sum() + Mcum[q].sum() - U * Mcum[U])
    bad["mu"] += lhs != 1
    # fold
    lhs = int((lam[1 : U + 1] * q).sum() + Lcum[q].sum() - U * Lcum[U])
    bad["lam"] += lhs != U
    # long half, directly
    dd = np.arange(U + 1, N + 1)
    long_direct = int((mu[U + 1 : N + 1] * (N // dd)).sum()) if N > U else 0
    bad["long"] += long_direct != int((Mcum[q] - Mcum[U]).sum())
    # divisor count, against the O(N) count
    if N <= 10**6:
        D = int((N // np.arange(1, N + 1)).sum())
        bad["div"] += D != 2 * int(q.sum()) - U * U
    # two squares: lattice points in the disc a^2+b^2<=N vs 1+4*hyperbola(chi4, 1)
    if N <= 10**6:
        a = np.arange(-U, U + 1)
        C = int((2 * np.array([isqrt(N - int(x) * int(x)) for x in a]) + 1).sum())
        H = 1 + 4 * (int((chi4(d) * q).sum()) + int(X4(q).sum()) - U * int(X4(np.array([U]))[0]))
        bad["r2"] += C != H
print(f"  {len(Ns)} cutoffs up to 1e7; mismatches: {bad}")

# ---------------------------------------------------------------- B
print("\n== B. halves of sum_{d<=N} mu(d) floor(N/d) = 1")
print("  short S = sum_{d<=U} mu(d) floor(N/d)   long = 1 - S = sum_{e<=U} (M(N/e) - M(U))")
print("  S = N m(U) - F,  m(U) = sum_{d<=U} mu(d)/d,  F = sum_{d<=U} mu(d) {N/d}")
mrec = np.cumsum(mu[1:] / np.arange(1, LIM + 1))  # mrec[y-1] = m(y)
lrec = np.cumsum(lam[1:] / np.arange(1, LIM + 1))
print(f"  {'N':>8} {'S/N^.75':>9} {'sqrtU m(U)':>11} {'M(U)/sqrtU':>11} {'F/N^.25':>8} {'U M(U)/N^.75':>13} | {'S_lam/N^.75':>11}")
rows = []
for e10 in np.arange(4, 14.01, 0.25):
    N = int(10**e10)
    U = isqrt(N)
    d = np.arange(1, U + 1, dtype=np.int64)
    q = N // d
    S = int((mu[1 : U + 1] * q).sum())
    Sl = int((lam[1 : U + 1] * q).sum())
    frac = (N % d) / d
    F = float((mu[1 : U + 1] * frac).sum())
    rows.append((N, S / N**0.75, math.sqrt(U) * mrec[U - 1], Mcum[U] / math.sqrt(U), F / N**0.25, U * Mcum[U] / N**0.75, Sl / N**0.75))
for r in rows[::2]:
    print(f"  {r[0]:8.1e} {r[1]:9.4f} {r[2]:11.4f} {r[3]:11.4f} {r[4]:8.3f} {r[5]:13.4f} | {r[6]:11.4f}")
R = np.array(rows)
print(f"  max |S|/N^.75 = {np.abs(R[:,1]).max():.3f};  max |F|/N^.25 = {np.abs(R[:,4]).max():.3f}")
print(f"  corr(S/N^.75, sqrtU m(U)) = {np.corrcoef(R[:,1], R[:,2])[0,1]:.6f}")
print(f"  corr(sqrtU m(U), M(U)/sqrtU) = {np.corrcoef(R[:,2], R[:,3])[0,1]:.4f}")
print(f"  lambda short half: mean S_lam/N^.75 = {R[:,6].mean():.4f}  (prediction -1/zeta(1/2) = {-1/float(mp.zeta(0.5)):.4f})")

# dense scan: how big does each half get, normalised by N^(3/4)? (N up to 1e10, U up to 1e5)
ys = np.arange(10, 10**5)
sm = np.sqrt(ys) * mrec[ys - 1]
print(f"  sqrt(y) m(y), 10 <= y < 1e5: max {sm.max():.3f}, min {sm.min():.3f};  "
      f"M(y)/sqrt(y): max {(Mcum[ys]/np.sqrt(ys)).max():.3f}, min {(Mcum[ys]/np.sqrt(ys)).min():.3f}")
ys = np.arange(10, LIM)
sm = np.sqrt(ys) * mrec[ys - 1]
print(f"  sqrt(y) m(y), 10 <= y < 1e7: max {sm.max():.3f}, min {sm.min():.3f}  (= S(y^2)/y^1.5 up to F/N^.75)")

# ---------------------------------------------------------------- C
print("\n== C. explicit formula: sqrt(y) m(y) ~ 2 Re sum_rho y^(i g)/((rho-1) zeta'(rho)),  M(y)/sqrt(y) ~ 2 Re sum y^(i g)/(rho zeta'(rho))")
mp.mp.dps = 20
K = 100
zs = []
for k in range(1, K + 1):
    r = mp.zetazero(k)
    zs.append((complex(r), complex(mp.zeta(r, derivative=1))))
rho = np.array([z[0] for z in zs])
zp = np.array([z[1] for z in zs])
ys = np.unique(np.logspace(2, 7, 400).astype(np.int64))
ph = np.exp(1j * np.outer(np.log(ys), rho.imag))
pred_m = 2 * np.real(ph @ (1 / ((rho - 1) * zp)))
pred_M = 2 * np.real(ph @ (1 / (rho * zp)))
obs_m = np.sqrt(ys) * mrec[ys - 1]
obs_M = Mcum[ys] / np.sqrt(ys)
print(f"  {K} zeros, 400 log-spaced y in [1e2,1e7]:")
print(f"  corr(obs, pred) for sqrt(y)m(y): {np.corrcoef(obs_m, pred_m)[0,1]:.3f};  rms resid {np.sqrt(np.mean((obs_m-pred_m)**2)):.3f}, rms obs {np.sqrt(np.mean(obs_m**2)):.3f}")
print(f"  corr(obs, pred) for M(y)/sqrt(y): {np.corrcoef(obs_M, pred_M)[0,1]:.3f};  rms resid {np.sqrt(np.mean((obs_M-pred_M)**2)):.3f}, rms obs {np.sqrt(np.mean(obs_M**2)):.3f}")
print("  amplitude ratio |1/(rho-1)| / |1/rho| for first zero:", abs(rho[0] / (rho[0] - 1)))

# ---------------------------------------------------------------- C2
print("\n== C2. three-way split  1 = U M(U)  [square]  +  arm_mu  +  arm_long")
print("  arm_mu   = sum_{d<=U} mu(d)(floor(N/d) - U)          (mu only below the fold, Riesz-type weights)")
print("  arm_long = sum_{e<=U} (M(N/e) - M(U))  = 1 - S       (the class walk at the reflected scales)")
print("  prediction arm_mu ~ 2U + 2 Re sum_rho U^(1+rho)/(rho(rho-1)zeta'(rho)) - F   (coefficients 1/rho^2: smoothed)")
cf = 1 / (rho * (rho - 1) * zp)
print(f"  {'N':>8} {'UM(U)/N^.75':>12} {'arm_mu/N^.75':>13} {'pred':>8} {'arm_long/N^.75':>15} {'(arm_mu-2U)/N^.75':>18}")
arms = []
for e10 in np.arange(4, 14.01, 0.25):
    N = int(10**e10)
    U = isqrt(N)
    d = np.arange(1, U + 1, dtype=np.int64)
    q = N // d
    S = int((mu[1 : U + 1] * q).sum())
    sq_ = U * int(Mcum[U])
    arm_mu = S - sq_
    arm_long = 1 - S
    F = float((mu[1 : U + 1] * ((N % d) / d)).sum())
    pred = 2 * U + 2 * np.real(np.sum(cf * np.exp((1 + rho) * math.log(U)))) - F
    arms.append((N, sq_ / N**0.75, arm_mu / N**0.75, pred / N**0.75, arm_long / N**0.75, (arm_mu - 2 * U) / N**0.75))
for r in arms[::2]:
    print(f"  {r[0]:8.1e} {r[1]:12.4f} {r[2]:13.4f} {r[3]:8.4f} {r[4]:15.4f} {r[5]:18.4f}")
A2 = np.array(arms)
big = A2[:, 0] >= 1e8
print(f"  N >= 1e8: rms UM(U)/N^.75 = {np.sqrt(np.mean(A2[big,1]**2)):.4f}, rms arm_long/N^.75 = {np.sqrt(np.mean(A2[big,4]**2)):.4f}, "
      f"rms (arm_mu-2U)/N^.75 = {np.sqrt(np.mean(A2[big,5]**2)):.4f}")
print(f"  corr(arm_long, -U M(U)) over all = {np.corrcoef(A2[:,4], -A2[:,1])[0,1]:.5f}")
print(f"  predicted rms of zero part of arm_mu/N^.75 (2|c_rho| summed in quadrature): {np.sqrt(np.sum(2*np.abs(cf)**2)):.4f};  "
      f"of U M(U)/N^.75: {np.sqrt(np.sum(2*np.abs(1/(rho*zp))**2)):.4f}")

# ---------------------------------------------------------------- D
print("\n== D. analytic mirror")
print("  Riemann-Siegel: Z(t) vs 2 sum_{n<=U} cos(theta - t log n)/sqrt n, U = isqrt(t/2pi)")
for t in [50.0, 200.0, 1000.0, 5000.0, 20000.0]:
    U = int(math.floor(math.sqrt(t / (2 * math.pi))))
    th = float(mp.siegeltheta(t))
    n = np.arange(1, U + 1)
    main = 2 * np.sum(np.cos(th - t * np.log(n)) / np.sqrt(n))
    Z = float(mp.siegelz(t))
    print(f"   t={t:7.0f}  U={U:3d}  Z={Z:9.5f}  main={main:9.5f}  diff={Z-main:8.5f}  (t/2pi)^-1/4={(t/2/math.pi)**-0.25:.4f}")
print("  approximate functional equation zeta(s) = A + chi(s) B, A = sum_{n<=U} n^-s, B = sum_{m<=U} m^(s-1), t = 2000")
t = 2000.0
U = int(math.floor(math.sqrt(t / (2 * math.pi))))
for sig in [0.3, 0.5, 0.7]:
    s = mp.mpc(sig, t)
    A = mp.fsum([mp.power(n, -s) for n in range(1, U + 1)])
    B = mp.fsum([mp.power(n, s - 1) for n in range(1, U + 1)])
    chi = mp.zeta(s) / mp.zeta(1 - s)
    z = mp.zeta(s)
    print(f"   sigma={sig}: |A|={float(abs(A)):.3f} |chi B|={float(abs(chi*B)):.3f} ratio={float(abs(chi*B)/abs(A)):.3f}  "
          f"|zeta-(A+chiB)|={float(abs(z-A-chi*B)):.4f}  |chi|={float(abs(chi)):.3f}  (t/2pi)^(1/2-sigma)={(t/2/math.pi)**(0.5-sig):.3f}")
s = mp.mpc(0.5, t)
A = mp.fsum([mp.power(n, -s) for n in range(1, U + 1)])
B = mp.fsum([mp.power(n, s - 1) for n in range(1, U + 1)])
print(f"   on the line, |B - conj(A)| = {float(abs(B - mp.conj(A))):.2e}  (Lean: halves_conjugate)")

# ---------------------------------------------------------------- E
print("\n== E. theta from the fold")
MM = 200000
fold = np.zeros(MM + 1, dtype=np.int64)
for dd in range(1, MM + 1):
    fold[dd::dd] += lam[dd]
sq = np.zeros(MM + 1, dtype=np.int64)
sq[np.arange(1, isqrt(MM) + 1) ** 2] = 1
print("  fold(m) = sum_{d|m} lambda(d) equals the see-through indicator for m <= 2e5:", bool((fold[1:] == sq[1:]).all()))
m = np.arange(1, MM + 1)
mp.mp.dps = 30


def theta_fold(t):
    return 1 + 2 * np.sum(fold[1:] * np.exp(-np.pi * m * t))


for t in [0.05, 0.3, 1.0, 2.5]:
    a, b = theta_fold(t), theta_fold(1 / t)
    print(f"   t={t:5}: theta(t)={a:.12f}  sqrt(1/t) theta(1/t)={b/math.sqrt(t):.12f}  rel diff {abs(a-b/math.sqrt(t))/a:.1e}")

# ---------------------------------------------------------------- F
print("\n== F. Voronoi (divisor) and Hardy (circle): the leftover of the pairing count")
KV = 2 * 10**6
dcount = np.zeros(KV + 1, dtype=np.int64)
for dd in range(1, KV + 1):
    dcount[dd::dd] += 1
r2 = np.zeros(KV + 1, dtype=np.int64)
for a in range(-isqrt(KV), isqrt(KV) + 1):
    bmax = isqrt(KV - a * a)
    b = np.arange(-bmax, bmax + 1)
    np.add.at(r2, a * a + b * b, 1)
nn = np.arange(1, KV + 1)
g = float(mp.euler)
Dcum = np.cumsum(dcount)
Ccum = np.cumsum(r2)
print(f"   {'x':>10} {'Delta(x)':>9} {'Voronoi':>9} | {'P(x)':>9} {'Hardy':>9} | hyperbola-only bound ~ sqrt x = {'':>0}")
for x in [1000.5, 12345.5, 100000.5, 777777.5, 4e6 + 0.5]:
    X = int(x)
    if X <= KV:
        D = Dcum[X]
        Cx = Ccum[X]
    else:
        U = isqrt(X)
        D = 2 * int((X // np.arange(1, U + 1)).sum()) - U * U
        a = np.arange(-U, U + 1)
        Cx = int((2 * np.array([isqrt(X - int(v) * int(v)) for v in a]) + 1).sum())
    Delta = D - x * math.log(x) - (2 * g - 1) * x - 0.25
    Pv = Cx - math.pi * x
    vor = x**0.25 / (math.pi * math.sqrt(2)) * np.sum(dcount[1:] * nn**-0.75 * np.cos(4 * np.pi * np.sqrt(nn * x) - np.pi / 4))
    har = x**0.25 / math.pi * np.sum(r2[1:] * nn**-0.75 * np.cos(2 * np.pi * np.sqrt(nn * x) - 3 * np.pi / 4))
    print(f"   {x:10.1f} {Delta:9.3f} {vor:9.3f} | {Pv:9.3f} {har:9.3f} | sqrt x = {math.sqrt(x):.0f}, x^(1/4) = {x**0.25:.1f}")

# fractional parts at the fold carry the divisor leftover:  Delta(N) = -2 sum_{d<=U} psi(N/d) + O(1)
print("   divisor leftover vs fractional parts at the fold, Delta(N) + 2 sum_{d<=U} psi(N/d):")
for N in [10**4, 10**5, 10**6, 10**7, 10**8]:
    U = isqrt(N)
    d = np.arange(1, U + 1)
    D = 2 * int((N // d).sum()) - U * U
    Delta = D - N * math.log(N) - (2 * g - 1) * N
    psi = ((N % d) / d - 0.5).sum()
    print(f"     N={N:.0e}: Delta={Delta:9.3f}  -2 sum psi={-2*psi:9.3f}  diff={Delta+2*psi:7.3f}")
print(f"\ndone ({time.time()-T0:.0f}s)")
