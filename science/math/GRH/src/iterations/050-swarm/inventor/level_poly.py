# Construct 1: the level polynomial P_N(z) = sum_{n<=N} z^{Omega(n)} and its root near z=-1.
import numpy as np, time, sys
from common import omega_big
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7
t = time.time(); om, P = omega_big(N); print("sieve", round(time.time()-t,1), "s", flush=True)
lam = (1 - 2*(om & 1)).astype(np.int8); lam[0] = 0
L = np.cumsum(lam, dtype=np.int32)
z2 = np.pi**2/6
cps = sorted(set([10**k for k in range(3, 20) if 10**k <= N] + [int(N*f) for f in (0.2,0.5,1.0)]))
print(f"{'N':>11} {'L(N)':>7} {'deg':>3} {'z_N+1':>12} {'Newton':>12} {'asympt':>12} {'-P1/(z2N/log2)':>14} {'#real roots':>5}")
for n in cps:
    pik = np.bincount(om[1:n+1].astype(np.int64))          # pi_k(n), k = 0..deg
    coeffs = pik.astype(float)
    k = np.arange(len(pik))
    P1 = float(np.sum(pik * k * (-1.0)**(k-1)))             # P_N'(-1) = -sum Omega*lambda
    Ln = int(L[n]); assert Ln == int(np.sum(pik * (-1)**k))
    roots = np.roots(coeffs[::-1])
    r = roots[np.argmin(abs(roots+1))]
    newton = -Ln/P1
    asym = Ln*np.log(n)**2/(z2*n)
    nreal = int(np.sum(abs(roots.imag) < 1e-9))
    print(f"{n:>11} {Ln:>7} {len(pik)-1:>3} {r.real+1:>12.4e}{'' if abs(r.imag)<1e-12 else '(c)'} {newton:>12.4e} {asym:>12.4e} {-P1/(z2*n/np.log(n)**2):>14.4f} {nreal:>5}")
# all roots at the top N
n = cps[-1]; pik = np.bincount(om[1:n+1].astype(np.int64)).astype(float)
roots = np.roots(pik[::-1]); roots = roots[np.argsort(abs(roots))]
print("roots of P_N at N =", n)
for r in roots: print(f"   {r.real:+.6f} {r.imag:+.6f}i   |r|={abs(r):.4f}")
# exact identity: sum Omega(n) lambda(n) = sum_{p^k<=N} (-1)^k L(N/p^k)
for n in [10**4, 123457, 10**6, N]:
    lhs = int(np.sum(om[1:n+1].astype(np.int64) * lam[1:n+1]))
    rhs = 0
    for p in P:
        p = int(p)
        if p > n: break
        pk, s = p, -1
        while pk <= n:
            rhs += s*int(L[n//pk]); pk *= p; s = -s
    print("Omega-weighted walk", n, lhs, rhs, lhs == rhs, " ratio to z2 N/log^2 N:", round(lhs/(z2*n/np.log(n)**2),4))
np.save(f"/tmp/inv_om_{N}.npy", om) if False else None
