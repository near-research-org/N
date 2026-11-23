# Level polynomial P_N(z) = sum_{n<=N} z^Omega(n): track its two inner roots and the inner radius.
import numpy as np, sys, math
from common import omega_big
N = int(float(sys.argv[1]))
om, P = omega_big(N)
pis = np.searchsorted(P, np.arange(0))  # unused
xs = sorted(set(np.unique(np.geomspace(1e3, N, 26).astype(np.int64)).tolist()))
cnt = np.zeros(64, np.int64); last = 0
z2 = math.pi**2/6
print(f"{'N':>10} {'L(N)':>7} {'z_N+1':>12} {'L/sum(Om*lam)':>13} {'(z_N+1)sqrtN':>12} {'z0*pi(N)':>9} {'3rd |root|':>10} {'#roots |z|<1.5':>4}")
for n in xs:
    cnt += np.bincount(om[last+1:n+1].astype(np.int64), minlength=64); last = n
    d = int(np.max(np.nonzero(cnt)[0]))
    c = cnt[:d+1].astype(float); k = np.arange(d+1)
    Ln = int(np.sum(cnt[:d+1]*(-1)**k)); SOl = int(np.sum(cnt[:d+1]*k*(-1)**k))
    r = np.roots(c[::-1]); r = r[np.argsort(abs(r))]
    zN = r[np.argmin(abs(r+1))]
    pin = int(cnt[1])
    print(f"{n:>10} {Ln:>7} {zN.real+1:>12.4e} {Ln/SOl:>13.4e} {(zN.real+1)*math.sqrt(n):>12.4f} {r[0].real*pin:>9.4f} {abs(r[2]):>10.4f} {int(np.sum(abs(r)<1.5)):>4}")
