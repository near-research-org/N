"""Where the bound is missing: each ball's own stair is known exactly; the cancellation between balls is not."""
from math import gcd
from fractions import Fraction
def own_energy_direct(n):
    # mean square of ball n's own stair against its own line, about its mean, by exact piecewise integration
    pts = [Fraction(a, n) for a in range(1, n+1) if gcd(a, n) == 1]
    phi = len(pts); prev = Fraction(0); j = 0; I1 = Fraction(0); I2 = Fraction(0)
    for r in pts + [Fraction(1)]:
        # on [prev, r): value j - phi*x
        u0 = j - phi*prev; u1 = j - phi*r
        if r > prev:
            I2 += (u0**3 - u1**3)/(3*phi); I1 += (u0**2 - u1**2)/(2*phi)
        prev = r; j += 1
    return I2 - I1*I1
def omega_phi(N):
    om = [0]*(N+1); phi = list(range(N+1))
    for p in range(2, N+1):
        if om[p] == 0:
            for m in range(p, N+1, p): om[m] += 1; phi[m] -= phi[m]//p
    return om, phi
print("check: ball n's own mean-square wobble = 2^(prime balls home at n) * phi(n) / (12 n)")
om, phi = omega_phi(20000)
for n in (1, 2, 6, 12, 30, 97, 210):
    print(f"   n = {n}: direct {float(own_energy_direct(n)):.6f}, formula {2**om[n]*phi[n]/(12*n):.6f}")
total = {1000: 194.3722, 3000: 593.6970, 10000: 2029.5328, 20000: 4047.1759}
walk = {1000: 2, 3000: -6, 10000: -23, 20000: 26}
mu_abs = {}
print("   reach   balls separately   whole staircase   ratio   |   sum of |spin|   |walk|")
for T in (1000, 3000, 10000, 20000):
    sep = sum(2**om[n]*phi[n]/(12*n) for n in range(1, T+1))
    # squarefree count
    sf = [True]*(T+1)
    d = 2
    while d*d <= T:
        for m in range(d*d, T+1, d*d): sf[m] = False
        d += 1
    q = sum(sf[1:])
    print(f"   {T:6d} {sep:16.1f} {total[T]:17.1f} {total[T]/sep:7.3f}   | {q:13d} {abs(walk[T]):8d}")
