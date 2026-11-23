"""Make it trip: the near-failing test function f₀ (ground state of Weil's form) at support S,
its Fourier transform F₀(t) and real zeros, against ζ's zeros; then shrink ◆ through the
positivity edge and track what the zeros do."""
import sys
import mpmath as mp
from flint import arb
import hiprec
from hiprec import build, integer_system, gauss, basis_values

def system_resized(S, base, d):
    out = []
    for size, w in integer_system(S + 0.6):
        k = 0; q = size
        while q % base == 0: q //= base; k += 1
        if q == 1 and k > 0:
            newb = base * (1 + d); out.append((newb ** k, mp.log(newb)))
        else:
            out.append((size, w))
    return out

mp.mp.dps = 60
S = float(sys.argv[1]) if len(sys.argv) > 1 else 1.4
J = 32
L = mp.mpf(S) / 2

def ground(system):
    Q = build(L, system, J=J)
    ev, V = mp.eigsy(Q)
    k = min(range(J), key=lambda i: ev[i])
    return ev[k], [V[i, k] for i in range(J)]

# F_j(t) = ∫_{-L}^{L} φ_j(u) cos(t u) du, with φ_j normalised as in hiprec
nu = 2 * J + 60
xn, wn = gauss(nu)
B = basis_values(xn, J)
La = arb(mp.nstr(L, 50))
norms = [(sum((B[j][i] ** 2) * wn[i] for i in range(nu)) * La).sqrt() for j in range(J)]
xs = [mp.mpf(x.mid().str(radius=False, more=True)) for x in xn]
ws = [mp.mpf(w.mid().str(radius=False, more=True)) for w in wn]
Bm = [[mp.mpf((B[j][i] / norms[j]).mid().str(radius=False, more=True)) for i in range(nu)] for j in range(J)]
def Ft(c, t):
    return sum(c[j] * sum(Bm[j][i] * ws[i] * L * mp.cos(t * L * xs[i]) for i in range(nu)) for j in range(J))

def real_zeros(c, tmax=55, step=0.25):
    zs = []; t = mp.mpf("0.05"); prev = Ft(c, t)
    while t < tmax:
        t2 = t + step; cur = Ft(c, t2)
        if prev * cur < 0:
            zs.append(mp.findroot(lambda x: Ft(c, x), (t, t2), solver="bisect"))
        t, prev = t2, cur
    return zs

gammas = [mp.im(mp.zetazero(k)) for k in range(1, 12)]
print("ζ zeros:", [mp.nstr(g, 6) for g in gammas])
lam0, c0 = ground(integer_system(S))
z0 = real_zeros(c0)
print(f"\nS={S}, integers: λ_min = {mp.nstr(lam0, 4)}")
print("  ground-state Fourier zeros:", [mp.nstr(z, 6) for z in z0])
for d in sys.argv[2:] or ["-3e-13", "-1e-12", "-1e-11", "-1e-10", "-1e-9", "-1e-8"]:
    lam, c = ground(system_resized(S, 2, mp.mpf(d)))
    zs = real_zeros(c)
    print(f"  ◆ → 2(1{d}): λ_min = {mp.nstr(lam, 4):>11}   zeros: {[mp.nstr(z, 6) for z in zs]}")
