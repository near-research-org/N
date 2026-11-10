"""The combinatorial hierarchy, pushed on every thread.

1. Look elsewhere, wide: many rules of the same kind (level map, room rule, start), every term and
   every running sum; how many hit 1/alpha (0.1%) and gravity (1%)?
2. Which mass does the gravity number belong to? And the proton mass it implies from G.
3. The two lower sums (3, 10) as strengths: the strong and weak strengths change with energy, so find
   where they equal 1/3 and 1/10.
4. One count for gravity: 2^127 as sqrt(N) gives N = 2^254, against the universe's particle count.
"""
import math, itertools
hc, G, c = 1.054571817e-34*299792458, 6.6743e-11, 299792458
mp, mn, mu_, me = 1.67262192369e-27, 1.67492749804e-27, 1.66053906660e-27, 9.1093837015e-31
grav = hc/(G*mp*mp); ainv = 137.035999166
# ---- 1 ----
maps = {"2^n-1": lambda n: 2**n - 1, "2^n": lambda n: 2**n, "2^n+1": lambda n: 2**n + 1, "3^n-1": lambda n: 3**n - 1,
        "3^n": lambda n: 3**n, "n^2-1": lambda n: n*n - 1, "n^2+1": lambda n: n*n + 1, "n^2": lambda n: n*n,
        "2n+1": lambda n: 2*n + 1, "n!": lambda n: math.factorial(n) if n < 60 else 10**100, "2^n-n": lambda n: 2**n - n}
rooms = {"d^2": lambda d: d*d, "2^d": lambda d: 2**d if d < 200 else 10**60, "d^3": lambda d: d**3, "none": None}
total = ha = hg = 0; both = []
for (mn_, f), (rn, r), s in itertools.product(maps.items(), rooms.items(), range(1, 8)):
    total += 1
    n, d, seq = s, s, []
    for _ in range(6):
        if n > 400: break
        v = f(n)
        if v <= 0 or v > 10**60 or (seq and v == seq[-1]): break
        seq.append(v)
        if r is not None:
            if v > d*d: break
            d = r(d)
        n = v
    vals = set(seq) | {sum(seq[:i]) for i in range(1, len(seq) + 1)}
    a = any(abs(x/ainv - 1) < 1e-3 for x in vals); g = any(abs(x/grav - 1) < 1e-2 for x in vals)
    ha += a; hg += g
    if a and g: both.append(f"{mn_}, room {rn}, start {s}")
print(f"1. {total} rules: hit 1/alpha (0.1%) {ha}; hit gravity (1%) {hg}; both {len(both)}: {both}")
p_a = 1e-3*2*137/1000          # land within 0.1% of 137 among values spread over 1..1000
p_g = 2*0.01/(15*math.log(10))  # land within 1% of 1.69e38 on a log scale spread over 10^30..10^45
print(f"   a priori, one construction: alpha {p_a:.1e} x gravity {p_g:.1e} = {p_a*p_g:.1e}; over {total} rules ~{total*p_a*p_g:.0e}")

# ---- 2 ----
H = 2**127 + 136
print("\n2. the gravity number against each mass:")
for nm, m in (("proton", mp), ("neutron", mn), ("atomic mass unit", mu_), ("electron x proton", math.sqrt(me*mp))):
    print(f"   hbar c/(G m^2), {nm:18s} {hc/(G*m*m):.4e}  ({100*(H/(hc/(G*m*m)) - 1):+.2f}%)")
mP = math.sqrt(hc/G)
print(f"   proton mass from the Planck mass and 2 alone: m_P/sqrt(2^127+136) = {mP/math.sqrt(H)*c*c/1.602176634e-13:.2f} MeV (measured 938.27)")

# ---- 3 ----
def inv3(Q):  # one-loop 1/alpha_s from 0.118 at m_Z, flavours switched at c, b, t
    val, Q0 = 1/0.118, 91.1876
    for lo, hi, nf in ((1.27, 4.18, 4), (4.18, 172.6, 5), (172.6, 1e19, 6)):
        pass
    b0 = lambda nf: (33 - 2*nf)/(6*math.pi)
    if Q >= 172.6: return val + b0(5)*math.log(172.6/Q0) + b0(6)*math.log(Q/172.6)
    if Q >= 4.18: return val + b0(5)*math.log(Q/Q0)
    if Q >= 1.27: return val + b0(5)*math.log(4.18/Q0) + b0(4)*math.log(Q/4.18)
    return val + b0(5)*math.log(4.18/Q0) + b0(4)*math.log(1.27/4.18) + b0(3)*math.log(Q/1.27)
from bisect import bisect
def solve(target):
    lo, hi = 0.5, 1e19
    for _ in range(200):
        mid = math.sqrt(lo*hi)
        if inv3(mid) < target: lo = mid
        else: hi = mid
    return lo
print(f"\n3. alpha_s = 1/3 at {solve(3):.2f} GeV and 1/10 at {solve(10):.0f} GeV (one loop); the weak alpha_2(m_Z) = 1/{0.23122*127.951:.1f}")
print("   the strong and weak strengths run, so any value is met at some energy: not a test without a rule for the energy")

# ---- 4 ----
print(f"\n4. 2^127 = sqrt(N) with N = 2^254 = {2.0**254:.2e}; Eddington's 136 x 2^256 = {136*2.0**256:.2e}; protons in the observable universe ~1e79-1e80")
print("   the hierarchy fixes N as a count, so gravity's weakness does not drift as the visible universe grows")
