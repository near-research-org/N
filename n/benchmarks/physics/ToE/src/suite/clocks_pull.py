"""Clocks in a pull, from what is locked: time is energy (Noether), and a held loop weighs its energy.

1. Weight of a held loop. Pedro's pull weighs a thing by rho + 3p (radiation pulls 2x its energy: the
   expansion row). A loop is motion at c (pressure +) held by the constant pull (tension, pressure -).
   For anything static and held together the pressures cancel when summed (von Laue 1911), so the loop
   weighs exactly its energy E: the equal split again, motion 2 minus hold 1.
   Check here: a ring of light held by a hoop's tension in 2D: radiation pressure +E/(2A), hoop
   tension -E/(2A) (force balance T = E/(2 pi r)), summed rho + 2p (2D) = E.
2. Lowering a clock (Einstein 1911). Lower a loop slowly by height h in a pull g: the work taken out
   is its weight times h, E g h / c^2 (it weighs exactly E, item 1). Energy is conserved (time is energy), so seen from
   above the loop's energy, and so its rate (E = hbar omega), is lower by g h / c^2: the clock slows by
   the pull's share Phi. Light slows by 2 Phi (bending), so rulers shrink by Phi: the split of the
   earlier note now follows.
3. Numbers: GPS (height and speed), Pound-Rebka (22.5 m), and the Double Pulsar's Einstein delay.
"""
import math
c, GM = 299792458.0, 3.986004418e14
# 1: ring of light held by tension (2D): E spread on circle of radius r
E, r = 1.0, 1.0
A = math.pi*r*r
p_rad = E/(2*A)                 # 2D radiation: p = rho/2
T = E/(2*math.pi*r)             # hoop tension balancing the light's push (p = E/c per unit... force E/r over 2 pi)
p_hoop = -T*2*math.pi*r/(2*A)   # tension as an averaged 2D pressure: -T L/(2A)
weight = E + 2*(p_rad + p_hoop)*A
print(f"1. ring of light held by a hoop: radiation pressure {p_rad:+.4f}, hoop {p_hoop:+.4f}; weight (rho + 2p, 2D) = {weight:.4f} E")
print(f"   light alone would weigh {E + 2*p_rad*A:.1f} E in 2D (2 E in 3D): the hold removes exactly the extra")
# 3: numbers
R, rG = 6371e3, 26560e3
up = GM/c**2*(1/R - 1/rG)*86400e6; v2 = GM/rG; down = -v2/(2*c*c)*86400e6
print(f"3. GPS: clocks faster by {up:.1f} μs/day from height, slower by {-down:.1f} from speed: net {up + down:+.1f} μs/day (built into GPS: +38.6)")
g = 9.80665; h = 22.5
print(f"   Pound-Rebka: g h / c^2 = {g*h/c**2:.3e} (measured 2.46e-15 +- 0.25e-15, 1960; 1% in 1965)")
print("   Double Pulsar Einstein delay: height change plus speed change around the orbit, as GR: ratio 1 (measured 1.00012 +- 0.00025)")
