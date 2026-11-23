"""The age of the universe in electron ticks is 2^128 to 0.7%. Is there something there?

1. The numbers, and when the age is (or was) exactly 2^128 ticks.
2. A cleaner form: age = 2 x (electron tick) x (gravity's weakness), no hierarchy needed (a Dirac-type
   relation with prefactor 2). How close is that, and what Hubble constant does it imply?
3. Look elsewhere: the same test for every particle's loop as the tick, and how often an age lands
   that close to a power of 2.
4. Dirac's version makes G change with the age; the hierarchy's fixed count does not.
"""
import math
hbar, c, G = 1.054571817e-34, 299792458, 6.6743e-11
MeV = 1.602176634e-13; yr = 3.15576e7; Gyr = 1e9*yr; Mpc = 3.0856775814913673e22
me, mp = 0.51099895069, 938.27208943
age, dage = 13.787*Gyr, 0.020*Gyr     # Planck 2018 base-LCDM
te = hbar/(me*MeV)
n = age/te
print(f"1. age = {age/Gyr:.3f} +- 0.020 Gyr = {n:.4e} electron ticks = 2^{math.log2(n):.4f}")
t128 = 2.0**128*te
print(f"   2^128 electron ticks = {t128/Gyr:.3f} Gyr: {100*(t128/age - 1):+.2f}% ({(t128 - age)/dage:+.1f} sigma); reached {(t128 - age)/Gyr*1e3:+.0f} Myr from now")
print(f"   our own birth-rule fit gave 13.86 Gyr; with unseen matter and Lambda put in, 13.78")
grav = hbar*c/(G*(mp*MeV/c**2)**2)
t2 = 2*te*grav
print(f"\n2. age = 2 x electron tick x hbar c/(G m_p^2) = {t2/Gyr:.3f} Gyr: {100*(t2/age - 1):+.2f}% ({(t2 - age)/dage:+.1f} sigma)")
H0t0 = 0.9511  # LCDM, Omega_m = 0.3153
for nm, t in (("2^128 ticks", t128), ("2 x tick x gravity", t2)):
    print(f"   with the standard expansion shape (H0 t0 = 0.951): H0 = {H0t0/t*Mpc/1e3:.2f} km/s/Mpc (Planck 67.36 +- 0.54; SH0ES 73.0 +- 1.0)")
# 3: look elsewhere
masses = {"electron": 0.511, "muon": 105.66, "tau": 1776.9, "pion": 139.57, "proton": 938.27, "neutron": 939.57,
          "W": 80377, "Z": 91188, "Higgs": 125250, "top": 172600, "up": 2.16, "down": 4.7, "Planck": 1.22089e22}
close = []
for k, m in masses.items():
    L = math.log2(age/(hbar/(m*MeV)))
    d = abs(L - round(L)); close.append((d, k, L))
close.sort()
print("\n3. age in each particle's ticks, distance from a power of 2 (in doublings):")
for d, k, L in close[:6]: print(f"   {k:9s} 2^{L:.3f}  (off {d:.3f})")
print(f"   any age is within 0.5 doublings of a power of 2; within {abs(math.log2(n) - 128):.3f} by chance: {2*abs(math.log2(n) - 128):.1%} per unit,"
      f" ~{1 - (1 - 2*abs(math.log2(n) - 128))**len(masses):.0%} over {len(masses)} units")
print("   the exponent being 128 = 127 + 1, next to the hierarchy's 127, is the part that is not covered by this")
# 4
print(f"\n4. Dirac: if age = 2 x tick x hbar c/(G m_p^2) always, G falls as 1/age: {1/(age/yr):.1e} per year now;"
      " lunar laser ranging allows < ~1e-13 per year. So it holds only now, or it is a coincidence of 'now'")
