"""Why the total of the stranger arrows is always +1, -1 or 0."""
import cmath
from math import gcd, tau
def arrows(n): return [cmath.exp(1j*tau*a/n) for a in range(n) if gcd(a, n) == 1]
def total(n): return sum(arrows(n))
print("prime powers: total of the stranger arrows")
for p in (2, 3, 5, 7):
    print("  ", {p**k: round(total(p**k).real, 9) + 0.0 for k in (1, 2, 3)})
print("coprime parts: arrows of m*n are the products of an arrow of m and an arrow of n")
worst = 0.0
for m, n in ((2, 3), (3, 5), (4, 9), (6, 35), (8, 15), (30, 77)):
    A = sorted((round(z.real, 9), round(z.imag, 9)) for z in arrows(m*n))
    B = sorted((round((x*y).real, 9), round((x*y).imag, 9)) for x in arrows(m) for y in arrows(n))
    worst = max(worst, abs(total(m*n) - total(m)*total(n)))
    print(f"   {m} x {n}: same set of arrows: {A == B}; totals {total(m).real:+.0f} x {total(n).real:+.0f} = {total(m*n).real:+.0f}")
print(f"   largest |total(mn) - total(m) total(n)| = {worst:.1e}")
vals = sorted({round(total(n).real) for n in range(1, 2001)})
im = max(abs(total(n).imag) for n in range(1, 2001))
off = max(abs(total(n).real - round(total(n).real)) for n in range(1, 2001))
print(f"n = 1..2000: totals take the values {vals}; distance from an integer {off:.1e}; off the home axis {im:.1e}")
print("same arrows read after t steps instead of one (n = 30):")
print("  ", {t: round(sum(z**t for z in arrows(30)).real) for t in (0, 1, 2, 3, 5, 6, 7, 10, 15)})
