"""The two small corrections the hierarchy needs, from mechanisms already in the suite (no fitting).

Electricity: 1/alpha measured 137.035999 vs the count 137 (needs +0.036). Mechanism: the far universe's
jiggle (vacuum polarization; the same physics as the Lamb shift) makes a charge look stronger close up.
If 137 is the bare count at the electron's own loop (Q = m_e c), the jiggle between there and far away
must supply 0.036.
Gravity: hbar c/(G m_p^2) measured 1.6932e38 vs the count 2^127 + 136 = 1.7014e38 (needs -0.48%).
Mechanism tried: spins composing at random. The spread of a random composition of N = 2^254 spins.
"""
import math
from scipy.integrate import quad
me = 0.51099895e-3
def dinv(Q): return (2/math.pi)*quad(lambda x: x*(1 - x)*math.log(1 + (Q/me)**2*x*(1 - x)), 0, 1)[0]
need = 137.035999166 - 137
for name, Q in (("the electron's loop, Q = m_e", me), ("pair creation, Q = 2 m_e", 2*me)):
    print(f"electricity, bare at {name}: the jiggle supplies {dinv(Q):.4f} of the needed {need:.4f} ({100*dinv(Q)/need:.0f}%)")
H = 2**127 + 136; meas = 1.0545718e-34*299792458/(6.6743e-11*1.67262192369e-27**2)
print(f"gravity: needed {100*(meas/H - 1):+.2f}%; a random composition of N = 2^254 spins spreads by 1/(2 sqrt N) = {1/(2*2**127):.0e}: far too small")
print(f"gravity's correction is the same as the proton being {938.272 - 938.272*math.sqrt(meas/H):.2f} MeV heavier than the hierarchy's nucleon, so it is the proton-mass blocker")
