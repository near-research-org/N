"""The Lamb shift from the far universe's field jiggling the electron's loop.

The whole universe's field turns every spin (the compass, Pedro). Each of its locked modes carries half a
quantum at rest (hbar omega / 2: the equal split). That restless field shakes the electron's loop and smears
it over a tiny region; an s-state (which sits on the proton) feels the smeared pull and rises.
Done carefully (Welton 1948, Bethe 1947) this gives  dE(nS) = (4 alpha^5 m c^2 / (3 pi n^3)) ln(m c^2 / k0),
with k0 the atom's own average excitation energy (Bethe's log: 16.64 Ry for 2S).
"""
import math
alpha, mc2, Ry, h = 1/137.035999, 510998.95, 13.605693, 4.135667696e-15
n, k0 = 2, 16.64*Ry
dE = 4*alpha**5*mc2/(3*math.pi*n**3)*math.log(mc2/k0)
print(f"Lamb shift (2S above 2P, hydrogen), from the universe's half-quantum jiggle: {dE/h/1e6:.0f} MHz (measured 1057.8 MHz)")
