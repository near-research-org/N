"""The weak force as the frame flipping within the left lock (Pedro, 2026-11-05).

Each weak pair is one object in two flip states: (u, d), (c, s), (t, b), (nu_e, e), (nu_mu, mu), (nu_tau, tau).
A flip changes the charge by 1, never the colour (colour is the frame's 3-part, the flip its 2-part), only for
the left lock. Every pair flips with one strength. Checks with numbers:
 (1) W decays: the W is a flip; it can end in any pair light enough, each quark pair counted 3 times (three axes).
 (2) e+ e- -> hadrons over e+ e- -> mu+ mu-: 3 colours x sum of quark charges squared (frame colours, thirds).
"""
import math
a_s = 0.118                       # strong coupling at these energies, put in (only for the small correction)
lep, quark_pairs = 3, 2           # W -> e nu, mu nu, tau nu; W -> u d', c s' (t b is too heavy)
BR = 1/(lep + 3*quark_pairs*(1 + a_s/math.pi))
print(f"(1) W -> e nu: 1/(3 + 3 colours x 2 pairs x (1 + a_s/pi)) = {100*BR:.2f}%   (measured 10.86 +- 0.09%)")
print(f"    without the colour count (1 instead of 3): {100/(lep + quark_pairs*(1 + a_s/math.pi)):.1f}%")
q = {"u": 2/3, "d": -1/3, "s": -1/3, "c": 2/3, "b": -1/3}
for below, flav, meas in (("below charm", "uds", "2.15 +- 0.10 (at 2-3 GeV)"), ("below top", "udscb", "3.85 +- 0.05 (at ~34 GeV)")):
    R = 3*sum(q[f]**2 for f in flav)*(1 + 0.2/math.pi if below == "below charm" else 1 + 0.14/math.pi)
    print(f"(2) R, {below}: 3 colours x sum of charges^2 x (1 + a_s/pi) = {R:.2f}   (measured {meas})")
