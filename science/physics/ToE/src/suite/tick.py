"""How long is a tick? Every clock is a loop, so only ratios can be measured. The candidate units and
what the hierarchy's fixed count says about them.

Dirac (1937) noticed the age of the universe in atomic time units is about the same huge number as
gravity's weakness; Dicke (1961) explained it: we can only be here while stars burn, and a star's life
is set by those same numbers. Check both against the hierarchy's 2^127.
"""
import math
hbar, c, G, me, mp, eV = 1.054571817e-34, 299792458, 6.6743e-11, 9.1093837015e-31, 1.67262192369e-27, 1.602176634e-19
age = 13.787e9*3.15576e7; alpha = 1/137.035999
tP = math.sqrt(hbar*G/c**5); te = hbar/(me*c*c); tp = hbar/(mp*c*c)
print(f"candidate ticks: Planck {tP:.2e} s, proton loop {tp:.2e} s, electron loop {te:.2e} s")
for nm, t in (("Planck", tP), ("proton", tp), ("electron", te)):
    n = age/t
    print(f"  age in {nm:8s} ticks: {n:.3e} = 2^{math.log2(n):.2f}")
print(f"  hierarchy: 2^127 = {2.0**127:.3e}; the age in electron ticks is 2^128 to {100*(age/te/2.0**128 - 1):+.1f}%")
# Dicke: main-sequence lifetime ~ (alpha^2 / alpha_G) (mp/me)^2 hbar/(mp c^2)
aG = G*mp*mp/(hbar*c)
tstar = alpha**2/aG*(mp/me)**2*tp
print(f"Dicke: a typical star lives ~ (alpha^2/alpha_G)(m_p/m_e)^2 hbar/(m_p c^2) = {tstar/3.156e7/1e9:.1f} Gyr (the Sun: ~10 Gyr)")
print("  so 'now' is set by when observers can exist: the age match is expected, not a separate law")
