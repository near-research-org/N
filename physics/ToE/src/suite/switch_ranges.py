"""Is a force's short reach just the locking distance? (the switch, force_integral.py)

Two spins lock while their coupling A/r^3 beats half their rhythm difference dE (Adler): r_c = (2A/dE)^(1/3).
A rhythm difference is a spin-rate difference, which is a mass difference (mass is spin).
Try the couplings the theory already has, with no new number:
- magnet coupling: strength x hbar c x (loop size)^2, the loop being hbar/(m c) of the lighter spin;
- the weak contact strength G_F (hbar c)^3.
Measured reaches: nuclear ~1.4 fm (pion tail), weak 2.45e-3 fm (hbar/(M_W c)).
"""
hc = 197.327  # MeV fm
def rc(A, dE): return (2*A/dE)**(1/3)
alpha, als = 1/137.036, 1.0
cases = [
    ("nucleons, quark-loop magnet (a_s ~ 1, loop 0.64 fm), dE = n - p = 1.29 MeV", als*hc*0.643**2, 1.293, 1.4),
    ("nucleons, same coupling, dE = Delta - N = 293 MeV", als*hc*0.643**2, 293.0, 1.4),
    ("electron-neutrino, electric magnet (loop 386 fm), dE = 0.511 MeV", alpha*hc*386.16**2, 0.511, 2.45e-3),
    ("electron-neutrino, weak contact G_F (hbar c)^3, dE = 0.511 MeV", 1.1663788e-11*hc**3, 0.511, 2.45e-3),
    ("down-up quark, weak contact, dE = m_d - m_u = 2.5 MeV", 1.1663788e-11*hc**3, 2.5, 2.45e-3),
]
for label, A, dE, meas in cases:
    r = rc(A, dE)
    print(f"{label}:\n   locking distance {r:.3g} fm vs measured {meas:g} fm ({r/meas:.3g}x)")
A = 1.1663788e-11*hc**3
print(f"for the weak reach the contact strength needs a rhythm difference of {2*A/2.45e-3**3/1e3:.1f} GeV, or the electron's"
      f" difference needs a coupling {2*A/(0.511*2.45e-3**3):.0f}x weaker than the weak one: nothing we have is that size")
