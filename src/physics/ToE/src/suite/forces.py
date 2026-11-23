"""The same force applied to electromagnetism, the weak force and the strong force.

Each check prints one line: what the theory gives, what is measured, and a verdict.
"""
import math, random

# ---------------- Electromagnetism: two parallel neutral wires (Ampere) ----------------
# The spin term relative to the static term is universal:
#   U_spin = -U_static [v1.v2 + (n.v1)(n.v2)] / (2 c^2)
# For like charges U_static = +k q q / r, so the spin term pulls parallel currents together.
k = 8.988e9; c = 2.998e8
def wire_force(u1, u2, d=1.0, lam=1.0, Z=4000.0, N=400000, speed=(0, 0), spin=True):
    """Force per length on wire 1 (along +x away from wire 2 is positive = push)."""
    A, B = speed; tot = 0.0; dz = 2*Z/N
    for i in range(N):
        z = -Z + (i + .5)*dz; r = math.hypot(d, z); nx, nz = d/r, -z/r   # from wire-2 element to wire 1
        for sgn, v1, v2 in ((+1, u1, u2), (-1, u1, 0.0), (-1, 0.0, u2), (+1, 0.0, 0.0)):
            w = v1 - v2; f = 1 + (A*w*w + B*(nz*w)**2)/c**2
            F = sgn*k*lam*lam/r**2*f*nx                                   # static pull with speed factor
            if spin and v1 and v2:
                # magnetic part of the spin term: q1 v1 x B2, B2 = (k/c^2) q2 v2 x (x1 - x2)/r^3
                By = k*lam*v2*d/(c*c*r**3)                                # z-hat x (d, 0, -z) = d y-hat
                F += -sgn*lam*v1*By                                       # z-hat x y-hat = -x-hat
            tot += F*dz
    return tot
u = 1e-4*c; amp = 2*k*u*u/(c*c)
def em():
    rows = []
    for name, sp, spin in (("static + spin term (no speed factor)", (0, 0), True),
                           ("gravity's speed factor (3, -6), no spin", (3, -6), False),
                           ("gravity's speed factor + spin term", (3, -6), True)):
        same = wire_force(u, u, speed=sp, spin=spin); opp = wire_force(u, -u, speed=sp, spin=spin)
        rows.append((name, -same/amp, -opp/amp))
    return rows

# ---------------- Weak force: mirror symmetry and range ----------------
def mirror_asymmetry(trials=1000):
    """Force built from dot products and the line between: compare a configuration with its mirror."""
    random.seed(1); worst = 0.0
    def F(x1, x2, v1, v2):
        d = [x1[i]-x2[i] for i in range(3)]; r = math.sqrt(sum(q*q for q in d)); n = [q/r for q in d]
        w = [v1[i]-v2[i] for i in range(3)]; w2 = sum(q*q for q in w); wr = sum(n[i]*w[i] for i in range(3))
        s = sum(v1[i]*v2[i] for i in range(3)) + sum(n[i]*v1[i] for i in range(3))*sum(n[i]*v2[i] for i in range(3))
        return [-(1 + 3*w2 - 6*wr*wr + 0.5*s)*q/r**2 for q in n]
    for _ in range(trials):
        x1, x2, v1, v2 = ([random.gauss(0, 1) for _ in range(3)] for _ in range(4))
        f = F(x1, x2, v1, v2)
        m = lambda p: [-p[0], p[1], p[2]]                                 # mirror x -> -x
        fm = F(m(x1), m(x2), m(v1), m(v2))
        worst = max(worst, max(abs(fm[i] - m(f)[i]) for i in range(3)))
    return worst

def weak_range():
    lam = 0.1973/80.38*1e-15                                             # hbar c / (M_W c^2), metres
    theory = (1/10)**2                                                   # 1/r^2: F(10 lam)/F(lam)
    yuk = math.exp(-9)*(1 + 10)/(1 + 1)/100                               # Yukawa force ratio
    return lam, theory, yuk

# ---------------- Strong force: confinement ----------------
def strong():
    hc, a_s, sigma = 0.1973, 0.3, 0.9                                    # GeV fm, coupling, GeV/fm
    F = lambda r: (4/3)*a_s*hc/r**2 + sigma                              # Cornell potential force
    return F(1.0)/F(0.2), (0.2/1.0)**2, F(2.0)/F(0.2), (0.2/2.0)**2

if __name__ == "__main__":
    print("Electromagnetism, two neutral wires, force / Ampere (positive = currents same way pull):")
    for name, same, opp in em():
        print(f"  {name:42s} same way {same:+.3f}   opposite {opp:+.3f}   (Ampere: +1, -1)")
    print(f"Weak, mirror: largest difference between a configuration's force and its mirror: {mirror_asymmetry():.1e}"
          "   (Wu 1957: beta decay prefers one hand, maximally)")
    lam, th, yk = weak_range()
    print(f"Weak, range: force at 10x the W length ({lam:.2e} m) / at 1x: theory {th:.1e}, measured (Yukawa) {yk:.1e}")
    a, b, c2, d = strong()
    print(f"Strong, confinement: force at 1 fm / 0.2 fm: theory {b:.3f}, measured (Cornell) {a:.3f};"
          f"  at 2 fm: theory {d:.3f}, measured {c2:.3f}")
