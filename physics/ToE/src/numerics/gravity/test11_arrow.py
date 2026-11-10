"""Test 11 again: orbit shrinking (Hulse-Taylor), what it needs.

(a) Pedro's rule only has even powers of velocity (w^2, w_r^2; the motion coupling v1.v2 too).
    Running time backward (v -> -v) gives the same equations, so any shrinking orbit run
    backward would be a growing one. Check: run forward, flip velocities, run back.
(b) Add one instantaneous term that is odd in time (Damour-Deruelle 2.5PN, harmonic gauge).
    It depends only on the present positions and velocities, no delay. Check that it gives
    Peters-Mathews shrinking, including the dependence on eccentricity.
Units: G = M = 1 (M = m1 + m2), relative coordinates.
"""
import math

def pedro(x, v, c):
    r = math.hypot(*x); n = (x[0]/r, x[1]/r)
    w2 = v[0]**2 + v[1]**2; wr = n[0]*v[0] + n[1]*v[1]
    k = -(1 + 3*w2/c**2 - 6*wr*wr/c**2)/r**2
    return [k*n[0], k*n[1]]

def odd(x, v, c, eta, K):
    """2.5PN radiation-reaction acceleration, scaled by K so it shows in few orbits."""
    r = math.hypot(*x); n = (x[0]/r, x[1]/r)
    v2 = v[0]**2 + v[1]**2; rd = n[0]*v[0] + n[1]*v[1]
    pre = K*(8/5)*eta/(c**5*r**3)
    A = rd*(18*v2 + (2/3)/r - 25*rd*rd); B = 6*v2 - 2/r - 15*rd*rd
    return [pre*(A*n[i] - B*v[i]) for i in range(2)]

def run(x, v, h, steps, acc):
    s = [x[0], x[1], v[0], v[1]]
    def f(s):
        a = acc(s[:2], s[2:]); return [s[2], s[3], a[0], a[1]]
    out = []
    for i in range(steps):
        k1 = f(s); k2 = f([s[j]+h/2*k1[j] for j in range(4)])
        k3 = f([s[j]+h/2*k2[j] for j in range(4)]); k4 = f([s[j]+h*k3[j] for j in range(4)])
        s = [s[j]+h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]) for j in range(4)]
        out.append(s)
    return out

c = 60.0; eta = 0.24
# (a) reversibility of Pedro's rule
e = 0.6; rp = 1-e; vp = math.sqrt((1+e)/rp)
T = 2*math.pi; n = 4000; h = T/n
fwd = run((rp, 0), (0, vp), h, 20*n, lambda x, v: pedro(x, v, c))
xe, ve = fwd[-1][:2], fwd[-1][2:]
back = run(xe, (-ve[0], -ve[1]), h, 20*n, lambda x, v: pedro(x, v, c))
err = math.hypot(back[-1][0]-rp, back[-1][1])
print(f"(a) Pedro's rule, 20 orbits forward then velocities flipped: returns to start within {err:.1e}")
print("    so no orbit can shrink under it, or under any force even in velocity.\n")

# (b) odd term: measured shrink rate vs Peters-Mathews
K = 4800
print("(b) add the instantaneous odd term (scaled by K = 4800 to show in 10 orbits)")
print("     e     measured da/dt     Peters-Mathews     ratio")
for e in (0.0, 0.3, 0.6):
    a0 = 1.0; rp = a0*(1-e); vp = math.sqrt((1+e)/rp)
    T = 2*math.pi*a0**1.5; n = 6000; h = T/n; orbits = 10
    path = run((rp, 0), (0, vp), h, orbits*n, lambda x, v: pedro(x, v, c) + [0, 0] if False else
               [p+q for p, q in zip(pedro(x, v, c), odd(x, v, c, eta, K))])
    def semi(s):
        r = math.hypot(s[0], s[1]); E = 0.5*(s[2]**2+s[3]**2) - 1/r
        return -1/(2*E)
    a1 = sum(semi(s) for s in path[:n])/n; a2 = sum(semi(s) for s in path[-n:])/n
    meas = (a2-a1)/((orbits-1)*T)
    f = (1 + 73/24*e**2 + 37/96*e**4)/(1-e*e)**3.5
    peters = -K*(64/5)*eta/(c**5*a0**3)*f
    print(f"    {e:.1f}   {meas:+.4e}       {peters:+.4e}       {meas/peters:.3f}")
