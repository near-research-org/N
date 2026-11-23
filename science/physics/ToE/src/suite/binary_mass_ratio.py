"""Two comparable masses with the spin term: does the periastron turn stay mass-ratio free?

Relative coordinates, G = M = 1, reduced mass ratio eta = m1 m2 / M^2.
  Pedro's pull (relative velocity only)            -> mass-ratio free by construction
  spin term, L = eta (v^2 + rdot^2) / (2 r c^2)   -> the Darwin form in the centre-of-mass frame
  speed term, L = -3 eta v^4 / (8 c^2)            -> inertia that grows with absolute speed
Einstein: the turn per orbit is 6 pi M / (c^2 a (1 - e^2)) for every eta.
"""
import math, sys

def accel(x, v, c, eta, spin, speed):
    r = math.hypot(*x); rd = (x[0]*v[0] + x[1]*v[1])/r; v2 = v[0]**2 + v[1]**2
    xv = r*rd
    k = -(1 + 3*v2/c**2 - 6*rd*rd/c**2)/r**3
    base = [k*x[0], k*x[1]]
    f = spin*eta/(2*c*c); g = speed*(-3*eta/(2*c*c))
    dLdx = [f*(-v2*x[i]/r**3 + 2*xv*v[i]/r**3 - 3*xv*xv*x[i]/r**5) for i in range(2)]
    a = base[:]
    for _ in range(4):                       # corrections are O(1/c^2): fixed point converges fast
        xa = x[0]*a[0] + x[1]*a[1]; va = v[0]*a[0] + v[1]*a[1]
        dpD = [f*(2*a[i]/r - 2*v[i]*rd/r**2 + 2*((v2 + xa)*x[i] + xv*v[i])/r**3
                  - 6*xv*x[i]*rd/r**4) for i in range(2)]
        dpK = [g*(2*va*v[i] + v2*a[i]) for i in range(2)]
        a = [base[i] + dLdx[i] - dpD[i] - dpK[i] for i in range(2)]
    return a

def turn(eta, spin, speed, c=120.0, e=0.3, n=5000, orbits=3):
    rp = 1 - e; vp = math.sqrt((1 + e)/rp)
    s = [rp, 0.0, 0.0, vp]; h = 2*math.pi/n
    def f(s):
        a = accel(s[:2], s[2:], c, eta, spin, speed); return [s[2], s[3], a[0], a[1]]
    def step(s, h):
        k1 = f(s); k2 = f([s[j]+h/2*k1[j] for j in range(4)])
        k3 = f([s[j]+h/2*k2[j] for j in range(4)]); k4 = f([s[j]+h*k3[j] for j in range(4)])
        return [s[j]+h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]) for j in range(4)]
    rdot = lambda s: s[0]*s[2] + s[1]*s[3]
    ang = []; prd = -1.0; prev = s
    for _ in range(n*orbits + n//2):
        s = step(s, h); rd = rdot(s)
        if prd < 0 <= rd:                    # periapsis inside this step: locate it by secant
            t0, f0, t1, f1 = 0.0, prd, h, rd
            for _ in range(8):
                if f1 == f0: break
                t2 = t1 - f1*(t1 - t0)/(f1 - f0); t0, f0 = t1, f1
                t1 = t2; f1 = rdot(step(prev, t1))
            q = step(prev, t1); ang.append(math.atan2(q[1], q[0]))
        prd = rd; prev = s
    d = [(ang[i+1]-ang[i]+math.pi) % (2*math.pi) - math.pi for i in range(len(ang)-1)]
    return (sum(d)/len(d))/(6*math.pi/(c**2*(1 - e*e)))

if __name__ == "__main__":
    print("periastron turn / Einstein, for mass ratios eta = 0, 0.16 (1:0.25), 0.25 (equal)")
    for label, spin, speed in (("Pedro's pull only        ", 0, 0),
                               ("+ spin term              ", 1, 0),
                               ("+ spin term + speed term ", 1, 1)):
        vals = [turn(eta, spin, speed) for eta in (0.0, 0.16, 0.25)]
        print(label + "  ".join(f"{x:.4f}" for x in vals))
