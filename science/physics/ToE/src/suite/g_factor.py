"""The electron's g from the lock.

Lock at rest: the charge moves at c around a loop (its wobble), held by a central pull
V = k r^n (the pull of everything else; its shape is the unknown). Units c = hbar = e = 1.
Fix the spin S = L = 1/2 and the rest energy E = m = 1. Measure the magnetic moment
mu = (1/2) <x v_y - y v_x> and report g = 2 m mu / (e S).

Prediction for a circular loop: moving at c, the motion balances the pull when p c = n V,
so E = p c (1 + 1/n), R = S/p, mu = c R / 2, and g = (n + 1)/n.
  n = 1  (a pull that does not fall with distance)  ->  g = 2
  n -> infinity (a rigid ring)                      ->  g = 1  (the naive loop)
"""
import math

def run(n, kick=0.0, turns=40, steps=4000):
    T = n/(n + 1); p0 = T; R = 0.5/p0; k = (1/(n + 1))/R**n           # circular loop, E = 1, L = 1/2
    x, y, px, py = R, 0.0, kick*p0, p0                                  # kick: a radial push
    def f(s):
        x, y, px, py = s; r = math.hypot(x, y); p = math.hypot(px, py)
        F = -k*n*r**(n - 1)
        return [px/p, py/p, F*x/r, F*y/r]
    s = [x, y, px, py]; h = 2*math.pi*R/steps; acc = 0.0; tot = 0.0
    for _ in range(turns*steps):
        k1 = f(s); k2 = f([s[i]+h/2*k1[i] for i in range(4)])
        k3 = f([s[i]+h/2*k2[i] for i in range(4)]); k4 = f([s[i]+h*k3[i] for i in range(4)])
        s = [s[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(4)]
        v = f(s); acc += 0.5*(s[0]*v[1] - s[1]*v[0])*h; tot += h
    x, y, px, py = s
    E = math.hypot(px, py) + k*math.hypot(x, y)**n; L = x*py - y*px
    mu = acc/tot
    return 2*E*mu/L

if __name__ == "__main__":
    print("shape of the pull V ~ r^n     g (circular)   g (kicked 5%)   g (kicked 20%)   prediction (n+1)/n")
    for n in (0.5, 1.0, 2.0, 4.0, 16.0):
        g0, g1, g2 = run(n), run(n, 0.05), run(n, 0.20)
        print(f"   n = {n:5.1f}                    {g0:.5f}        {g1:.5f}         {g2:.5f}          {(n+1)/n:.5f}")
    print("measured: electron 2.00231930436, muon 2.00233184, both about 2")
