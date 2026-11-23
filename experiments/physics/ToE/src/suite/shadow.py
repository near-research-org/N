"""Strong field: the black-hole shadow under Pedro's pull, light as locked spins at c.

Light moves at c; only its direction turns, by the part of the pull across its motion:
  a = -(GM/r^2)(1 + 3 - 6 (n.u)^2) n,   du/dt = (a - (a.u) u)/c.
Fire light from far away at impact parameter b; find the largest b that is captured.
Einstein: photon sphere 3 GM/c^2, capture below b = sqrt(27) GM/c^2 = 5.196.
EHT: Sgr A* ring 51.8 +- 2.3 uas against Einstein ~50; M87* 42 +- 3 against ~40.
"""
import math

def fate(b, rmin_capture=0.05, x0=-60.0):
    x, y, ux, uy = x0, b, 1.0, 0.0
    h = 0.002
    def f(s):
        x, y, ux, uy = s; r = math.hypot(x, y); nx, ny = x/r, y/r
        k = -(4 - 6*(nx*ux + ny*uy)**2)/r**2
        ax, ay = k*nx, k*ny; au = ax*ux + ay*uy
        return [ux, uy, ax - au*ux, ay - au*uy]
    s = [x, y, ux, uy]; t = 0.0
    while t < 400:
        r = math.hypot(s[0], s[1]); hh = h*min(1.0, r**1.5)
        k1 = f(s); k2 = f([s[i]+hh/2*k1[i] for i in range(4)])
        k3 = f([s[i]+hh/2*k2[i] for i in range(4)]); k4 = f([s[i]+hh*k3[i] for i in range(4)])
        s = [s[i]+hh/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(4)]
        n = math.hypot(s[2], s[3]); s[2] /= n; s[3] /= n; t += hh
        r = math.hypot(s[0], s[1])
        if r < rmin_capture: return "captured"
        if r > 80: return "escaped"
    return "orbiting"

if __name__ == "__main__":
    lo, hi = 0.5, 12.0
    print("b = 0.5:", fate(0.5), "  b = 12:", fate(12.0))
    for _ in range(40):
        mid = (lo + hi)/2
        if fate(mid) == "escaped": hi = mid
        else: lo = mid
    bc = (lo + hi)/2
    print(f"capture below b = {bc:.4f} GM/c^2;  Einstein {math.sqrt(27):.4f};  ratio {bc/math.sqrt(27):.4f}")
    print(f"circular light orbit: 4 GM/c^2 (Einstein 3 GM/c^2)")
