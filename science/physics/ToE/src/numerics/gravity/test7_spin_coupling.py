# Test 7 again, with one addition: the two bodies' motions couple directly (motion is spin).
# Pedro's rule (relative velocities only) misses frame dragging by exactly a quarter. The candidate
# missing piece is the direct coupling of the two motions, the gravitational form of the Darwin
# interaction between moving charges:
#     L_spin = -(lam * G * m1 * m2 / (2 r c^2)) * [ v1.v2 + (n.v1)(n.v2) ]
# For a steadily spinning source this acts like a magnetic force on the test body:
#     a = v x B,   B = sum over source chunks of  -lam * G * dm * (w x d) / (c^2 r^3),  d = x - y.
# lam = 1 is the coefficient read off Einstein-Infeld-Hoffmann; nothing is fitted.
import math, importlib.util, sys
spec = importlib.util.spec_from_file_location("t7", "test7_frame_dragging.py")
t7 = importlib.util.module_from_spec(spec)
_stdout = sys.stdout; sys.stdout = open("/dev/null", "w"); spec.loader.exec_module(t7); sys.stdout = _stdout
G, c, elems, dot = t7.G, t7.c, t7.elems, t7.dot
def cross(p, q): return (p[1]*q[2]-p[2]*q[1], p[2]*q[0]-p[0]*q[2], p[0]*q[1]-p[1]*q[0])
def spin_coupling_accel(x, v, lam):
    B = [0.0, 0.0, 0.0]
    for y, w, dm in elems:
        d = (x[0]-y[0], x[1]-y[1], x[2]-y[2]); r = math.sqrt(dot(d, d))
        wxd = cross(w, d); k = -lam*G*dm/(c*c*r**3)
        B[0] += k*wxd[0]; B[1] += k*wxd[1]; B[2] += k*wxd[2]
    return cross(v, B)
def node_rate(lam, npts=36):
    W = (0.0, -math.sin(t7.inc), math.cos(t7.inc)); tot = 0.0
    for p in range(npts):
        u = (p+.5)*2*math.pi/npts
        x = (t7.a*math.cos(u), t7.a*math.sin(u)*math.cos(t7.inc), t7.a*math.sin(u)*math.sin(t7.inc))
        v = (-t7.V*math.sin(u), t7.V*math.cos(u)*math.cos(t7.inc), t7.V*math.cos(u)*math.sin(t7.inc))
        a1 = t7.spin_linear_accel(x, v, "yours")
        a2 = spin_coupling_accel(x, v, lam) if lam else (0.0, 0.0, 0.0)
        acc = (a1[0]+a2[0], a1[1]+a2[1], a1[2]+a2[2])
        tot += t7.a*math.sin(u)*dot(acc, W)/(t7.a*t7.V*math.sin(t7.inc))
    return tot/npts
mas = 180/math.pi*3600e3*3.156e7
E = t7.node_rate("einstein")
for lam in [0, 1]:
    r = node_rate(lam)
    print(f"Pedro's rule + spin coupling (lam={lam}): {r*mas:7.3f} mas/yr = {r/E:.4f} x Einstein")
print(f"Einstein (same code): {E*mas:7.3f} mas/yr")
