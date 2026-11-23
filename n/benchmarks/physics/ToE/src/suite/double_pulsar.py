"""Double Pulsar: pulsar B's spin axis turning, with its partner A moving too.

B's spin is modelled as a tiny ring orbiting B (as in the old test 9); the ring's orbit turns
with B's axis. Centre-of-mass frame: A and B both circle. On the ring and on B, from A:
  Pedro's pull with relative velocity, and
  the spin term from A's motion: a = v x (curl A) - dA/dt at fixed point,
  A = -(G mA / (2 c^2 r)) [vA + n (n.vA)]      (the projection summed over space, 003).
The ring feels the difference (tidal). Einstein: ratio (4 mB + 3 mA) / (3 M) to the normaliser
(3/2) G mA V / (c^2 R^2) used in the old test, where V is the relative speed.
"""
import math

def run(mA, mB, spin, vc=0.01, years=10):
    M = mA + mB; R = 1.0; GM = 1.0
    V = math.sqrt(GM/R); c = V/vc
    for _ in range(20): V = math.sqrt(GM/R*(1 + 3*V*V/c**2))
    om = V/R; GA = GM*mA/M
    xA = lambda t: [-(mB/M)*R*math.cos(om*t), -(mB/M)*R*math.sin(om*t), 0.0]
    vA = lambda t: [(mB/M)*V*math.sin(om*t), -(mB/M)*V*math.cos(om*t), 0.0]
    xB = lambda t: [(mA/M)*R*math.cos(om*t), (mA/M)*R*math.sin(om*t), 0.0]
    vB = lambda t: [-(mA/M)*V*math.sin(om*t), (mA/M)*V*math.cos(om*t), 0.0]
    def potA(x, t):
        d = [x[i]-xA(t)[i] for i in range(3)]; r = math.sqrt(sum(q*q for q in d)); n = [q/r for q in d]
        w = vA(t); nw = sum(n[i]*w[i] for i in range(3))
        return [-(GA/(2*c*c*r))*(w[i] + n[i]*nw) for i in range(3)]
    def force(x, v, t):
        d = [x[i]-xA(t)[i] for i in range(3)]; r = math.sqrt(sum(q*q for q in d)); n = [q/r for q in d]
        w = [v[i]-vA(t)[i] for i in range(3)]; w2 = sum(q*q for q in w); wr = sum(n[i]*w[i] for i in range(3))
        k = -GA/r**2*(1 + 3*w2/c**2 - 6*wr*wr/c**2); a = [k*q for q in n]
        if spin:
            u = vA(t); Bf = [-(GA/(c*c*r**3))*q for q in (u[1]*d[2]-u[2]*d[1], u[2]*d[0]-u[0]*d[2], u[0]*d[1]-u[1]*d[0])]
            vxB = [v[1]*Bf[2]-v[2]*Bf[1], v[2]*Bf[0]-v[0]*Bf[2], v[0]*Bf[1]-v[1]*Bf[0]]
            dt = 1e-4/om; p1 = potA(x, t+dt); p0 = potA(x, t-dt)
            a = [a[i] + vxB[i] - (p1[i]-p0[i])/(2*dt) for i in range(3)]
        return a
    GMeff = GA*(1 + 3*V*V/c**2)
    newt = lambda x, t: [-GMeff*(x[i]-xA(t)[i])/math.sqrt(sum((x[j]-xA(t)[j])**2 for j in range(3)))**3 for i in range(3)]
    T = 2*math.pi/om; aring = R*0.003; GMring = (2*math.pi/(T/13.4))**2*aring**3
    em = 0.05; up = math.sqrt(GMring*(1+em)/(aring*(1-em))); s = [aring*(1-em), 0, 0, 0, up, 0]
    def f(st, t):
        u, du = st[:3], st[3:]; xb, vb = xB(t), vB(t)
        r = math.sqrt(sum(q*q for q in u)); own = [-GMring*q/r**3 for q in u]
        xm = [xb[i]+u[i] for i in range(3)]; vm = [vb[i]+du[i] for i in range(3)]
        pm, pb, nm, nb = force(xm, vm, t), force(xb, vb, t), newt(xm, t), newt(xb, t)
        return du + [own[i] + (pm[i]-pb[i]) - (nm[i]-nb[i]) for i in range(3)]
    steps = int(years*13.4*400); h = years*T/steps; t = 0.0; angs = []; times = []
    for k in range(steps):
        k1 = f(s, t); k2 = f([s[i]+h/2*k1[i] for i in range(6)], t+h/2)
        k3 = f([s[i]+h/2*k2[i] for i in range(6)], t+h/2); k4 = f([s[i]+h*k3[i] for i in range(6)], t+h)
        s = [s[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(6)]; t += h
        if k % 40 == 0:
            x, y, vx, vy = s[0], s[1], s[3], s[4]; r = math.hypot(x, y); hz = x*vy - y*vx
            angs.append(math.atan2(-vx*hz/GMring - y/r, vy*hz/GMring - x/r)); times.append(t)
    a = [angs[0]]
    for q in angs[1:]: a.append(a[-1] + ((q - a[-1] + math.pi) % (2*math.pi) - math.pi))
    n = len(a); mt = sum(times)/n; ma = sum(a)/n
    slope = sum((times[i]-mt)*(a[i]-ma) for i in range(n))/sum((times[i]-mt)**2 for i in range(n))
    return slope/(1.5*GA*V/(c**2*R**2))

if __name__ == "__main__":
    mA, mB = 1.3381, 1.2489; M = mA + mB
    print(f"Einstein target ratio (4 mB + 3 mA)/(3 M) = {(4*mB+3*mA)/(3*M):.4f}")
    print(f"Pedro's pull only, A moving:   {run(mA, mB, 0):.4f}")
    print(f"+ spin term from A's motion:   {run(mA, mB, 1):.4f}")
