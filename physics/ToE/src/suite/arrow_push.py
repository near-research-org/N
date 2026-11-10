"""Pedro's arrow rule (2026-11-04): a spin pointing away from you pushes you; pointing toward you pulls.

Written down: on body i from body j, along the line between them (r_hat from j to i),
    F_i = k G m_i m_j (s_ij . r_hat)/(c r^2) r_hat,
with s_ij the relative arrow. Two readings:
 (a) the arrow is the motion (motion is spin): s_ij . r_hat = dr/dt (receding: push, approaching: pull).
     Odd in time, conserves momentum.
 (b) the arrow is each particle's own spin (like magnets): for matter with randomly pointing spins it
     averages to zero; aligned spins (magnets) push or pull.
Tests of (a): the expanding universe (everything recedes, so everything pushes) and binary pulsars.
"""
import numpy as np, math
from scipy.integrate import solve_ivp
G, c, yr, Mpc, Msun = 6.674e-11, 2.998e8, 3.156e7, 3.0857e22, 1.989e30
rho_unit = 1.878e-26; rho_r0 = 4.645e-31*1.6918; zs = 1090.0; wb = 0.0224
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
kk = (d["zHD"] > 0.01) & (d["IS_CALIBRATOR"] == 0); zsn, musn, esn = d["zHD"][kk], d["MU_SH0ES"][kk], d["MU_SH0ES_ERR_DIAG"][kk]

# (a) in the expansion: receding at dr/dt = H d, the push is k G rho H/(c d) per mass; over the reach L = c t
# the ball sum gives +(4 pi G/3) rho k (H L/c) x, so  a''/a = -(4 pi G/3)[rho_m (1 - k H t) + 2 rho_r]
def run(wm, k):
    rm = wm*rho_unit
    def rhs(sv, y):
        la, h = y; t = math.exp(sv); a = math.exp(la)
        acc = -(4*math.pi*G/3)*(rm/a**3*(1 - k*h) + 2*rho_r0/a**4)
        return [h, h + t*t*acc - h*h]
    ai = 1e-5; Hi = math.sqrt(8*math.pi*G/3*(rm/ai**3 + rho_r0/ai**4))
    aeq = rho_r0/rm; x_ = ai/aeq
    ti = (2/(3*math.sqrt(8*math.pi*G/3*rm)))*aeq**1.5*((x_ - 2)*math.sqrt(x_ + 1) + 2)
    hit = lambda sv, y: y[0]; hit.terminal = True
    sol = solve_ivp(rhs, (math.log(ti), math.log(1e21)), [math.log(ai), ti*Hi], events=hit, rtol=1e-11, atol=1e-13, dense_output=True)
    if not len(sol.t_events[0]): return None
    t0 = math.exp(sol.t_events[0][0]); h0 = sol.y_events[0][0][1]
    st = np.linspace(math.log(ti), math.log(t0), 40001); Y = sol.sol(st); A = np.exp(Y[0]); ts = np.exp(st); la = Y[0]
    f = c*ts/A; cum = np.concatenate([[0], np.cumsum(0.5*(f[1:] + f[:-1])*np.diff(st))])
    D = lambda a: cum[-1] - float(np.interp(math.log(a), la, cum))
    R = wb*31500*(2.7255/2.7)**-4*A; g = f/np.sqrt(3*(1 + R))
    rcum = np.concatenate([[0], np.cumsum(0.5*(g[1:] + g[:-1])*np.diff(st))])
    rs = c*ti/ai/math.sqrt(3)*2 + float(np.interp(math.log(1/(1+zs)), la, rcum))
    lA = math.pi*D(1/(1+zs))/rs
    Dl = np.array([D(1/(1+z)) for z in zsn])*(1+zsn)/Mpc
    off = musn - (5*np.log10(Dl) + 25); w = 1/esn**2; sh = np.sum(w*off)/np.sum(w); chi = np.sum(w*(off - sh)**2)
    # deceleration today: q = -a a''/a'^2 = -(t^2 acc)/h^2
    acc0 = -(4*math.pi*G/3)*(rm*(1 - k*h0) + 2*rho_r0)
    return dict(age=t0/yr/1e9, H0=h0/t0*Mpc/1e3, h0=h0, lA=lA, chi=chi, q0=-(t0*t0*acc0)/h0**2)

print("(a) arrow = motion, in the expansion, unseen matter (omega_m = 0.143), NO Lambda")
print("    k      age Gyr   H0     H0 t0   decel q0   l_A     SN chi^2")
for k in (0.0, 1.0, 1.5, 2.0, 2.5, 3.0):
    r = run(0.143, k)
    if r is None: print(f"   {k:4.1f}   never reaches today"); continue
    print(f"   {k:4.1f}   {r['age']:6.2f}   {r['H0']:6.1f}  {r['h0']:.3f}   {r['q0']:+.2f}      {r['lA']:6.1f}   {r['chi']:5.0f}")
print("   measured: 13.8 | 67-73 | 0.95 | -0.55 | 301.5 | best 681")

# (a) in a binary pulsar: power fed in, mu k G M <(dr/dt)^2 / r^2>/c, against the measured loss (= Einstein's, to 0.2%)
M = 2.828*Msun; mu = (1.4398*1.3886/2.828)*Msun; Pb = 27906.98; e = 0.6171
a = (G*M*Pb**2/(4*math.pi**2))**(1/3); n = 2*math.pi/Pb
Ms = np.linspace(0, 2*math.pi, 200001)[:-1]; E = Ms.copy()
for _ in range(50): E = E - (E - e*np.sin(E) - Ms)/(1 - e*np.cos(E))
r = a*(1 - e*np.cos(E)); rdot = a*e*np.sin(E)*n/(1 - e*np.cos(E))
P_arrow = mu*G*M*np.mean(rdot**2/r**2)/c
f_e = (1 + 73/24*e**2 + 37/96*e**4)/(1 - e*e)**3.5
P_GR = 32/5*G**4*M**3*mu**2/(c**5*a**5)*f_e
print(f"\n(a) Hulse-Taylor: the arrow rule feeds the orbit {P_arrow/P_GR:.1e} times the energy Einstein's radiation removes (k = 1)")
print(f"    the measured shrinking matches Einstein to 0.2%, so k < {0.002*P_GR/P_arrow:.0e} for orbital motion")
