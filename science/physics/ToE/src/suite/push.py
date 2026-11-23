"""Pedro's pull in the expanding universe: receding matter pulls less, and far enough away it pushes.

Speed factor (1 + 3 w^2/c^2 - 6 w_r^2/c^2); for matter receding with the expansion, w = H d along the
line between, so the factor is 1 - 3 H^2 d^2/c^2. Sum over the universe's reach L (the birth rule:
L = c x age) around a centre:
   pull part:  -(4 pi G/3) rho x   (shell theorem)
   push part:  +3 G rho H^2/c^2 * integral of (x - y)/|x - y| over the ball  =  +4 pi G rho (H L/c)^2 x
so  a''/a = -(4 pi G/3) [ rho_m (1 - 3 (H t)^2) + 2 rho_r ]   with L = c t, no Lambda.
Integrate from z = 1e5 (radiation era) and test against the same data as before.
"""
import numpy as np, math
from scipy.integrate import solve_ivp
G, c, yr, Mpc = 6.674e-11, 2.998e8, 3.156e7, 3.0857e22
rho_unit = 1.878e-26; rho_r0 = 4.645e-31*1.6918; T0 = 2.348e-4; zs = 1090.0; wb = 0.0224
d = np.genfromtxt("data/pantheon_plus.dat", names=True, dtype=None, encoding=None)
k = (d["zHD"] > 0.01) & (d["IS_CALIBRATOR"] == 0); zsn, musn, esn = d["zHD"][k], d["MU_SH0ES"][k], d["MU_SH0ES_ERR_DIAG"][k]

# check the ball integral: int over |y| < L of (x-y)/|x-y| d^3y  ~  (4 pi/3) L^2 x  for |x| << L
rng = np.random.default_rng(3); Y = rng.uniform(-1, 1, (2_000_000, 3)); Y = Y[(Y**2).sum(1) < 1]
x = np.array([0.05, 0, 0]); S = x - Y; F = (S/np.linalg.norm(S, axis=1)[:, None]).mean(0)*(4*math.pi/3)
print(f"ball integral check (L = 1, x = 0.05): {F[0]:.4f}  vs (4 pi/3) L^2 x = {4*math.pi/3*0.05:.4f}")

def run(wm, push=1.0, wL=0.0):
    rm, rL = wm*rho_unit, wL*rho_unit
    def rhs(sv, y):
        la, h = y; t = math.exp(sv); a = math.exp(la)
        acc = -(4*math.pi*G/3)*(rm/a**3*(1 - 3*push*h*h) + 2*rho_r0/a**4) + 8*math.pi*G*rL/3
        return [h, h + t*t*acc - h*h]
    ai = 1e-5; Hi = math.sqrt(8*math.pi*G/3*(rm/ai**3 + rho_r0/ai**4 + rL))
    # radiation+matter era time at ai (exact for flat rad+matter)
    aeq = rho_r0/rm; x_ = ai/aeq
    ti = (2/(3*math.sqrt(8*math.pi*G/3*rm)))*aeq**1.5*((x_ - 2)*math.sqrt(x_ + 1) + 2)
    hit = lambda sv, y: y[0]; hit.terminal = True
    sol = solve_ivp(rhs, (math.log(ti), math.log(1e20)), [math.log(ai), ti*Hi], events=hit, rtol=1e-11, atol=1e-13, dense_output=True)
    if not len(sol.t_events[0]): return None
    t0 = math.exp(sol.t_events[0][0]); h0 = sol.y_events[0][0][1]; H0 = h0/t0*Mpc/1e3
    st = np.linspace(math.log(ti), math.log(t0), 40001); Y2 = sol.sol(st); A = np.exp(Y2[0]); ts = np.exp(st)
    f = c*ts/A                                         # c dt/a per dln t
    cum = np.concatenate([[0], np.cumsum(0.5*(f[1:] + f[:-1])*np.diff(st))])
    la = Y2[0]
    D_of_a = lambda a: cum[-1] - float(np.interp(math.log(a), la, cum))
    R = wb*31500*(2.7255/2.7)**-4*A; g = f/np.sqrt(3*(1 + R))
    rcum = np.concatenate([[0], np.cumsum(0.5*(g[1:] + g[:-1])*np.diff(st))])
    rs0 = c*ti/ai/math.sqrt(3)*2                       # sound horizon before ai (radiation era, R small): 2 c_s t/a
    rs = rs0 + float(np.interp(math.log(1/(1+zs)), la, rcum))
    lA = math.pi*D_of_a(1/(1+zs))/rs
    tr = float(np.exp(np.interp(math.log(1/(1+zs)), la, st)))
    Dl = np.array([D_of_a(1/(1+z)) for z in zsn])*(1+zsn)/Mpc
    off = musn - (5*np.log10(Dl) + 25); w = 1/esn**2; sh = np.sum(w*off)/np.sum(w); chi = np.sum(w*(off - sh)**2)
    q0 = -(1 + t0*t0*(-(4*math.pi*G/3)*(rm*(1 - 3*push*h0*h0) + 2*rho_r0) + 8*math.pi*G*rL/3)/h0**2 - 1/h0) if False else None
    return dict(age=t0/yr/1e9, H0=H0, h0=h0, lA=lA, tr=tr/yr/1e3, chi=chi)

print("\ncontents (omega_m) and rule -> [age Gyr | H0 | H0 t0 | CMB kyr | l_A | SN chi^2]")
for name, kw in (("standard: unseen matter + constant Lambda", dict(wm=0.143, push=0.0, wL=0.313)),
                 ("Pedro's pull, unseen matter, NO Lambda", dict(wm=0.143)),
                 ("Pedro's pull, visible matter only, NO Lambda", dict(wm=wb)),
                 ("Newton/Einstein, unseen matter, no Lambda", dict(wm=0.143, push=0.0))):
    r = run(**kw)
    if r is None: print(f"  {name}: never reaches today's size"); continue
    print(f"  {name}:\n     {r['age']:6.2f} | {r['H0']:5.1f} | {r['h0']:.3f} | {r['tr']:6.0f} | {r['lA']:6.1f} | {r['chi']:5.0f}")
print("  measured: 13.8 (standard) | 67-73 | 0.95 | 380 | 301.5 | best 681")
