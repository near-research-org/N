"""Does the whole universe slow down? Supernova distances (Pantheon+, same 1580 rows and same
diagonal-error fit as cosmology.py) against growth laws size ~ age^n.
n = 1: the whole keeps pace (one unit per tick, what the births' product does).
n < 1: the whole slows.  n > 1: the whole speeds up.
Also: size ~ number of balls, pi(t) ~ t/ln t, at an age of 2^128 ticks."""
import math, sys
path = sys.argv[1]
rows = [l.split() for l in open(path) if l.strip()]
h = rows[0]; iz, im, ie, ic = (h.index(k) for k in ("zHD", "MU_SH0ES", "MU_SH0ES_ERR_DIAG", "IS_CALIBRATOR"))
data = [(float(r[iz]), float(r[im]), float(r[ie])) for r in rows[1:] if float(r[iz]) > 0.01 and float(r[ic]) == 0]
c = 299792.458
def chi2(dl_unit):
    off = [(m - (5*math.log10(c*dl_unit(z)) + 25), 1/e**2) for z, m, e in data]
    sw = sum(w for _, w in off); s = sum(o*w for o, w in off)/sw
    return sum(w*(o - s)**2 for o, w in off), 10**(-s/5)
def power(n):
    if abs(n - 1) < 1e-12: return lambda z: (1+z)*math.log(1+z)
    k = (1-n)/n
    return lambda z: (1+z)*(1 - (1+z)**(-k))/k
print(f"supernovae used: {len(data)}")
for n in (0.5, 2/3, 0.9, 1 - 1/(128*math.log(2)), 1.0, 1.1, 1.25, 1.5, 2.0):
    x, H0 = chi2(power(n)); print(f"  size ~ age^{n:.4f}: chi^2 = {x:8.1f}, H0 = {H0:.1f}")
best = min((chi2(power(0.8 + 0.001*i))[0], 0.8 + 0.001*i) for i in range(1, 1500))
print(f"best power: n = {best[1]:.3f}, chi^2 = {best[0]:.1f}")
# size ~ t/ln t with t0 = 2^128 ticks: solve (t/ln t)/(t0/ln t0) = 1/(1+z), integrate dt/a
L0 = 128*math.log(2)
def ball_count(z, steps=400):
    # x = t/t0; a(x) = x * L0/(L0 + ln x); find x_e with a = 1/(1+z)
    a = lambda x: x*L0/(L0 + math.log(x))
    lo, hi = 1e-6, 1.0
    for _ in range(80):
        mid = (lo+hi)/2
        if a(mid) < 1/(1+z): lo = mid
        else: hi = mid
    xe = (lo+hi)/2; hstep = (1-xe)/steps
    I = sum((1/a(xe + (i+0.5)*hstep))*hstep for i in range(steps))
    H0t0 = 1 - 1/L0          # (da/dt)/a at x = 1, in units of 1/t0
    return (1+z)*I*H0t0
x, H0 = chi2(ball_count); print(f"  size ~ number of balls (t/ln t, age 2^128 ticks): chi^2 = {x:.1f}, H0 = {H0:.1f}")
print("recorded in cosmology.txt: coasting 773, standard with dark energy 681, matter only 1331")
