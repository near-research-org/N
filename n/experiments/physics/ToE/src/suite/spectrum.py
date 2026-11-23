"""Every hadron mass in the checker from the force rules, fitted on a few, predicted for the rest.

Mesons (quark + antiquark): the pair pull (1/r^2 force -> -4 a_s/(3r)) plus the holding pull (constant force ->
sigma r), solved as waves (whole turns), with the magnet rule's spin terms (spin-spin on overlap, spin-orbit
including the moving clocks' Thomas term, tensor) at first order (Barnes, Godfrey, Swanson 2005 forms).
Baryons (three quarks): masses plus the magnet rule between every pair, kappa s_i.s_j/(m_i m_j).
Parameters are fitted on a TRAINING set; every other hadron is a prediction. Pions, kaons' pseudoscalar
partners eta and eta' are left open: they are far lighter than any quark-pair picture (the hand's
near-symmetry, open).
"""
import json, math, os
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
# id: (quark1, quark2, n, L, S, J, measured MeV)   radial n = 1, 2, ...
MES = {
 "pdg.m009m0": ("n", "n", 1, 0, 1, 1, 775.26), "pdg.m001m": ("n", "n", 1, 0, 1, 1, 782.66), "pdg.m004m": ("s", "s", 1, 0, 1, 1, 1019.46),
 "pdg.s010m": ("n", "s", 1, 0, 0, 0, 493.68), "pdg.s011m": ("n", "s", 1, 0, 0, 0, 497.61),
 "pdg.m018m1": ("n", "s", 1, 0, 1, 1, 891.88), "pdg.m018m2": ("n", "s", 1, 0, 1, 1, 895.56),
 "pdg.m011m": ("n", "n", 1, 1, 0, 1, 1229.5), "pdg.m005m": ("n", "n", 1, 1, 1, 2, 1275.4), "pdg.m008m": ("n", "n", 1, 1, 1, 1, 1281.8),
 "pdg.m012m0": ("n", "n", 1, 1, 1, 2, 1318.2), "pdg.m028mx": ("n", "s", 1, 1, 0, 1, 1255.8), "pdg.m064m": ("n", "s", 1, 1, 1, 1, 1402.5),
 "pdg.m022m1": ("n", "s", 1, 1, 1, 2, 1427.3), "pdg.m022m4": ("n", "s", 1, 1, 1, 2, 1432.4),
 "pdg.m015m": ("n", "n", 1, 2, 1, 3, 1688.8), "pdg.m016m": ("n", "n", 1, 3, 1, 4, 2018.4), "pdg.m060m": ("n", "s", 1, 2, 1, 3, 1778.9),
 "pdg.m035m": ("n", "s", 1, 3, 1, 4, 2048.2),
 "pdg.s031m": ("c", "n", 1, 0, 0, 0, 1869.66), "pdg.s032m": ("c", "n", 1, 0, 0, 0, 1864.84), "pdg.m061m": ("c", "n", 1, 0, 1, 1, 2006.86),
 "pdg.m062m": ("c", "n", 1, 0, 1, 1, 2010.27), "pdg.s034m": ("c", "s", 1, 0, 0, 0, 1968.35), "pdg.s074m": ("c", "s", 1, 0, 1, 1, 2112.2),
 "pdg.m172m": ("c", "s", 1, 1, 1, 0, 2317.8), "pdg.m173m": ("c", "s", 1, 1, 1, 1, 2459.5), "pdg.m121m": ("c", "s", 1, 1, 0, 1, 2535.1),
 "pdg.m148m": ("c", "s", 1, 1, 1, 2, 2569.1),
 "pdg.s041m": ("b", "n", 1, 0, 0, 0, 5279.41), "pdg.s042m": ("b", "n", 1, 0, 0, 0, 5279.72), "pdg.s085m": ("b", "n", 1, 0, 1, 1, 5324.75),
 "pdg.s086m": ("b", "s", 1, 0, 0, 0, 5366.93), "pdg.s087m": ("b", "s", 1, 0, 1, 1, 5415.4), "pdg.s091m": ("b", "c", 1, 0, 0, 0, 6274.47),
 "pdg.m026m": ("c", "c", 1, 0, 0, 0, 2984.1), "pdg.m070m": ("c", "c", 1, 0, 1, 1, 3096.9), "pdg.m056m": ("c", "c", 1, 1, 1, 0, 3415.5),
 "pdg.m055m": ("c", "c", 1, 1, 1, 1, 3510.7), "pdg.m144m": ("c", "c", 1, 1, 0, 1, 3525.4), "pdg.m057m": ("c", "c", 1, 1, 1, 2, 3556.2),
 "pdg.m059m": ("c", "c", 2, 0, 0, 0, 3637.8), "pdg.m071m": ("c", "c", 2, 0, 1, 1, 3686.1), "pdg.m053m": ("c", "c", 1, 2, 1, 1, 3773.7),
 "pdg.m171m": ("b", "b", 1, 0, 0, 0, 9398.7), "pdg.m049m": ("b", "b", 1, 0, 1, 1, 9460.4), "pdg.m076m": ("b", "b", 1, 1, 1, 0, 9859.4),
 "pdg.m077m": ("b", "b", 1, 1, 1, 1, 9892.8), "pdg.m078m": ("b", "b", 1, 1, 1, 2, 9912.2), "pdg.m052m": ("b", "b", 2, 0, 1, 1, 10023.4),
 "pdg.m079m": ("b", "b", 2, 1, 1, 0, 10232.5), "pdg.m080m": ("b", "b", 2, 1, 1, 1, 10255.5), "pdg.m081m": ("b", "b", 2, 1, 1, 2, 10268.7),
 "pdg.m048m": ("b", "b", 3, 0, 1, 1, 10355.1), "pdg.m047m": ("b", "b", 4, 0, 1, 1, 10579.4),
}
hc = 197.327
def levels(mu, L, V, nmax, R=12.0, N=1500):
    r = np.linspace(R/N, R, N); h = r[1] - r[0]          # fm
    k = hc**2/(2*mu)                                     # MeV fm^2
    d = 2*k/h**2 + k*L*(L + 1)/r**2 + V(r); e = -k/h**2*np.ones(N - 1)
    w, v = eigh_tridiagonal(d, e, select="i", select_range=(0, nmax - 1))
    return r, w, v/np.sqrt(h)
def ST(L, S, J):
    if S == 0 or L == 0: return 0.0, 0.0
    LS = (J*(J + 1) - L*(L + 1) - 2)/2
    S12 = {L - 1: -2*(L + 1)/(2*L - 1), L: 2.0, L + 1: -2*L/(2*L + 3)}[J]
    return LS, S12/6
def meson(p, q1, q2, n, L, S, J):
    m = dict(n=p[0], s=p[1], c=p[2], b=p[3]); a, sig, ss, C = p[4], p[5], p[6], p[7]
    m1, m2 = m[q1], m[q2]; mu = m1*m2/(m1 + m2); sg = sig*1000/hc   # sigma GeV^2 -> MeV/fm
    V = lambda r: -4*a/3*hc/r + sg*r
    r, w, v = levels(mu, L, V, n)
    u2 = v[:, n - 1]**2
    E = w[n - 1]
    sw = ss                                                 # smearing width, fm^-1
    delta = (sw/math.sqrt(math.pi))**3*np.exp(-(sw*r)**2)
    rho = u2/(4*math.pi*r**2)                               # |psi|^2
    SS = 0.25 if S == 1 else -0.75
    dr = r[1] - r[0]
    Ess = 32*math.pi*a/(9*m1*m2)*hc**3*np.sum(rho*delta*4*math.pi*r**2)*dr*SS
    LS, T = ST(L, S, J)
    i3 = np.sum(u2/r**3)*dr; i1 = np.sum(u2/r)*dr
    Els = (2*a*hc*i3*hc**2 - sg/2*i1*hc**2)/(m1*m2)*LS
    Et = 4*a*hc*hc**2/(m1*m2)*i3*T
    return m1 + m2 + E + Ess + Els + Et + C

out = {}
def fit_sector(ids, train, free, fixed, p0, lo, hi, label):
    def full(x):
        p = list(fixed); 
        for k, v in zip(free, x): p[k] = v
        return p
    f = least_squares(lambda x: [(meson(full(x), *MES[i][:6]) - MES[i][6])/MES[i][6] for i in train], p0, bounds=(lo, hi))
    P = full(f.x); errs = []
    print(f"{label}: fitted on {len(train)}: " + ", ".join(f"{n}={P[k]:.3g}" for n, k in zip(["m_n", "m_s", "m_c", "m_b", "a_s", "sigma", "smear", "C"], range(8)) if k in free))
    for i in ids:
        q1, q2, n, L, S, J, M = MES[i]; v = meson(P, q1, q2, n, L, S, J); out[i] = dict(value=v, train=i in train)
        if i not in train: errs.append(abs(v - M)/M)
        print(f"  {i:12s} {q1}{q2}̄ n{n} L{L} S{S} J{J}: {v:7.0f} vs {M:7.1f} ({100*(v - M)/M:+5.1f}%){'  [fit]' if i in train else ''}")
    if errs: print(f"  predicted {len(errs)}: typical |error| {100*np.median(errs):.1f}%, worst {100*max(errs):.1f}%")
    return P
# A: heavy quark pairs
A = [i for i, v in MES.items() if v[0] in "cb" and v[1] in "cb"]
PA = fit_sector(A, ["pdg.m070m", "pdg.m026m", "pdg.m057m", "pdg.m049m", "pdg.m078m", "pdg.m052m"], [2, 3, 4, 5, 6, 7],
                [330, 480, 1500, 4800, 0.4, 0.18, 5, 0], [1500, 4800, 0.4, 0.18, 5, 0], [1100, 4300, 0.1, 0.05, 1, -900], [2300, 5700, 1.5, 0.5, 15, 600], "heavy pairs (cc̄, bb̄, bc̄)")
# B: one heavy, one light; strengths from A
Bh = [i for i, v in MES.items() if v[0] in "cb" and v[1] in "ns"]
PB_ = fit_sector(Bh, ["pdg.m062m", "pdg.s074m", "pdg.s085m"], [0, 1, 7], list(PA), [330, 480, 0], [150, 250, -900], [700, 900, 900], "one heavy, one light")
# C: light pairs: the rotating pull (quarks.py), leading spin lines; partners predicted equal
qsrc = open(os.path.join(HERE, "quarks.py")).read().split('pdg = {')[0].replace('print(', 'void(')
qns = {"void": lambda *a, **k: None}; exec(qsrc, qns)
qm = qns["ms"]; qsig, qa = qns["sig"], qns["a"]; qmass = qns["mass"]
def lead(q1, q2, J): return 1000*qmass(J - qa, qm[q1], qm[q2], qsig)
light = {"pdg.m009m0": ("n", "n", 1, True), "pdg.m001m": ("n", "n", 1, False), "pdg.m004m": ("s", "s", 1, True),
         "pdg.m018m1": ("n", "s", 1, True), "pdg.m018m2": ("n", "s", 1, False), "pdg.m012m0": ("n", "n", 2, True), "pdg.m005m": ("n", "n", 2, False),
         "pdg.m022m1": ("n", "s", 2, True), "pdg.m022m4": ("n", "s", 2, False), "pdg.m015m": ("n", "n", 3, True), "pdg.m016m": ("n", "n", 4, True),
         "pdg.m060m": ("n", "s", 3, True), "pdg.m035m": ("n", "s", 4, True)}
print(f"light pairs (rotating pull, quarks.py: sigma = {qsig:.3f} GeV^2, offset {qa:.2f}): leading lines fitted there, partners predicted")
for i, (q1, q2, J, tr) in light.items():
    v = lead(q1, q2, J); M = MES[i][6]; out[i] = dict(value=v, train=tr)
    print(f"  {i:12s} {q1}{q2}̄ J{J}: {v:7.0f} vs {M:7.1f} ({100*(v - M)/M:+5.1f}%){'  [fit]' if tr else ''}")
print("  open: pseudoscalar K (and pi, eta, eta'): far lighter than any pair picture; axial b1, f1, K1: need the light spin-orbit rule")
# ---- baryons ----
BAR = {  # id: (quarks, total spin S, measured, label)
 "particle.proton.mass": ("nnn", 0.5, 938.27), "particle.neutron.mass": ("nnn", 0.5, 939.57),
 "pdg.s018m": ("nns0", 0.5, 1115.68), "pdg.s019m": ("nns", 0.5, 1189.37), "pdg.s021m": ("nns", 0.5, 1192.64), "pdg.s020m": ("nns", 0.5, 1197.45),
 "pdg.b043m_plus": ("nns", 1.5, 1382.8), "pdg.b043m0": ("nns", 1.5, 1383.7), "pdg.b043m_minus": ("nns", 1.5, 1387.2),
 "pdg.s023m": ("ssn", 0.5, 1314.86), "pdg.s022m": ("ssn", 0.5, 1321.71), "pdg.b049m0": ("ssn", 1.5, 1531.8), "pdg.b049m_minus": ("ssn", 1.5, 1535.0),
 "pdg.s024m": ("sss", 1.5, 1672.45),
 "pdg.s033m": ("nnc0", 0.5, 2286.46), "pdg.b104m_plus_plus": ("nnc", 0.5, 2453.97), "pdg.b104m_plus": ("nnc", 0.5, 2452.65), "pdg.b104m0": ("nnc", 0.5, 2453.75),
 "pdg.b115m_plus_plus": ("nnc", 1.5, 2518.41), "pdg.b115m_plus": ("nnc", 1.5, 2517.4), "pdg.b115m0": ("nnc", 1.5, 2518.48),
 "pdg.s045m": ("nsc0", 0.5, 2467.79), "pdg.s048m": ("nsc0", 0.5, 2470.44), "pdg.s047m": ("ssc", 0.5, 2695.2), "pdg.s068m": ("ccn", 0.5, 3621.6),
 "pdg.s040m": ("nnb0", 0.5, 5619.6), "pdg.s069m_minus": ("nsb0", 0.5, 5797.0), "pdg.s070m0": ("nsb0", 0.5, 5791.9), "pdg.s063m": ("ssb", 0.5, 6045.8),
}
TRAIN_B = ["particle.proton.mass", "pdg.b043m0", "pdg.s018m", "pdg.s024m", "pdg.s033m", "pdg.s040m"]
def pairsum(qs, S, m):
    # sum over pairs s_i.s_j / (m_i m_j); 'X0' means the two like light quarks pair to spin 0
    zero = qs.endswith("0"); q = qs.rstrip("0"); a, b, c = q[0], q[1], q[2]
    if S == 1.5: return 0.25*(1/(m[a]*m[b]) + 1/(m[a]*m[c]) + 1/(m[b]*m[c]))
    if zero: return -0.75/(m[a]*m[b])                        # (ab) spin 0; c with them 0
    return 0.25/(m[a]*m[b]) - 0.5*(1/(m[a]*m[c]) + 1/(m[b]*m[c]))   # (ab) spin 1, c anti-aligned
def baryon(p, qs, S):
    m = dict(n=p[0], s=p[1], c=p[2], b=p[3]); kap, C = p[4], p[5]
    q = qs.rstrip("0")
    return sum(m[x] for x in q) + kap*1e6*pairsum(qs, S, m)*4 + C
def rb(p): return [(baryon(p, *BAR[i][:2]) - BAR[i][2])/BAR[i][2] for i in TRAIN_B]
fb = least_squares(rb, [360, 540, 1700, 5000, 0.05, 0], bounds=([150, 250, 1100, 4300, 0, -800], [700, 900, 2300, 5700, 200, 800]))
PB = fb.x; errsB = []
print(f"\nbaryons: fitted on {len(TRAIN_B)} with m_n, m_s, m_c, m_b = " + ", ".join(f"{x:.0f}" for x in PB[:4]) + f" MeV, magnet strength {PB[4]:.4f}, C = {PB[5]:.0f}")
for i, (qs, S, M) in BAR.items():
    v = baryon(PB, qs, S); out[i] = dict(value=v, train=i in TRAIN_B)
    if i not in TRAIN_B: errsB.append(abs(v - M)/M)
    print(f"  {i:22s} {qs.rstrip('0'):4s} S={S}: {v:7.0f} vs {M:7.1f} ({100*(v - M)/M:+5.1f}%){'  [fit]' if i in TRAIN_B else ''}")
print(f"baryons predicted: {len(errsB)}, typical |error| {100*np.median(errsB):.1f}%, worst {100*max(errsB):.1f}%")
json.dump(out, open(os.path.join(HERE, "spectrum.json"), "w"), indent=1)
