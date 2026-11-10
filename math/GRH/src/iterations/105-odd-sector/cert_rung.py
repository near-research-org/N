"""Certificates for conditions (i), (i'), (ii') and even-sector positivity of the first-birth reduction theorem (104), a = (1/2) log 3.

Same lower form as cert_odd.py (README of 105): M >= M_T = c_T + K_T, T = 100, Legendre blocks of orders < N.
  (i')  odd:  c_T I + K_PP - 0.014 I > 0 (exact Sylvester)          =>  M_o >= 0.014 - ||E||.
  (i)   even: c_T I + K_PP - 0.0008 I has exactly one negative eigenvalue (exact Jacobi sign count)
              =>  lambda_2(M_e) >= lambda_2(M_T) >= 0.0008 - ||E||  (min-max, Weyl).
        and M(1_I) < 0 (closed form: chi_2, Ti_2), so M_e has exactly one negative eigenvalue.
  (ii') odd:  M_o >= M_T >= X - ||E||, X = (c_T I + K_PP) + c_T I_Q >= 0.014, so
              <a, M_o^{-1} a> <= <a, X^{-1} a> / (1 - ||E||/0.014),
              <a, X^{-1} a> = a_P^T (c_T I + K_PP)^{-1} a_P + ||a_Q||^2 / c_T,  ||a_Q||^2 = (sinh a - a) - ||a_P||^2."""
import sys
from flint import arb, acb, arb_mat, ctx

ctx.prec = int(sys.argv[1]) if len(sys.argv) > 1 else 192
ARGS = sys.argv[2:]
BIRTH = int(ARGS[3]) if len(ARGS) > 3 else 1      # 1: the birth 2 included; 0: negative control (space alone)
a = arb(3).log() / 2
log2 = arb(2).log()
beta = arb(2).sqrt() * log2 * BIRTH
logpi = arb.pi().log()
quarter = arb(1) / 4
TN = int(ARGS[0]) if len(ARGS) > 0 else 100
N = int(ARGS[1]) if len(ARGS) > 1 else 127
NG = int(ARGS[2]) if len(ARGS) > 2 else 40
T = arb(TN)
rho_ell = arb(2)
h = arb(1) / 2

def repsi(t):
    return acb(quarter, t / 2).digamma().real
cT = repsi(T) - logpi - beta
S_T = (repsi(T) - quarter.digamma()) + 2 * beta
dfact = {}
d = arb(1)
for k in range(1, 2 * (N + 1000) + 3, 2):
    d = d * k
    dfact[(k - 1) // 2] = d
def jn(n, x):
    return x ** n / dfact[n] * (-(x * x) / 4).hypgeom_0f1(arb(n) + arb(3) / 2)
def i_n(n, x):
    return x ** n / dfact[n] * ((x * x) / 4).hypgeom_0f1(arb(n) + arb(3) / 2)

even = list(range(0, N, 2)); odd = list(range(1, N, 2))
def cn(n): return ((2 * n + 1) / (2 * a)).sqrt()
def sg(n): return (-1) ** (n // 2)            # i^n restricted to a parity class: s_m s_n = Re i^(m-n)
nodes = [arb.legendre_p_root(NG, k, weight=True) for k in range(NG)]
Ke = arb_mat(len(even), len(even)); Ko = arb_mat(len(odd), len(odd))
for p in range(TN):
    cen = arb(p) + h
    for (x, w) in nodes:
        t = cen + h * x
        g = repsi(t) - logpi - beta * (t * log2).cos() - cT
        ve = arb_mat([[sg(n) * cn(n) * 2 * a * jn(n, a * t)] for n in even])
        vo = arb_mat([[sg(n) * cn(n) * 2 * a * jn(n, a * t)] for n in odd])
        wg = w * h * g
        Ke = Ke + wg * (ve * ve.transpose())
        Ko = Ko + wg * (vo * vo.transpose())
Ke = Ke * (1 / arb.pi()); Ko = Ko * (1 / arb.pi())

def psi_c(z):
    return (acb(quarter, 0) + acb(0, 1) * z / 2).digamma() / 2 + (acb(quarter, 0) - acb(0, 1) * z / 2).digamma() / 2 \
        - logpi - beta * (z * log2).cos()
G = arb(0)
for p in range(TN):
    cen = arb(p) + h
    for j in range(64):
        th = arb((2 * j + 1) * arb.pi() / 64, arb.pi() / 64)
        z = acb(cen, 0) + h * (rho_ell * acb(0, th).exp() + acb(0, -th).exp() / rho_ell) / 2
        val = abs(psi_c(z) - cT).upper()
        if val > G:
            G = val
bsemi = h * (rho_ell - 1 / rho_ell) / 2
qerr = (TN * h * arb(64) / 15 * G * 2 * a * (2 * a * bsemi).exp() * rho_ell ** (-2 * NG) / (rho_ell ** 2 - 1) / arb.pi()).upper()
for Kb in (Ke, Ko):
    for i in range(Kb.nrows()):
        for j in range(Kb.ncols()):
            Kb[i, j] = Kb[i, j] + arb(0, qerr)

def e_n(n): return cn(n) * 2 * a * (a * T) ** n / dfact[n]
def tail_norm(parity, nblock):
    start = N if N % 2 == parity else N + 1
    terms = [e_n(n) ** 2 for n in range(start, start + 800, 2)]
    r = (e_n(start + 800) / e_n(start + 798)) ** 2
    assert r.upper() < 1
    s2 = sum(terms, arb(0)) + terms[-1] * r / (1 - r)
    pre = S_T * T / arb.pi()
    return (2 * nblock * (pre * (2 * a).sqrt()) ** 2 * s2 + pre ** 2 * s2 ** 2).sqrt().upper()
Ee, Eo = tail_norm(0, len(even)), tail_norm(1, len(odd))

def exact_minors(Kb, shift):
    """Leading principal minors (exact integers, scaled) of mid_sym(c_T I + K - shift I) - 2 rho I."""
    n = Kb.nrows()
    A = [[Kb[i, j] + ((cT - shift) if i == j else arb(0)) for j in range(n)] for i in range(n)]
    mids = [[A[i][j].mid().man_exp() for j in range(n)] for i in range(n)]
    rad2 = arb(0)
    for i in range(n):
        for j in range(n):
            rad2 += A[i][j].rad() ** 2
    emin = min(e for row in mids for (m, e) in row)
    Mi = [[m << (e - emin) for (m, e) in row] for row in mids]
    rho = rad2.sqrt().upper()
    rm, re_ = (rho * 2).mid().man_exp()
    rho_int = rm << (re_ - emin) if re_ >= emin else -((-rm) >> (emin - re_)) + 1
    B = [[(Mi[i][j] + Mi[j][i]) - (2 * rho_int if i == j else 0) for j in range(n)] for i in range(n)]
    M = [row[:] for row in B]; prev = 1; out = []
    for k in range(n):
        piv = M[k][k]; out.append(piv)
        if piv == 0:
            return out, rho
        for i2 in range(k + 1, n):
            for j2 in range(k + 1, n):
                M[i2][j2] = (M[i2][j2] * piv - M[i2][k] * M[k][j2]) // prev
        prev = piv
    return out, rho

def sign_changes(minors):
    seq = [1] + minors
    return sum(1 for u, v in zip(seq, seq[1:]) if (u > 0) != (v > 0))

print(f"birth term: {'included' if BIRTH else 'REMOVED (negative control)'}; precision {ctx.prec} bits")
print(f"a = {a}\nT = {TN}, c_T = {cT}; blocks: {len(even)} even, {len(odd)} odd orders < {N}; Gauss {NG} x {TN}")
print(f"quadrature error per entry <= {qerr}; tails ||E_even|| <= {Ee}, ||E_odd|| <= {Eo}")

# (i') odd sector positive
d_o = arb("0.014")
mo, rho_o = exact_minors(Ko, d_o)
ok_ip = len(mo) == len(odd) and all(m > 0 for m in mo)
print(f"(i')  odd:  {sum(m > 0 for m in mo)}/{len(odd)} leading minors of c_T I + K_PP - 0.014 I (minus 2rho, rho <= {rho_o}) positive -> "
      f"{'CERTIFIED: M_o >= ' + str((d_o - Eo).lower()) if ok_ip else 'FAIL'}")

# (i) even sector: exactly one negative eigenvalue below 0.0008
d_e = arb("0.0008")
me, rho_e = exact_minors(Ke, d_e)
nz = len(me) == len(even) and all(m != 0 for m in me)
sc = sign_changes(me) if nz else None
ok_i = nz and sc == 1
print(f"(i)   even: c_T I + K_PP - 0.0008 I (minus 2rho, rho <= {rho_e}): {sc} negative eigenvalue(s) by Jacobi's sign count -> "
      f"{'CERTIFIED: lambda_2(M_e) >= ' + str((d_e - Ee).lower()) if ok_i else 'FAIL'}")
# M(1_I) < 0: M(1) = 2 int_0^{2a} F - 2a C_inf - beta (2a - log 2), int_0^{2a} F = 2(chi2(1)-chi2(x)) + 2(Ti2(1)-Ti2(x)), x = e^{-a}
x = (-a).exp()
def series(sgn_alt):
    s = arb(0); xp = x
    for k in range(0, 400):
        term = xp / arb(2 * k + 1) ** 2
        s += (-1) ** k * term if sgn_alt else term
        xp = xp * x * x
    tail = xp / (1 - x * x)            # bound for the remaining terms (each <= x^(2k+1))
    return s + arb(0, tail.upper())
chi2_x, Ti2_x = series(False), series(True)
chi2_1 = arb.pi() ** 2 / 8
Ti2_1 = arb.const_catalan()
intF = 2 * (chi2_1 - chi2_x) + 2 * (Ti2_1 - Ti2_x)
Cinf = arb.const_euler() + arb.pi() / 2 + (8 * arb.pi()).log()
M1 = 2 * intF - 2 * a * Cinf - beta * (2 * a - log2)
print(f"      M(1_I) = {M1}  ->  {'CERTIFIED: M_e has a negative direction, so exactly one' if M1.upper() < 0 else 'FAIL'}")

# (ii') odd sector, home/mirror term
Ao_vec = [-(a.sqrt() * ((2 * arb(n) + 1) / 2).sqrt() * 2 * i_n(n, a / 2)) for n in odd]   # A_n = (-1)^n B_n, n odd
aP = arb_mat([[v] for v in Ao_vec])
X = arb_mat(len(odd), len(odd))
for i in range(len(odd)):
    for j in range(len(odd)):
        X[i, j] = Ko[i, j] + (cT if i == j else arb(0))
y = X.solve(aP)
quad = sum((aP[i, 0] * y[i, 0] for i in range(len(odd))), arb(0))
aQ2 = (a.sinh() - a) - sum((v * v for v in Ao_vec), arb(0))
bound = 2 * (quad + aQ2 / cT) / (1 - Eo / d_o)
print(f"(ii') odd:  2<a, M_o^-1 a> <= {bound.upper()}  (||a_Q||^2 in {aQ2})  ->  {'CERTIFIED: <= 1' if bound.upper() < 1 and ok_ip else 'FAIL'}")

# (ii) / even sector: Q_e >= Q_T,e = M_T,e + 2<a,.>^2. M_T,e = X + E, X = (c_T I + K_PP) + c_T I_Q.
# X has exactly one negative eigenvalue, below -0.0008, and the rest above 0.0008 (two Jacobi counts);
# by Weyl the same holds for M_T,e with 0.0008 - ||E||. Lemma 1 (104): Q_T,e >= 0 <=> 1 + 2<a, M_T,e^{-1} a> <= 0.
mm, _ = exact_minors(Ke, -d_e)
nz2 = len(mm) == len(even) and all(m != 0 for m in mm)
sc2 = sign_changes(mm) if nz2 else None
print(f"      even: c_T I + K_PP + 0.0008 I: {sc2} negative eigenvalue(s) -> lowest eigenvalue of the block < -0.0008: {'yes' if sc2 == 1 else 'NO'}")
Ae_vec = [a.sqrt() * ((2 * arb(n) + 1) / 2).sqrt() * 2 * i_n(n, a / 2) for n in even]    # A_n = B_n, n even
aPe = arb_mat([[v] for v in Ae_vec])
Xe = arb_mat(len(even), len(even))
for i in range(len(even)):
    for j in range(len(even)):
        Xe[i, j] = Ke[i, j] + (cT if i == j else arb(0))
ye = Xe.solve(aPe)
quad_e = sum((aPe[i, 0] * ye[i, 0] for i in range(len(even))), arb(0))
norm_a2 = a.sinh() + a                                       # ||even part of e^{-u/2}||^2 = int cosh^2(u/2)
aQ2_e = norm_a2 - sum((v * v for v in Ae_vec), arb(0))
m_eff = arb("0.0007")                                         # |eig(X)| > 0.0008 - 3 rho > 0.0007 (two Jacobi counts)
gap = m_eff - Ee
pert = Ee * norm_a2 / (m_eff * gap)                             # |<a,(X+E)^{-1}a> - <a,X^{-1}a>| <= ||X^{-1}|| ||E|| ||(X+E)^{-1}|| ||a||^2
val = 1 + 2 * (quad_e + aQ2_e / cT) + 2 * arb(0, pert.upper())
ok_ii = (sc2 == 1) and ok_i and M1.upper() < 0 and val.upper() < 0
print(f"(ii)  even: 1 + 2<a, M_T,e^-1 a> in {val}  (a_P^T X^-1 a_P = {quad_e}; ||a_Q||^2 in {aQ2_e})")
print(f"      -> {'CERTIFIED: Q_T,e >= 0, hence the even sector of Weil' + chr(39) + 's form is >= 0' if ok_ii else 'FAIL'}")
if ok_ii and ok_ip and bound.upper() < 1 and ok_i:
    print("THEOREM: at L^2 = 3 Weil's form is positive semidefinite on both sectors: the first-birth rung holds.")
