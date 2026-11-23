"""Certificate for condition (i') of the reduction theorem (104): at the end of the first step
(a = (1/2) log 3, L^2 = 3), Weil's form without home and mirror is positive on odd functions.

M(h) = (1/2pi) int |H(t)|^2 Psi(t) dt,  Psi(t) = Re psi(1/4 + it/2) - log pi - sqrt2 log2 cos(t log 2)  (084).
Every quantity below is an Arb ball (rigorous enclosure). The proof:
 1. Re psi(1/4 + iy) increases in |y| (series of psi), so Psi(t) >= c_T := Re psi(1/4 + iT/2) - log pi - sqrt2 log2
    for |t| >= T. Hence M >= M_T := c_T + K_T, K_T(h) = (1/2pi) int_{-T}^{T} |H|^2 (Psi - c_T).
 2. In the odd orthonormal Legendre basis phi_n (n odd), Phi_n(t) = sqrt((2n+1)/(2a)) 2a i^n j_n(at), and
    K_mn = (1/pi) int_0^T (Psi - c_T) v_m v_n dt with v_n = (-1)^((n-1)/2) sqrt((2n+1)/(2a)) 2a j_n(at).
    The block n < N is computed by Gauss-Legendre on unit panels with rigorous nodes/weights and the
    Bernstein-ellipse error bound (Trefethen, ATAP Thm 19.3), the integrand being analytic for |Im t| < 1/2.
 3. The rest of K_T has Hilbert-Schmidt norm ||E|| bounded with |j_n(x)| <= x^n/(2n+1)!! and |Phi_n| <= sqrt(2a).
 4. Cholesky of c_T I + K_PP - delta I in ball arithmetic: all pivots positive => lambda_min >= delta.
 Conclusion: M >= (delta - ||E||) on odd functions."""
import sys
from flint import arb, acb, arb_mat, ctx

ctx.prec = 128
a = arb(3).log() / 2
log2 = arb(2).log()
beta = arb(2).sqrt() * log2
logpi = arb.pi().log()
quarter = arb(1) / 4
TN = int(sys.argv[1]) if len(sys.argv) > 1 else 100   # frequency cutoff T
T = arb(TN)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 127    # odd orders n < N in the computed block
NG = int(sys.argv[3]) if len(sys.argv) > 3 else 40     # Gauss nodes per unit panel
rho = arb(2)                 # Bernstein ellipse parameter (semi-minor axis 0.375 < 1/2)
delta = arb(sys.argv[4]) if len(sys.argv) > 4 else arb("0.014")

def repsi(t):
    return acb(quarter, t / 2).digamma().real

cT = repsi(T) - logpi - beta
S_T = (repsi(T) - quarter.digamma()) + 2 * beta          # sup over [0,T] of |Psi - c_T|
odd = list(range(1, N, 2))
c = [((2 * n + 1) / (2 * a)).sqrt() for n in odd]
sgn = [(-1) ** ((n - 1) // 2) for n in odd]
dfact = {}
d = arb(1)
for k in range(0, 2 * (N + 900) + 3, 1):
    if k % 2 == 1:
        d = d * k
        dfact[(k - 1) // 2] = d                           # dfact[n] = (2n+1)!!

def jn(n, x):
    return x ** n / dfact[n] * (-(x * x) / 4).hypgeom_0f1(arb(n) + arb(3) / 2)

# --- step 2: the block K_PP by rigorous Gauss-Legendre on unit panels ---
nodes = [arb.legendre_p_root(NG, k, weight=True) for k in range(NG)]
h = arb(1) / 2
K = arb_mat(len(odd), len(odd))
for p in range(TN):
    cen = arb(p) + h
    for (x, w) in nodes:
        t = cen + h * x
        g = repsi(t) - logpi - beta * (t * log2).cos() - cT
        v = arb_mat([[sgn[i] * c[i] * 2 * a * jn(n, a * t)] for i, n in enumerate(odd)])
        K = K + (w * h * g) * (v * v.transpose())
K = K * (1 / arb.pi())

# quadrature error: sup of |Psi_c(z) - c_T| on each panel's ellipse boundary (max modulus), times sup |v_m v_n|
def psi_c(z):   # analytic continuation of Psi
    return (acb(quarter, 0) + acb(0, 1) * z / 2).digamma() / 2 + (acb(quarter, 0) - acb(0, 1) * z / 2).digamma() / 2 \
        - logpi - beta * (z * log2).cos()
G = arb(0)
NTH = 64
for p in range(TN):
    cen = arb(p) + h
    for j in range(NTH):
        th = arb((2 * j + 1) * arb.pi() / NTH, arb.pi() / NTH)        # ball covering [2j pi/NTH, 2(j+1) pi/NTH]
        E = acb(0, th).exp(); Ei = acb(0, -th).exp()
        z = acb(cen, 0) + h * (rho * E + Ei / rho) / 2
        val = abs(psi_c(z) - cT).upper()
        if val > G:
            G = val
b = h * (rho - 1 / rho) / 2
Mbound = G * 2 * a * (2 * a * b).exp()
qerr = TN * h * arb(64) / 15 * Mbound * rho ** (-2 * NG) / (rho * rho - 1) / arb.pi()
for i in range(len(odd)):
    for j in range(len(odd)):
        K[i, j] = K[i, j] + arb(0, qerr.upper())

# --- step 3: the rest of K_T (orders >= N), Hilbert-Schmidt bound ---
def e_n(n):   # sup over [0,T] of |Phi_n| via |j_n(x)| <= x^n/(2n+1)!!
    return ((2 * n + 1) / (2 * a)).sqrt() * 2 * a * (a * T) ** n / dfact[n]
tail_terms = [e_n(n) ** 2 for n in range(N, N + 800, 2)]
ratio = (e_n(N + 800) / e_n(N + 798)) ** 2
assert ratio.upper() < 1
sum_e2 = sum(tail_terms, arb(0)) + tail_terms[-1] * ratio / (1 - ratio)
pre = S_T * T / arb.pi()
HS2 = 2 * len(odd) * (pre * (2 * a).sqrt()) ** 2 * sum_e2 + pre ** 2 * sum_e2 ** 2
Enorm = HS2.sqrt()

# --- step 4: positive definiteness of A = c_T I + K_PP - delta I, exactly ---
# A lies in a box of balls. Midpoints are exact dyadic rationals; with rho >= ||A - mid||_2 (Frobenius norm
# of the radii plus the asymmetry of the midpoints), mid_sym - rho I > 0 implies every matrix in the box is
# positive definite (Weyl). mid_sym - rho I > 0 is checked by Sylvester's criterion with exact integer
# (fraction-free Bareiss) elimination.
n = len(odd)
A = [[K[i, j] + ((cT - delta) if i == j else arb(0)) for j in range(n)] for i in range(n)]
mids = [[A[i][j].mid().man_exp() for j in range(n)] for i in range(n)]
rad2 = arb(0)
for i in range(n):
    for j in range(n):
        rad2 += A[i][j].rad() ** 2
emin = min(e for row in mids for (m, e) in row)
S = -emin + 4
def to_int(me):
    m, e = me
    return m << (e - emin) if e >= emin else None
Mi = [[to_int(mids[i][j]) for j in range(n)] for i in range(n)]
asym2 = arb(0)
for i in range(n):
    for j in range(n):
        dlt = Mi[i][j] - Mi[j][i]
        asym2 += (arb(dlt) * arb(2) ** emin / 2) ** 2
rho = (rad2.sqrt() + asym2.sqrt()).upper()
rho_m, rho_e = (rho * 2).mid().man_exp()                    # exact dyadic upper bound >= rho
rho_int = rho_m << (rho_e - emin) if rho_e >= emin else -((-rho_m) >> (emin - rho_e)) + 1
B = [[(Mi[i][j] + Mi[j][i]) - (2 * rho_int if i == j else 0) for j in range(n)] for i in range(n)]   # = 2^(1-emin) (mid_sym - rho' I)
def leading_minors(B):
    M = [row[:] for row in B]; prev = 1; out = []
    for k in range(len(M)):
        piv = M[k][k]; out.append(piv)
        if piv <= 0:
            return out
        for i2 in range(k + 1, len(M)):
            for j2 in range(k + 1, len(M)):
                M[i2][j2] = (M[i2][j2] * piv - M[i2][k] * M[k][j2]) // prev
        prev = piv
    return out
minors = leading_minors(B)
ok = len(minors) == n and all(m > 0 for m in minors)
print(f"a = {a}\nT = {TN}, c_T = {cT}\nS_T <= {S_T.upper()}\nblock: {n} odd orders < {N}, Gauss {NG} nodes x {TN} panels")
print(f"quadrature error per entry <= {qerr.upper()}  (ellipse sup of |Psi - c_T| <= {G})")
print(f"tail Hilbert-Schmidt norm ||E|| <= {Enorm.upper()}")
print(f"||A - mid||_2 <= rho = {rho}")
print(f"Sylvester (exact integers): {sum(1 for m in minors if m > 0)} of {n} leading minors of mid - rho I positive: {'PASS' if ok else 'FAIL'}")
if ok:
    lb = delta - Enorm
    print(f"CERTIFIED: on odd functions, M >= {lb.lower()} > 0 at L^2 = 3")
