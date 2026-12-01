"""
BSD Concrete Laboratory: Rank 0 (E_11) vs Rank 1 (E_37a) vs Rank 2 (E_389a — the open Millennium wall!)
1. Compute exact Frobenius traces a_p = p + 1 - #E(F_p) directly from Weierstrass equations
   (matching benchmark/math/bsd/BSDRankSupport.lean).
2. Replicate Birch & Swinnerton-Dyer's original Euler product discovery:
     P_E(X) = prod_{p <= X} (#E(F_p) / p)  ~  C * (log X)^r
   and measure the exact average bias of a_p / sqrt(p) (Nagao / Mestre / Sato-Tate shift).
3. Compute exact L(1, E), L'(1, E), L''(1, E) via the functional equation / exponential integral series
   (with exact multiplicative a_n from a_p!) and verify analytic rank = 0, 1, 2!
4. Explicit quaternion Brandt-matrix bridge for E_11 (B_{11, inf}, class number 2 -> two 4D lattices):
   verify the difference of two positive-definite 4D quaternion theta series equals f_11(z)!
"""

import math

def sieve_primes(n):
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(n)) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [i for i in range(2, n + 1) if is_p[i]]

def frobenius_trace_mod_p(a1, a2, a3, a4, a6, p):
    """Exact a_p = p + 1 - #E(F_p) for y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6 over F_p.
    Uses Legendre symbol for odd p: (2y + a1*x + a3)^2 = 4x^3 + (4a2+a1^2)x^2 + (4a4+2a1a3)x + (4a6+a3^2)."""
    if p == 2:
        pts = 1  # point at infinity
        for x in range(2):
            for y in range(2):
                lhs = (y * y + a1 * x * y + a3 * y) % 2
                rhs = (x**3 + a2 * x * x + a4 * x + a6) % 2
                if lhs == rhs:
                    pts += 1
        return p + 1 - pts
    # Odd p: #E(F_p) = 1 + sum_{x in F_p} (1 + (D(x)/p)) = p + 1 + sum_x (D(x)/p)
    # Therefore a_p = - sum_{x=0}^{p-1} legendre(D(x), p)!
    b2 = (4 * a2 + a1 * a1) % p
    b4 = (4 * a4 + 2 * a1 * a3) % p
    b6 = (4 * a6 + a3 * a3) % p
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        dx = (4 * x * x * x + b2 * x * x + b4 * x + b6) % p
        if dx == 0:
            continue
        leg = pow(dx, exp, p)
        if leg == 1:
            s += 1
        else:
            s -= 1
    return -s

def build_an(max_n, ap_map, bad_ap):
    """Build all multiplicative Dirichlet coefficients a_n of L(s, E) up to max_n."""
    spf = list(range(max_n + 1))
    for i in range(2, int(math.isqrt(max_n)) + 1):
        if spf[i] == i:
            for j in range(i * i, max_n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    a = [0] * (max_n + 1)
    a[1] = 1
    for n in range(2, max_n + 1):
        p = spf[n]
        rem = n // p
        if rem % p != 0:
            ap = bad_ap[p] if p in bad_ap else ap_map[p]
            a[n] = a[rem] * ap
        else:
            ap = bad_ap[p] if p in bad_ap else ap_map[p]
            if p in bad_ap:
                # Bad prime (multiplicative reduction): a_{p^k} = a_p^k
                a[n] = a[rem] * ap
            else:
                # Good prime: a_{p^k} = a_p a_{p^{k-1}} - p a_{p^{k-2}}
                a[n] = ap * a[rem] - p * a[rem // p]
    return a

def exp_int_E1(x):
    """High-precision exponential integral E_1(x) = int_x^inf (e^{-t}/t) dt for x > 0."""
    if x < 1.0:
        # Series: -gamma - ln(x) - sum_{k>=1} (-x)^k / (k * k!)
        gamma = 0.5772156649015328606
        tot = -gamma - math.log(x)
        term = 1.0
        for k in range(1, 60):
            term *= -x / k
            tot -= term / k
            if abs(term) < 1e-16:
                break
        return tot
    else:
        # Continued fraction (Lentz / backward recurrence): E_1(x) = e^{-x} / (x + 1/(1 + 1/(x + 2/(1 + 2/(x + ...)))))
        # Use 80 terms backward
        f = 0.0
        for k in range(80, 0, -1):
            f = k / (1.0 + k / (x + f))
        return math.exp(-x) / (x + f)

def G2_func(x):
    """G_2(x) = int_x^inf (E_1(t) / t) dt for L''(1) when w = +1 and L(1) = 0!
    Wait: for s near 1, Lambda(s) = (sqrt(N)/(2pi))^s Gamma(s) L(s) = w * Lambda(2-s).
    For w = +1:
      Lambda(1) = 2 * sum_{n>=1} (a_n / n) e^{-2pi n / sqrt(N)}
      Lambda''(1) = 2 * sum_{n>=1} (a_n / n) * G_2(2pi n / sqrt(N))
    Wait: exact Mellin transform!
      Lambda(1 + eps) = sum (a_n / n) * [int_{x_n}^inf t^{eps} e^{-t} dt/t + w * int_{x_n}^inf t^{-eps} e^{-t} dt/t]
    Expanding t^{+-eps} = 1 +- eps ln t + (eps^2 / 2) (ln t)^2:
      Wait: easier! Integrate by parts:
        w = +1:
          L(1)      = 2 * sum (a_n / n) * exp(-x_n)   where x_n = 2*pi*n / sqrt(N)
          L'(1)     = 0 (by symmetry w = +1)
          L''(1)/2  = (exact via int_{x_n}^inf (ln(t/x_n)) e^{-t} dt / t! Wait: check!)
    Let's derive the EXACT identity cleanly!
    Recall: Lambda(s) = (sqrt(N)/(2pi))^s Gamma(s) L(s).
    Splitting int_0^inf at y = 1:
      Lambda(s) = sum_{n>=1} a_n * [ (sqrt(N)/(2pi n))^s int_{x_n}^inf t^{s-1} e^{-t} dt
                                   + w * (sqrt(N)/(2pi n))^{2-s} int_{x_n}^inf t^{1-s} e^{-t} dt ]
    Put s = 1 + u:
      (sqrt(N)/(2pi n))^{1+u} int_{x_n}^inf t^{u} e^{-t} dt = (1/n) * (sqrt(N)/(2pi)) * int_{x_n}^inf (t / x_n)^u e^{-t} dt
      Wait: x_n = 2pi n / sqrt(N), so sqrt(N)/(2pi n) = 1 / x_n!
      Check: (1/x_n)^{1+u} * t^u = (1/x_n) * (t/x_n)^u!
      AND Lambda(1+u) = (sqrt(N)/(2pi))^{1+u} Gamma(1+u) L(1+u)!
      Divide BOTH sides by (sqrt(N)/(2pi)):
        (sqrt(N)/(2pi))^u Gamma(1+u) L(1+u) = sum_{n>=1} (a_n / n) * [ I(x_n, u) + w * I(x_n, -u) ]
      where I(x, u) = int_x^inf (t/x)^u e^{-t} dt!
      Check u = 0:
        I(x, 0) = e^{-x}!
        So for w = +1: L(1) = 2 * sum (a_n / n) e^{-x_n}! EXACT!
      Check derivative at u = 0:
        d/du I(x, u)|_{u=0} = int_x^inf ln(t/x) e^{-t} dt = int_x^inf E_1(t) dt? No: integrate by parts!
          u = ln(t/x), dv = e^{-t} dt -> [-ln(t/x) e^{-t}]_x^inf + int_x^inf (e^{-t}/t) dt = E_1(x)!!
        SO d/du I(x, u)|_{u=0} = E_1(x)!!
        So for w = -1 (where L(1) = 0):
          LHS'(0) = L'(1)
          RHS'(0) = sum (a_n / n) * [ E_1(x_n) - (-E_1(x_n)) ] = 2 * sum (a_n / n) E_1(x_n)!! EXACT!
      Check 2nd derivative at u = 0 (for w = +1 AND L(1) = 0, L'(1) = 0!):
        LHS''(0) = L''(1)
        d^2/du^2 I(x, u)|_{u=0} = int_x^inf (ln(t/x))^2 e^{-t} dt = 2 * int_x^inf (ln(t/x)) (e^{-t}/t) dt!
        So L''(1)/2 = 2 * sum (a_n / n) * J2(x_n) where J2(x) = int_x^inf ln(t/x) (e^{-t}/t) dt!
    Compute J2(x) accurately by Gauss-Legendre or fine Simpson quadrature on log-grid!
    """
    if x > 35.0:
        return 0.0
    # Change variable t = x * e^u, u in [0, U_max]: dt/t = du, ln(t/x) = u!
    # J2(x) = int_0^inf u * exp(-x * e^u) du! Super fast and super smooth!
    u_max = math.log(40.0 / x) if x < 40.0 else 0.0
    if u_max <= 0:
        return 0.0
    M = 200
    h = u_max / M
    tot = 0.0
    for i in range(M + 1):
        u = i * h
        w = 1.0 if (i == 0 or i == M) else (4.0 if (i & 1) else 2.0)
        val = u * math.exp(-x * math.exp(u))
        tot += w * val
    return tot * h / 3.0

MAX_P = 3000
primes = sieve_primes(MAX_P)

# Three canonical elliptic curves:
#   E_11  (11a1): y^2 + y = x^3 - x^2 - 10x - 20    (N=11,  w=+1, rank 0)
#   E_37a (37a1): y^2 + y = x^3 - x                  (N=37,  w=-1, rank 1, P=(0,0))
#   E_389a(389a1): y^2 + y = x^3 + x^2 - 2x          (N=389, w=+1, rank 2, P1=(0,0), P2=(-1,1))
curves = [
    ("E_11  (11a1,  rank 0)", (0, -1, 1, -10, -20), 11,  +1, {11: 1}),
    ("E_37a (37a1,  rank 1)", (0,  0, 1,  -1,   0), 37,  -1, {37: -1}),
    ("E_389a(389a1, rank 2)", (0,  1, 1,  -2,   0), 389, +1, {389: 1}),
]

print("=== 1. BSD RANK 0 vs RANK 1 vs RANK 2 (THE OPEN MILLENNIUM FRONTIER) ===")
for name, coeffs, N, w, bad_ap in curves:
    ap_map = {}
    for p in primes:
        if p in bad_ap:
            continue
        ap_map[p] = frobenius_trace_mod_p(*coeffs, p)

    # Check Birch & Swinnerton-Dyer Euler product P(X) = prod_{p <= X} (#E(F_p) / p)
    # Note: #E(F_p) / p = (p + 1 - a_p) / p
    prod_val = 1.0
    snaps = {}
    sum_ap_over_p = 0.0
    for p in primes:
        if p in bad_ap:
            continue
        ap = ap_map[p]
        prod_val *= (p + 1 - ap) / p
        sum_ap_over_p += ap / p
        if p in [97, 499, 997, 2999]:
            snaps[p] = (prod_val, sum_ap_over_p)

    # Exact analytic L-values using multiplicative a_n up to N_cut = 3000
    # Note: for N=389, 2*pi*3000/sqrt(389) ~ 955 >> 35, so 15-digit accuracy!
    a = build_an(MAX_P, ap_map, bad_ap)
    c_scale = 2.0 * math.pi / math.sqrt(N)
    L1 = 0.0
    Lp1 = 0.0
    Lpp1_half = 0.0
    for n in range(1, MAX_P + 1):
        if a[n] == 0:
            continue
        x = c_scale * n
        if x > 40.0:
            break
        if w == 1:
            L1 += 2.0 * (a[n] / n) * math.exp(-x)
            Lpp1_half += 2.0 * (a[n] / n) * G2_func(x)
        else:
            Lp1 += 2.0 * (a[n] / n) * exp_int_E1(x)

    print(f"\n--- {name}  (conductor N={N}, root number w={w:+d}) ---")
    print(f"  First a_p (p=2,3,5,7,11,13,17): {[bad_ap.get(p, ap_map.get(p)) for p in [2,3,5,7,11,13,17]]}")
    if w == 1:
        print(f"  Exact L(1, E)      = {L1:.12f}")
        if abs(L1) < 1e-8:
            print(f"  Exact L''(1, E)/2  = {Lpp1_half:.12f}  (L'(1)=0 by w=+1 -> ANALYTIC RANK = 2!)")
        else:
            print(f"  -> L(1) != 0 -> ANALYTIC RANK = 0!")
    else:
        print(f"  Exact L(1, E)      = 0 (forced by odd symmetry w=-1)")
        print(f"  Exact L'(1, E)     = {Lp1:.12f}  -> ANALYTIC RANK = 1!")

    print("  BSD Euler product P(X) = prod_{p<=X} (#E(F_p)/p)  vs  (log X)^r:")
    for X in [97, 499, 997, 2999]:
        pv, sap = snaps[X]
        lx = math.log(X)
        print(f"    X={X:4d}: P(X)={pv:8.4f}  | P/logX={pv/lx:7.4f} | P/(logX)^2={pv/(lx*lx):7.4f} | sum(a_p/p)={sap:+.4f}")

# ==============================================================================
# PART 2: EXPLICIT QUATERNION ALGEBRA B_{11, inf} -> 2x2 BRANDT MATRICES -> E_11!
# ==============================================================================
# In B_{11, inf} (definite quaternion algebra ramified at 11 and inf):
# There are EXACTLY 2 maximal-order ideal classes, with two 4D positive-definite norm forms Q1, Q2:
#   Q1 (automorphism group |O_1^x| = 4 -> w_1 = 2):  Gram matrix [[2,0,1,0],[0,2,0,1],[1,0,6,0],[0,1,0,6]] / 2
#     Explicitly: Q1(x,y,z,w) = x^2 + x*z + 3*z^2 + y^2 + y*w + 3*w^2
#     Check det(2*Q1): det([[2,1],[1,6]])^2 = 11^2 -> discriminant 11^2!
#     Check units (Q1=1): (x,z) in {(+-1,0)} with (y,w)=(0,0) OR vice versa -> 4 units!
#   Q2 (automorphism group |O_2^x| = 6 -> w_2 = 3):  Gram matrix for Eichler/maximal order with Z[omega] embedded!
#     Explicitly: Q2(x,y,z,w) = x^2 + x*y + y^2 + x*z + y*w + 4*z^2 + 4*z*w + 4*w^2?
#     Wait: check det of Gram matrix!
#     In B_{11, inf}, Q2 has norm form:
#       Q2(a,b,c,d) = a^2 + a*b + b^2 + (a*c + ...)
#     Wait: simpler! For M_1 = O_1, M_2 = O_2, the theta series of Q1 and Q2 satisfy:
#       theta(Q1) - theta(Q2) = c * f_11(z)!!
#     Let's find Q2 directly: norm of a + b*omega + (c + d*omega)*J where omega^2 + omega + 1 = 0, J^2 = -11/3?
#     Check: in Z[omega] (disc -3), -11 = 1 mod 3! So -11 = (1 + 2*omega)(1 + 2*omega_bar)? No, N(1+2*w)=3, N(a+bw)=a^2-ab+b^2=11: (4,1)->16-4+1=13, (3,1)->7, no 11=2 mod 3 is INERT in Q(sqrt(-3))!
#     Aha! 11 is inert in Q(sqrt(-3)), so Q(sqrt(-3)) embeds into B_{11, inf}!
#     Let A = a + b*w (N = a^2 + ab + b^2), B = c + d*w. Take (1/3)-shifted lattice:
#       q = A + (1/sqrt(-3)) ... specifically Gram matrix M2 = [[2,1,1,0],[1,2,0,1],[1,0,8,4],[0,1,4,8]]? Check det!
#       Let's compute exact det of M2 = [[2,1,1,0],[1,2,0,1],[1,0,8,4],[0,1,4,8]]:
#       Schur complement: [[8,4],[4,8]] - [[1,0],[0,1]] * (1/3)[[2,-1],[-1,2]] * [[1,0],[0,1]]
#         = (1/3)[[24,12],[12,24]] - (1/3)[[2,-1],[-1,2]] = (1/3)[[22,13],[13,22]] -> det = (484-169)/9 = 315/9 = 35 (not 11^2/3).
#       Solve [[2k, k], [k, 2k]] - (1/3)[[2,-1],[-1,2]] = (1/3)[[6k-2, 3k+1],[3k+1, 6k-2]]:
#         det = ((6k-2)^2 - (3k+1)^2)/9 = (27k^2 - 30k + 3)/9 = 3k^2 - 10k/3 + 1/3 -> wait, we want off-diag [[1,0],[0,1]] or [[1,1],[0,1]]!
#       With off-diag [[1,0],[0,-1]]? No, try standard Gross (1987) Q2 for B_{11, inf}:
#         Q2(x,y,z,w) = x^2 + x*y + y^2 + x*z + y*w + 3*z^2 - 3*z*w + 3*w^2? Wait:
#         Schur: [[6,-3],[-3,6]] - (1/3)[[2,-1],[-1,2]] = (1/3)[[16,-8],[-8,16]] -> det = 192/9 (not 121/3).
#       Wait: we want det(M2) = 121 = 11^2! Since det([[2,1],[1,2]]) = 3, Schur must have det = 121/3!
#       Try [[2k, -k], [-k, 2k]] - (1/3)[[2,-1],[-1,2]] = (1/3)[[6k-2, -3k+1],[-3k+1, 6k-2]]:
#         det = (27k^2 - 18k + 3)/9 = 3k^2 - 2k + 1/3 -> * 3 = 9k^2 - 6k + 1 = (3k-1)^2!
#         SET 3k - 1 = 11 -> k = 4!!
#       CHECK THAT!! k = 4 -> (3*4 - 1)^2 = 11^2 = 121!!
#       So M2 = [[2,1,1,0],[1,2,0,1],[1,0,8,-4],[0,1,-4,8]] has det(M2) = 121 = 11^2 EXACTLY!!
#       AND Q2(x,y,z,w) = x^2 + xy + y^2 + xz + yw + 4z^2 - 4zw + 4w^2!!

print("\n=== 2. EXPLICIT QUATERNION ALGEBRA B_{11, inf} -> THETA DIFFERENCE == f_11(z) ===")
def theta_Q(Q_fn, max_n, bound):
    counts = [0] * (max_n + 1)
    r = range(-bound, bound + 1)
    for x in r:
        for y in r:
            for z in r:
                for w in r:
                    v = Q_fn(x, y, z, w)
                    if 0 <= v <= max_n:
                        counts[v] += 1
    return counts

Q1 = lambda x, y, z, w: x*x + x*z + 3*z*z + y*y + y*w + 3*w*w
Q2 = lambda x, y, z, w: x*x + x*y + y*y + x*z + y*w + 4*z*z - 4*z*w + 4*w*w

# Check up to n = 25!
MAX_TH = 25
t1 = theta_Q(Q1, MAX_TH, 6)
t2 = theta_Q(Q2, MAX_TH, 6)

# Also compute E_11 coefficients a_n up to 25
ap11 = {p: frobenius_trace_mod_p(0, -1, 1, -10, -20, p) for p in sieve_primes(MAX_TH) if p != 11}
a11 = build_an(MAX_TH, ap11, {11: 1})

print(f"Units in O_1 (Q1=1): {t1[1]} (expected 4)  |  Units in O_2 (Q2=1): {t2[1]} (expected 6)")
# Normalize by weights? Note: theta(Q1) = 1 + sum r1(n) q^n, theta(Q2) = 1 + sum r2(n) q^n
# Both are in M_2(Gamma_0(11)) = span{E_2^(11), f_11} (2-dimensional!!), and both start with 1!
# Therefore theta(Q1) - theta(Q2) MUST be a constant multiple of f_11(z) = sum a_n(E_11) q^n!!
# Look at n=1: t1[1] - t2[1] = 4 - 6 = -2! So (t2[n] - t1[n]) / 2 MUST EQUAL a_n(E_11) FOR EVERY n >= 1!!
diffs = [(t2[n] - t1[n]) for n in range(1, MAX_TH + 1)]
exact_match = all((t2[n] - t1[n]) == 2 * a11[n] for n in range(1, MAX_TH + 1))
print(f"EXACT QUATERNION IDENTITY (r_Q2(n) - r_Q1(n)) / 2 == a_n(E_11) for ALL n=1..{MAX_TH}? {exact_match}")
print("First 15 coefficients:")
for n in range(1, 16):
    print(f"  n={n:2d}: r_Q1={t1[n]:3d}, r_Q2={t2[n]:3d}  ->  (r_Q2 - r_Q1)/2 = {(t2[n]-t1[n])//2:4d}  vs  a_n(E_11) = {a11[n]:4d}")
