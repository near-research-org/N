"""
Grand RH concrete laboratory:
1. Verify EXACT harmonic polynomial P_6(q) on Hurwitz quaternions H gives f_8(z) = eta(z)^8 eta(2z)^8,
   AND verify the EXACT cross-prime S^3 Chebyshev kernel identity:
     sum_{u in H_m, v in H_n} U_6(s_u . s_v) = 576 * a_m(f_8) * a_n(f_8) / (m * n)^3
2. Verify 2x2 Brandt matrices of B_{11, inf} give E_11 (weight-2 elliptic curve, conductor 11).
3. Compute the Grand RH prime-cancellation sum Psi_f(X) = sum_{n <= X} Lambda_f(n) up to X = 10000
   for f_8 (Hurwitz, weight 8) and E_11 (B_{11, inf}, weight 2), plus exact zeros and Sato-Tate angles.
4. Test Attack 1 (S^3 localized positive kernel / diagonal vs off-diagonal wall),
   Attack 2 (GL(2) Mobius walk M_f(X) = sum_{n <= X} mu_f(n) vs classical M(X)),
   and Attack 3 (exact Hurwitz norm-product / Rankin-Selberg barrier: why positivity sees |a_p|^2 instead of a_p!).
"""

import math
from collections import defaultdict

def sieve_primes(n):
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(n)) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [i for i in range(2, n + 1) if is_p[i]]

def enumerate_hurwitz(max_norm):
    by_norm = defaultdict(list)
    lim = int(math.isqrt(4 * max_norm))
    for A in range(-lim, lim + 1):
        a2 = A * A
        for B in range(-lim, lim + 1):
            ab2 = a2 + B * B
            if ab2 > 4 * max_norm or ((A - B) & 1):
                continue
            for C in range(-lim, lim + 1):
                abc2 = ab2 + C * C
                if abc2 > 4 * max_norm or ((A - C) & 1):
                    continue
                dlim = int(math.isqrt(4 * max_norm - abc2))
                parity = A & 1
                start = -dlim + ((parity - (-dlim & 1)) & 1)
                for D in range(start, dlim + 1, 2):
                    by_norm[(abc2 + D * D) // 4].append((A, B, C, D))
    return by_norm

def eta_power_coeffs(max_n, k1, k2):
    shift = (k1 + 2 * k2) // 24
    c = [0] * (max_n + 1)
    c[0] = 1
    for m in range(1, max_n + 1):
        for _ in range(k1):
            for i in range(max_n, m - 1, -1):
                c[i] -= c[i - m]
        if 2 * m <= max_n:
            for _ in range(k2):
                for i in range(max_n, 2 * m - 1, -1):
                    c[i] -= c[i - 2 * m]
    out = [0] * (max_n + 1)
    for i in range(max_n + 1 - shift):
        out[i + shift] = c[i]
    return out

def eta_11_coeffs(max_n):
    """Unique weight-2 cusp form for X_0(11) / E_11: f_11(z) = eta(z)^2 * eta(11z)^2."""
    c = [0] * (max_n + 1)
    c[0] = 1
    for m in range(1, max_n + 1):
        for _ in range(2):
            for i in range(max_n, m - 1, -1):
                c[i] -= c[i - m]
        if 11 * m <= max_n:
            for _ in range(2):
                for i in range(max_n, 11 * m - 1, -1):
                    c[i] -= c[i - 11 * m]
    out = [0] * (max_n + 1)
    for i in range(max_n):
        out[i + 1] = c[i]
    return out

def chebyshev_U(d, x):
    if d == 0:
        return 1.0
    if d == 1:
        return 2.0 * x
    u0, u1 = 1.0, 2.0 * x
    for _ in range(2, d + 1):
        u0, u1 = u1, 2.0 * x * u1 - u0
    return u1

# Exact harmonic degree-6 polynomial on R^4 (Laplacian = 0):
# Check Laplacian on R^4:
#   Lap(S_6)     = 30 S_4
#   Lap(r^2 S_4) = r^2 (12 S_2) + 4*(4 S_4) + 8 S_4 = 24 S_4 + 12 r^4
#   Lap(r^6)     = 6*(6 + 4 - 2) r^4 = 48 r^4
# Therefore: Lap(16 S_6 - 20 r^2 S_4 + 5 r^6) = 480 S_4 - (480 S_4 + 240 r^4) + 240 r^4 = 0!
def H6(A, B, C, D):
    s2 = A*A + B*B + C*C + D*D
    s4 = A**4 + B**4 + C**4 + D**4
    s6 = A**6 + B**6 + C**6 + D**6
    return 16 * s6 - 20 * s2 * s4 + 5 * (s2 ** 3)

print("=== 1. EXACT HURWITZ HARMONIC BRIDGE TO GL(2) CUSP FORM f_8 ===")
MAX_H = 60
H = enumerate_hurwitz(MAX_H)
f8_small = eta_power_coeffs(MAX_H, 8, 8)
c0 = sum(H6(*q) for q in H[1])
print(f"H6(q) = 16 S_6 - 20 S_2 S_4 + 5 S_2^3  (exact harmonic polynomial on R^4)")
print(f"sum_{{u in H_1}} H6(2u) = {c0}")
all_exact = all(sum(H6(*q) for q in H[n]) == c0 * f8_small[n] for n in range(1, MAX_H + 1))
print(f"EXACT INTEGER IDENTITY sum_{{q in H_n}} H6(2q) == {c0} * a_n(f_8) for ALL n=1..{MAX_H}? {all_exact}")
print("First 12 shells (sum H6 / c0 vs a_n(f_8)):")
for n in range(1, 13):
    v = sum(H6(*q) for q in H[n]) // c0
    print(f"  n={n:2d}: Hurwitz={v:7d}  f_8={f8_small[n]:7d}  (|H_n|={len(H[n]):4d})")

# Check CROSS-PRIME S^3 Chebyshev kernel identity!
print("\n=== 2. EXACT CROSS-PRIME S^3 INTERACTION IDENTITY ===")
max_cross_err = 0.0
test_norms = [1, 2, 3, 5, 7, 11]
for m in test_norms:
    for n in test_norms:
        tot = 0.0
        denom = 4.0 * math.sqrt(m * n)
        for u in H[m]:
            for v in H[n]:
                dot = (u[0]*v[0] + u[1]*v[1] + u[2]*v[2] + u[3]*v[3]) / denom
                tot += chebyshev_U(6, dot)
        pred = 576.0 * f8_small[m] * f8_small[n] / ((m * n) ** 3)
        err = abs(tot - pred)
        max_cross_err = max(max_cross_err, err)
print(f"Max error over all pairs (m,n) in {test_norms}²:")
print(f"  sum_{{u in H_m, v in H_n}} U_6(s_u . s_v) == 576 * a_m(f_8) a_n(f_8) / (m n)^3 : max_err = {max_cross_err:.2e}")

# Notice: a_p(f_8) / p^{7/2} = 2 cos(theta_p) — check Sato-Tate & Grand RH up to X = 4000!
print("\n=== 3. GRAND RH PRIME CANCELLATION & GL(2) MOBIUS WALK (X up to 4000) ===")
MAX_X = 4000
f8 = eta_power_coeffs(MAX_X, 8, 8)
f11 = eta_11_coeffs(MAX_X)
primes = sieve_primes(MAX_X)

def grand_rh_diagnostics(name, coeffs, weight, bad_primes):
    """Compute Psi_f(X) = sum_{n <= X} Lambda_f(n), M_f(X) = sum_{n <= X} mu_f(n),
    and Rankin-Selberg sum sum_{p <= X} (2 cos theta_p)^2 log p."""
    k_half = (weight - 1) / 2.0
    # Compute Lambda_f(n) on prime powers
    Lam = [0.0] * (MAX_X + 1)
    # Also compute GL(2) Mobius mu_f(n) defined by 1/L(s, f) = sum mu_f(n) n^{-s}
    # Euler factor at good p: (1 - alpha_p p^{-s} + p^{-2s}) -> mu_f(p) = -alpha_p, mu_f(p^2) = +1, mu_f(p^m)=0 for m>=3
    # Euler factor at bad p: (1 - alpha_p p^{-s}) -> mu_f(p) = -alpha_p, mu_f(p^m)=0 for m>=2
    mu_f = [0.0] * (MAX_X + 1)
    mu_f[1] = 1.0
    # Factor numbers via smallest prime factor
    spf = list(range(MAX_X + 1))
    for i in range(2, int(math.isqrt(MAX_X)) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_X + 1, i):
                if spf[j] == j:
                    spf[j] = i

    alpha = {}
    max_abs_alpha = 0.0
    for p in primes:
        ap = coeffs[p] / (p ** k_half)
        alpha[p] = ap
        if p not in bad_primes:
            max_abs_alpha = max(max_abs_alpha, abs(ap))
            c = max(-1.0, min(1.0, ap / 2.0))
            theta = math.acos(c)
            pk = p
            m = 1
            while pk <= MAX_X:
                Lam[pk] = 2.0 * math.cos(m * theta) * math.log(p)
                pk *= p
                m += 1
        else:
            pk = p
            m = 1
            while pk <= MAX_X:
                Lam[pk] = (ap ** m) * math.log(p)
                pk *= p
                m += 1

    # Multiplicative construction of mu_f(n)
    for n in range(2, MAX_X + 1):
        p = spf[n]
        cnt = 0
        rem = n
        while rem % p == 0:
            rem //= p
            cnt += 1
        if p in bad_primes:
            fp = -alpha[p] if cnt == 1 else 0.0
        else:
            if cnt == 1:
                fp = -alpha[p]
            elif cnt == 2:
                fp = 1.0
            else:
                fp = 0.0
        mu_f[n] = mu_f[rem] * fp

    psi = 0.0
    mf = 0.0
    rs = 0.0
    max_psi_over_sqrt = 0.0
    max_mf_over_sqrt = 0.0
    snaps = []
    for n in range(1, MAX_X + 1):
        psi += Lam[n]
        mf += mu_f[n]
        if n >= 2 and spf[n] == n:
            rs += (alpha[n] ** 2) * math.log(n)
        sq = math.sqrt(n)
        if n >= 10:
            max_psi_over_sqrt = max(max_psi_over_sqrt, abs(psi) / sq)
            max_mf_over_sqrt = max(max_mf_over_sqrt, abs(mf) / sq)
        if n in [100, 500, 1000, 2000, 4000]:
            snaps.append((n, psi, psi / sq, mf, mf / sq, rs / n))

    print(f"\n--- {name} (weight {weight}, bad primes {bad_primes}) ---")
    print(f"Ramanujan-Petersson check: max |a_p / p^((k-1)/2)| = {max_abs_alpha:.6f} <= 2.000000")
    print(f"Max |Psi_f(n)| / sqrt(n) = {max_psi_over_sqrt:.4f}   |   Max |M_f(n)| / sqrt(n) = {max_mf_over_sqrt:.4f}")
    print(f"{'X':>6} | {'Psi_f(X)':>10} | {'Psi/sqrtX':>10} | {'M_f(X)':>10} | {'M_f/sqrtX':>10} | {'RS(X)/X (expect 1)':>18}")
    for n, p_v, p_r, m_v, m_r, rs_r in snaps:
        print(f"{n:6d} | {p_v:10.3f} | {p_r:10.4f} | {m_v:10.3f} | {m_r:10.4f} | {rs_r:18.4f}")

grand_rh_diagnostics("f_8 = eta(z)^8 eta(2z)^8 (Hurwitz H, d=6)", f8, 8, {2})
grand_rh_diagnostics("E_11 = eta(z)^2 eta(11z)^2 (B_{11,inf}, weight 2)", f11, 2, {11})

# ==============================================================================
# PART 4: THE EXACT WALL — Compare POSITIVE-DEFINITE S^3 KERNEL vs ACTUAL CANCELLATION!
# ==============================================================================
print("\n=== 4. THE POSITIVITY / RANKIN-SELBERG WALL ON S^3 ===")
# Suppose we try to bound |sum_{p<=X} w_p a_p/p^3|^2 using a positive kernel K(s_u . s_v) on S^3!
# Let w_p = (log p) / sqrt(p), so E_6(X) = 576 * (sum_{p<=X} (a_p/p^{7/2}) log p)^2.
# What is the DIAGONAL term vs the actual E_6(X) vs the d=0 scalar term E_0(X)?
for X in [15, 30, 50]:
    ps = [p for p in primes if 2 < p <= X]
    # Exact E_6(X) via f_8
    S_f8 = sum((f8_small[p] / (p ** 3.5)) * math.log(p) for p in ps)
    E6 = 576.0 * (S_f8 ** 2)
    # Exact E_0(X) via r_H(p) = 24(p+1)
    S_0 = sum(24 * (p + 1) * math.log(p) / math.sqrt(p) for p in ps)
    E0 = S_0 ** 2
    # Diagonal energy: sum_{p<=X} w_p^2 * |H_p| * U_6(1), note U_6(1) = 7
    diag_U6 = sum((math.log(p) ** 2 / p) * 24 * (p + 1) * 7.0 for p in ps)
    # Shell-by-shell diagonal (Rankin-Selberg): sum_{p<=X} E_6(p) * w_p^2
    shell_diag = sum((math.log(p) ** 2 / p) * 576.0 * (f8_small[p] ** 2 / (p ** 6)) for p in ps)
    print(f"X={X:2d}: E_6(X)={E6:10.1f}  |  shell-diag(RS)={shell_diag:10.1f}  |  point-diag(U_6(1))={diag_U6:10.1f}  |  E_0(X)={E0:14.1f}")
