"""Finite divisor-feedback experiment; standard library, deterministic.

Run: python3 -B experiment.py > results.json
"""
import decimal
import json
import math
import resource
import signal
import sys
import time

signal.alarm(55)
resource.setrlimit(resource.RLIMIT_CPU, (50, 50))
started = time.monotonic()
decimal.getcontext().prec = 60
D = decimal.Decimal
NMAX = 32768

# a[k][n] counts ordered factorizations of n into k factors >= 2.
a = [[0] * (NMAX + 1)]
a[0][1] = 1
for k in range(1, NMAX.bit_length()):
    row = [0] * (NMAX + 1)
    for m, value in enumerate(a[-1]):
        if m and value:
            for n in range(2 * m, NMAX + 1, m):
                row[n] += value
    a.append(row)

mu = [1] * (NMAX + 1)
mu[0] = 0
prime = [True] * (NMAX + 1)
prime[0] = prime[1] = False
primes = []
for p in range(2, NMAX + 1):
    if prime[p]:
        primes.append(p)
        for n in range(p, NMAX + 1, p):
            mu[n] *= -1
        for n in range(p * p, NMAX + 1, p):
            prime[n] = False
        for n in range(p * p, NMAX + 1, p * p):
            mu[n] = 0
M = [0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    M[n] = M[n - 1] + mu[n]
    assert sum((-1)**k * row[n] for k, row in enumerate(a)) == mu[n]

def response(coeffs, t):
    """Impulse h(t), step F(t), evaluated in 60-digit decimal."""
    et = (-t).exp()
    term = D(1)
    partial_exp = D(1)
    impulse = D(0)
    step = D(0)
    for k, value in enumerate(coeffs):
        if k:
            term *= t / k
            partial_exp += term
        impulse += (-1)**k * value * term
        step += (-1)**k * value * (1 - et * partial_exp)
    return et * impulse, step

rows = []
for n in (128, 1024, 8192, 32768):
    coeffs = [sum(row[1:n + 1]) for row in a]
    assert sum((-1)**k * v for k, v in enumerate(coeffs)) == M[n]
    L = D(n).ln()
    lo, hi = 1 / (8 * L), 1 / (4 * L)
    hlo, flo = response(coeffs, lo)
    hhi, fhi = response(coeffs, hi)
    neg_band_integral = flo - fhi
    qnorm2 = sum(M[n // d]**2 for d in range(1, n + 1))
    # Check the adjoint inverse identity Z^T q = all ones exactly.
    for d in range(1, n + 1):
        assert sum(M[n // m] for m in range(d, n + 1, d)) == 1
    rows.append({
        'N': n, 'M': M[n], 'ordered_factorization_totals': coeffs,
        'band': [str(lo), str(hi)], 'h_endpoints': [str(hlo), str(hhi)],
        'negative_band_integral': str(neg_band_integral),
        'band_integral_times_logN_squared_over_N': str(neg_band_integral * L**2 / n),
        'proved_band_lower_bound_N_ge_256': str(3 * D(n) / (512 * D(1).exp() * L**2)),
        'q_norm_squared': qnorm2, 'q_norm_squared_over_N': qnorm2 / n,
        'step_samples': [{'t': t, 'F': str(response(coeffs, D(t))[1])}
                         for t in (1, 4, 16, 64)],
    })

local = []
for n in (1, 2, 4, 6, 12, 30, 210):
    coeffs = [row[n] for row in a]
    local.append({'n': n, 'mu': mu[n], 'samples': [
        {'t': str(t), 'x': str(response(coeffs, D(t))[1])}
        for t in ('0.25', '1', '4', '16')]})

# Exact polynomial identity underlying the ODE: e^{-t}P derivative = -Z e^{-t}P.
# Verify coefficientwise: (k+1)*b[k+1] = -h*b[k], after clearing k!.
# The a recurrence already computes this; independent divisor enumeration below.
checks = 0
for n in range(1, 257):
    divisors = [d for d in range(2, n + 1) if n % d == 0]
    for k in range(1, 9):
        assert a[k][n] == sum(a[k - 1][n // d] for d in divisors)
        checks += 1

r = sum(p <= 128 for p in primes)
# Reciprocal relaxation: C = Z^T Z, C_ij = floor(N/lcm(i,j)).
ng = 24
C = [[ng // math.lcm(i, j) for j in range(1, ng + 1)]
     for i in range(1, ng + 1)]
inverse = [[sum(mu[i // d] * mu[j // d]
                for d in range(1, math.gcd(i, j) + 1)
                if i % d == 0 and j % d == 0)
            for j in range(1, ng + 1)] for i in range(1, ng + 1)]
for i in range(ng):
    assert sum(C[i][j] * mu[j + 1] for j in range(ng)) == (i == 0)
    for j in range(ng):
        assert sum(C[i][k] * inverse[k][j] for k in range(ng)) == (i == j)
assert sum(map(sum, inverse)) == sum(M[ng // d]**2 for d in range(1, ng + 1))
h = 1 / max(map(sum, C))
x = [0.] * ng
gradient_rows = []
last_energy = 0.5
for step in range(4097):
    residual = [(1. if n == 1 else 0.) - sum(x[d - 1] for d in range(1, n + 1) if n % d == 0)
                for n in range(1, ng + 1)]
    energy = sum(v*v for v in residual) / 2
    assert energy <= last_energy + 1e-13
    last_energy = energy
    if step in (0, 16, 128, 512, 2048, 4096):
        gradient_rows.append({'step': step, 'time': step*h, 'energy': energy,
                              'sum_x': sum(x), 'target_M': M[ng],
                              'max_coordinate_error': max(abs(x[i]-mu[i+1]) for i in range(ng))})
    if step < 4096:
        gradient = [sum(C[i][j]*x[j] for j in range(ng)) - (i == 0) for i in range(ng)]
        x = [x[i]-h*gradient[i] for i in range(ng)]
out = {
    'seed': None, 'NMAX': NMAX, 'decimal_precision': decimal.getcontext().prec,
    'exact_inverse_coefficient_checks': NMAX,
    'independent_recurrence_checks': checks,
    'adjoint_inverse_checks': sum(row['N'] for row in rows),
    'aggregate_rows': rows, 'coordinate_rows': local,
    'reciprocal_flow': {'N': ng, 'step_size': h,
                        'exact_matrix_inverse_entries_checked': ng*ng,
                        'energy_monotonicity_checks': 4096, 'rows': gradient_rows},
    'prime_star_N_128': {'r': r, 'v_dot_Zv': 2 - math.sqrt(r),
                       'semigroup_e1_norm_at_t1_lower_bound': math.sqrt(1 + r) / math.e},
    'elapsed_seconds': time.monotonic() - started,
    'peak_rss_bytes': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (1 if sys.platform == 'darwin' else 1024),
    'memory_note': 'Bounded arrays; RSS measured, no address-space limit installed.',
}
print(json.dumps(out, indent=2))
