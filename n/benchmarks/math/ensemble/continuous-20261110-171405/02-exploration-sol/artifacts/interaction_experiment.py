"""Finite, deterministic tests for the squarefree boundary interaction.

Run: python3 -B interaction_experiment.py > interaction_results.json
Only the standard library is used. No randomness, external programs, or network.
"""
import collections
from fractions import Fraction
import hashlib
import json
import math
import resource
import signal
import sys
import time


START = time.monotonic()
signal.signal(signal.SIGALRM, lambda *_: sys.exit("55 second wall limit"))
signal.alarm(55)
resource.setrlimit(resource.RLIMIT_CPU, (50, 50))


def factors(n):
    ans = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0:
                n //= p
                k += 1
            ans.append((p, k))
        p += 1
    if n > 1:
        ans.append((n, 1))
    return ans


def add(v, w, scale=1):
    result = dict(v)
    for n, a in w.items():
        result[n] = result.get(n, 0) + scale * a
        if result[n] == 0:
            del result[n]
    return result


def linear(op, v):
    result = {}
    for n, a in v.items():
        result = add(result, op(n), a)
    return result


def boundary(n):
    return {n // p: (-1) ** j for j, (p, _) in enumerate(factors(n))}


def cycle(m):
    assert m % 2 == 1
    return add({m: 1}, {2 * n: a for n, a in boundary(m).items()}, -1)


def rank_exact(a):
    if not a:
        return 0
    a = [[Fraction(x) for x in row] for row in a]
    rows, cols = len(a), len(a[0])
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if a[i][c]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        v = a[r][c]
        a[r] = [x / v for x in a[r]]
        for i in range(r + 1, rows):
            if a[i][c]:
                v = a[i][c]
                a[i] = [x - v * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == rows:
            break
    return r


def matmul(a, b):
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i, row in enumerate(a):
        for j, v in enumerate(row):
            if v:
                for k, w in enumerate(b[j]):
                    out[i][k] += v * w
    return out


def jacobi(a):
    """Small real-symmetric eigensolver; floating evidence only."""
    n = len(a)
    a = [list(map(float, row)) for row in a]
    v = [[float(i == j) for j in range(n)] for i in range(n)]
    rotations = 0
    for _ in range(100 * n * n):
        off, p, q = max((abs(a[i][j]), i, j)
                        for i in range(n) for j in range(i + 1, n))
        if off < 1e-12:
            return [a[i][i] for i in range(n)], v, off, rotations
        angle = 0.5 * math.atan2(2 * a[p][q], a[q][q] - a[p][p])
        c, s = math.cos(angle), math.sin(angle)
        ap, aq, apq = a[p][p], a[q][q], a[p][q]
        for k in range(n):
            if k != p and k != q:
                kp, kq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * kp - s * kq
                a[k][q] = a[q][k] = s * kp + c * kq
            vp, vq = v[k][p], v[k][q]
            v[k][p], v[k][q] = c * vp - s * vq, s * vp + c * vq
        a[p][p] = c * c * ap - 2 * c * s * apq + s * s * aq
        a[q][q] = s * s * ap + 2 * c * s * apq + c * c * aq
        a[p][q] = a[q][p] = 0.0
        rotations += 1
    raise AssertionError("Jacobi failed to converge")


def build(N):
    fs = {n: factors(n) for n in range(1, N + 1)}
    vertices = [n for n, ff in fs.items() if all(k == 1 for _, k in ff)]
    degrees = {n: len(fs[n]) for n in vertices}
    ix = {n: i for i, n in enumerate(vertices)}
    d = [[0] * len(vertices) for _ in vertices]
    for n in vertices:
        for m, val in boundary(n).items():
            d[ix[m]][ix[n]] = val
    dt = [list(row) for row in zip(*d)]
    left, right = matmul(d, dt), matmul(dt, d)
    H = [[x + y for x, y in zip(a, b)] for a, b in zip(left, right)]
    return vertices, degrees, d, H


exact_rows = []
contraction_checks = 0
doubling_homotopy_checks = 0
spin_checks = 0
boundary_exchange_checks = 0
for N in (1, 2, 3, 6, 10, 30, 60, 120):
    vs, deg, d, H = build(N)
    ix = {n: i for i, n in enumerate(vs)}
    assert all(x == 0 for row in matmul(d, d) for x in row)

    def homotopy(n):
        return {2 * n: 1} if n % 2 and 2 * n <= N else {}

    def projection(n):
        return cycle(n) if n % 2 and 2 * n > N else {}

    for n in vs:
        lhs = add(linear(boundary, homotopy(n)), linear(homotopy, boundary(n)))
        assert lhs == add({n: 1}, projection(n), -1)
        assert linear(boundary, projection(n)) == {}
        contraction_checks += 1
        def doubling_homotopy(a):
            return {2 * a: 1} if a % 2 else {}

        double_lhs = add(linear(boundary, doubling_homotopy(n)),
                         linear(doubling_homotopy, boundary(n)))
        assert double_lhs == {n: 1}
        assert all(a <= 2 * N for a in doubling_homotopy(n))
        doubling_homotopy_checks += 1
    # Outside the diagonal, the only surviving same-degree interaction is
    # through a common face whose two-prime union exceeds the reach budget.
    for a in vs:
        for b in vs:
            if a == b:
                continue
            expected = 0
            common = math.gcd(a, b)
            if deg[a] == deg[b] and len(factors(common)) == deg[a] - 1 and a * b // common > N:
                expected = boundary(a)[common] * boundary(b)[common]
            assert H[ix[a]][ix[b]] == expected
            boundary_exchange_checks += 1
    maxdeg = max(deg.values())
    rank = {0: 0, maxdeg + 1: 0}
    dims = {k: sum(deg[n] == k for n in vs) for k in range(maxdeg + 1)}
    for k in range(1, maxdeg + 1):
        low = [n for n in vs if deg[n] == k - 1]
        high = [n for n in vs if deg[n] == k]
        rank[k] = rank_exact([[d[ix[a]][ix[b]] for b in high] for a in low])
    betti = {k: dims[k] - rank[k] - rank[k + 1] for k in dims}
    shell = {k: sum(n % 2 and 2 * n > N and deg[n] == k for n in vs) for k in dims}
    assert betti == shell
    M = sum((-1) ** deg[n] for n in vs)
    assert M == sum((-1) ** k * b for k, b in betti.items())
    exact_rows.append(dict(N=N, squarefree_count=len(vs), M=M,
                           dimensions=dims, boundary_ranks=rank, betti=betti,
                           zero_modes=sum(betti.values())))
    primes = [p for p in range(2, N + 1) if factors(p) == [(p, 1)]]
    for n in range(1, N + 1):
        actual = 1
        for p in primes:
            actual *= 0 if n % (p * p) == 0 else (-1 if n % p == 0 else 1)
        exterior = (-1) ** deg[n] if n in deg else 0
        assert actual == exterior
        spin_checks += 1

vs, deg, d, H = build(30)
ix = {n: i for i, n in enumerate(vs)}
sign = [(-1) ** deg[n] for n in vs]
power = [[int(i == j) for j in range(len(vs))] for i in range(len(vs))]
moments = []
for k in range(1, 7):
    power = matmul(power, H)
    moment = sum(sign[i] * power[i][i] for i in range(len(vs)))
    assert moment == 0
    moments.append(dict(power=k, exact_graded_trace=moment))

eigs, vecs, off, rotations = jacobi(H)
max_residual = max(abs(sum(H[i][j] * vecs[j][k] for j in range(len(vs)))
                       - eigs[k] * vecs[i][k])
                   for i in range(len(vs)) for k in range(len(vs)))
assert max_residual < 1e-9
assert min(eigs) > -1e-10
heat = []
for t in (0.0, 0.05, 0.2, 1.0, 5.0):
    diagonal = [sum(vecs[i][k] ** 2 * math.exp(-t * eigs[k]) for k in range(len(vs)))
                for i in range(len(vs))]
    graded = sum(s * v for s, v in zip(sign, diagonal))
    assert abs(graded - (-3)) < 1e-9
    heat.append(dict(t=t, ordinary_trace=sum(diagonal), graded_trace=graded))

# An independent exact closed form for a prime leaf's evolving state.
primes = [n for n in vs if deg[n] == 1]
P = len(primes)
leaf = 17
assert all(H[i][ix[leaf]] == int(n in primes) for i, n in enumerate(vs))
prime_sum = {n: 1 for n in primes}
assert all(sum(H[i][ix[p]] for p in primes) == P * int(n in primes)
           for i, n in enumerate(vs))
leaf_flow = []
for t in (0.0, 0.05, 0.2, 1.0):
    numerical = [sum(vecs[i][k] * math.exp(-t * eigs[k]) * vecs[ix[leaf]][k]
                     for k in range(len(vs))) for i in range(len(vs))]
    exact = [(int(n == leaf) - (1 - math.exp(-P * t)) / P * int(n in primes))
             for n in vs]
    err = max(abs(a - b) for a, b in zip(numerical, exact))
    assert err < 1e-9
    leaf_flow.append(dict(t=t, leaf_amplitude=exact[ix[leaf]],
                          other_prime_amplitude=exact[ix[2]],
                          squared_norm=sum(x * x for x in exact),
                          closed_form_norm=1 - 1 / P + math.exp(-2 * P * t) / P,
                          spectral_vs_closed_form_error=err))

# The vacuum and the normalized sum of all prime states form an invariant
# two-dimensional subspace of Q=d+d*. This supplies actual continuous
# state motion whose parity projection passes through +1, 0, -1.
Q = [[d[i][j] + d[j][i] for j in range(len(vs))] for i in range(len(vs))]
assert all(Q[i][ix[1]] == int(n in primes) for i, n in enumerate(vs))
assert all(sum(Q[i][ix[p]] for p in primes) == P * int(n == 1)
           for i, n in enumerate(vs))
unitary_pair = []
for phi in (0.0, math.pi / 4, math.pi / 2):
    unitary_pair.append(dict(phase=phi, auxiliary_time=phi / math.sqrt(P),
                            even_probability=math.cos(phi) ** 2,
                            odd_probability=math.sin(phi) ** 2,
                            parity_projection=math.cos(2 * phi)))

persistence_checks = 0
for m in range(1, 121, 2):
    if all(k == 1 for _, k in factors(m)):
        assert linear(boundary, cycle(m)) == {}
        assert boundary(2 * m) == cycle(m)
        assert max(cycle(m)) == m
        persistence_checks += 1

# Larger counts use a bounded integer sieve, not matrix diagonalization.
L = 100000
mu = [1] * (L + 1)
mu[0] = 0
isprime = [True] * (L + 1)
isprime[0] = isprime[1] = False
for p in range(2, L + 1):
    if isprime[p]:
        for n in range(p, L + 1, p):
            mu[n] = -mu[n]
        for n in range(p * p, L + 1, p):
            isprime[n] = False
        for n in range(p * p, L + 1, p * p):
            mu[n] = 0
counts = []
for N in (100, 1000, 10000, 100000):
    active = [n for n in range(N // 2 + 1, N + 1) if n % 2 and mu[n]]
    total = len(active)
    signed = sum(mu[n] for n in active)
    assert signed == sum(mu[1:N + 1])
    lower = 3 * N / 16 - math.sqrt(N) / 2 - 1
    assert total >= lower
    by_degree = collections.Counter(len(factors(n)) for n in active)
    counts.append(dict(N=N, M=signed, zero_modes=total, zero_modes_per_N=total / N,
                       positive_zero_modes=sum(mu[n] == 1 for n in active),
                       negative_zero_modes=sum(mu[n] == -1 for n in active),
                       by_degree=dict(sorted(by_degree.items())),
                       elementary_lower_bound=lower))

rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
rss_bytes = rss if sys.platform == "darwin" else rss * 1024
assert rss_bytes < 512 * 1024 ** 2
result = dict(
    status="Unaudited finite evidence; no RH proof", seed=None,
    python=sys.version, max_matrix_dimension=len(build(120)[0]),
    checks=dict(spin=spin_checks, contraction=contraction_checks,
                doubling_homotopy=doubling_homotopy_checks,
                boundary_exchange=boundary_exchange_checks,
                persistence=persistence_checks), exact_rank_rows=exact_rows,
    exact_heat_moments=moments,
    spectrum_30=sorted(eigs), eigensolver_max_residual=max_residual,
    eigensolver_final_off_diagonal=off, jacobi_rotations=rotations,
    heat_30=heat, leaf_flow_30=leaf_flow, unitary_projection_pair_30=unitary_pair,
    large_shell_counts=counts,
    limits=dict(wall_seconds=55, cpu_seconds=50, memory="bounded data; measured RSS"),
    elapsed_seconds=time.monotonic() - START, peak_rss_bytes=rss_bytes,
    script_sha256=hashlib.sha256(open(__file__, "rb").read()).hexdigest())
signal.alarm(0)
json.dump(result, sys.stdout, indent=2, sort_keys=True)
print()
