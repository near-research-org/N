"""Independent finite DFT projection checks; floating-point evidence, not proofs.
Run: python3 projection_check.py
"""
import cmath
import json
import math
import random
from pathlib import Path

TAU = 2 * math.pi
RNG = random.Random(20261110)
ERRORS = {}
COUNTS = {}


def check(name, actual, expected, tolerance=2e-9):
    error = abs(actual - expected)
    ERRORS[name] = max(ERRORS.get(name, 0), error)
    COUNTS[name] = COUNTS.get(name, 0) + 1
    assert error < tolerance, (name, actual, expected, error)


def amplitude(q, t):
    return sum(cmath.exp(1j * TAU * k * t / q) for k in range(q)) / q


def reading(p, t):
    return 1 - 2 * abs(amplitude(p, t)) ** 2 + abs(amplitude(p * p, t)) ** 2


def arrow(p, n):
    return 0 if n % (p * p) == 0 else (-1 if n % p == 0 else 1)


def vector(q, t):
    return [cmath.exp(1j * TAU * k * t / q) / math.sqrt(q) for k in range(q)]


def inner(u, v):
    return sum(x.conjugate() * y for x, y in zip(u, v))


def project(basis, state):
    coefficients = [inner(v, state) for v in basis]
    return [sum(c * v[k] for c, v in zip(coefficients, basis)) for k in range(len(state))]


def observable(p, state, basis):
    P = project(basis[::p], state)
    Q = project(basis[:1], state)
    return [z - 2 * x + y for z, x, y in zip(state, P, Q)]


for p in [2, 3, 5, 7, 11]:
    q = p * p
    basis = [vector(q, j) for j in range(q)]
    for j in range(q):
        check('sample_eigenvalue', inner(basis[j], observable(p, basis[j], basis)), arrow(p, j))
    for t in [0.0, 0.5, float(p), float(q)] + [RNG.uniform(-q, q) for _ in range(24)]:
        state = vector(q, t)
        check('state_norm', inner(state, state), 1)
        P = project(basis[::p], state)
        Q = project(basis[:1], state)
        check('P_probability', inner(P, P), abs(amplitude(p, t)) ** 2)
        check('Q_probability', inner(Q, Q), abs(amplitude(q, t)) ** 2)
        check('nested_projection', inner(project(basis[::p], Q), Q), inner(Q, Q))
        check('expectation', inner(state, observable(p, state, basis)), reading(p, t))
        check('factorization', amplitude(q, t), amplitude(p, t) * amplitude(p, t / p))
        assert -1 - 2e-9 <= reading(p, t) <= 1 + 2e-9
        Astate = observable(p, state, basis)
        check('cubic_observable', max(abs(a-b) for a, b in zip(observable(p, observable(p, Astate, basis), basis), Astate)), 0)

# Independent integer Moebius computation through its defining prime-factor cases.
T = 31
primes = [p for p in range(2, T + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]
for n in range(1, T + 1):
    remaining, mu = n, 1
    for p in primes:
        exponent = 0
        while remaining % p == 0:
            exponent += 1
            remaining //= p
        if exponent > 1:
            mu = 0
        elif exponent == 1:
            mu = -mu
    result = math.prod(reading(p, n) for p in primes)
    check('fixed_horizon_moebius', result, mu)

# Actual two-clock state with a nonseparable phase interaction.
p, r = 2, 3
q, s = p*p, r*r

def coupled(t):
    return [cmath.exp(1j * TAU * t * (k/q + l/s + k*l)) / math.sqrt(q*s)
            for k in range(q) for l in range(s)]


def pair_expectation(t):
    state = coupled(t)
    result = 0.0
    for j in range(q):
        for h in range(s):
            basis = [a*b for a in vector(q, j) for b in vector(s, h)]
            result += arrow(p, j) * arrow(r, h) * abs(inner(basis, state)) ** 2
    return result

for n in range(37):
    check('coupled_tick_reading', pair_expectation(n), arrow(p, n) * arrow(r, n))
for t in [0.125, 0.25, 0.5, 0.75, 1.25]:
    state = coupled(t)
    check('coupled_norm', inner(state, state), 1)
    minor = state[0]*state[s+1] - state[1]*state[s]
    check('nonseparable_minor_magnitude', abs(minor), abs(cmath.exp(1j*TAU*t)-1)/(q*s))
    assert abs(minor) > 1e-5

result = {'status': 'passed', 'scope': 'Floating-point DFT/projector and coupled-state checks; not an RH bound or a physics fit',
          'counts': COUNTS, 'max_absolute_errors': ERRORS,
          'off_tick_comparison': [{'t': t, 'uncoupled': reading(p,t)*reading(r,t), 'coupled': pair_expectation(t)} for t in [0.125,0.25,0.5,0.75]],
          'horizon': T, 'seed': 20261110}
Path(__file__).with_name('numerical-results.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result, indent=2))
