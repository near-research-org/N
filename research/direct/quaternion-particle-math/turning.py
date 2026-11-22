"""Checks for the inverse-square heading-torque candidate, on collision-free paths.

Each state entry is (position, unit heading). The full finite sum is evaluated
at each RK4 stage. Measurements use relative positions and initial directions.
Run with python3 turning.py.
"""

import argparse
from math import cos, dist, hypot, isclose, pi, sin, sqrt


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def scale(a, t):
    return tuple(t * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w - z*v, z*u - x*w, x*v - y*u


def launch(quaternions):
    """Decode one quaternion per particle for starts on a common baseline.

    Its real component is the axial placement. The imaginary triple gives
    the initial heading up to positive scale. Evolution can leave the line.
    """
    state = []
    for axial, x, y, z in quaternions:
        length = hypot(x, y, z)
        if length == 0:
            raise ValueError("The input quaternion must encode a heading")
        state.append(((0, 0, axial), (x/length, y/length, z/length)))
    return tuple(state)


def rhs(state):
    """x_i' = s_i, s_i' = sum_{j != i} (s_i × s_j) / |x_j - x_i|²."""
    torques = [(0.0, 0.0, 0.0)] * len(state)
    for i, (x, s) in enumerate(state):
        for j in range(i + 1, len(state)):
            y, v = state[j]
            r = sub(y, x)
            radius_squared = dot(r, r)
            if radius_squared == 0:
                raise ValueError("The inverse-square rule is undefined at coincidence")
            term = scale(cross(s, v), 1 / radius_squared)
            torques[i] = add(torques[i], term)
            torques[j] = sub(torques[j], term)
    return tuple((s, torque) for (_, s), torque in zip(state, torques))


def offset(state, direction, h):
    return tuple((add(x, scale(v, h)), add(s, scale(torque, h)))
                 for (x, s), (v, torque) in zip(state, direction))


def step(state, h):
    k1 = rhs(state)
    k2 = rhs(offset(state, k1, h/2))
    k3 = rhs(offset(state, k2, h/2))
    k4 = rhs(offset(state, k3, h))
    for direction, weight in ((k1, 1), (k2, 2), (k3, 2), (k4, 1)):
        state = offset(state, direction, weight*h/6)
    return state


def relative(state):
    (x, u), (y, v) = state
    return sub(y, x), sub(v, u)


def trajectory_channels(u, v, h=0.0002):
    """Read [(u×v)·r0 : u·v] from four relative positions, with unit r0,u,v."""
    state = launch(((0, *u), (1, *v)))
    trace = [relative(state)[0]]
    for _ in range(3):
        state = step(state, h)
        r, _ = relative(state)
        trace.append(r)
    speed = tuple((-11*r0 + 18*r1 - 9*r2 + 2*r3)/(6*h)
                  for r0, r1, r2, r3 in zip(*trace))
    x0, x1, x2, x3 = (dot(r, trace[0]) for r in trace)
    acceleration = (2*x0 - 5*x1 + 4*x2 - x3) / h**2
    return -acceleration / 2, 1 - dot(speed, speed)/2


def acceleration_product(a, b):
    """Bounded inputs need just the acceleration channel, with no ratio."""
    u = (a, 0, sqrt(1 - a*a))
    v = (0, b, sqrt(1 - b*b))
    return trajectory_channels(u, v)[0]


def arithmetic_layout(operation, left, right):
    """Linear encoding of homogeneous inputs [a:c] and [b:d]."""
    a, c = left
    b, d = right
    if operation == "add":
        return (a, c, a), (-b, d, b)
    if operation == "subtract":
        return (a, c, a), (b, d, -b)
    if operation == "multiply":
        return (a, 0, c), (0, b, d)
    if operation == "divide":
        return (a, 0, c), (0, d, b)
    raise ValueError(f"Unknown layout: {operation}")


def projective_channels(operation, left, right):
    """Read the homogeneous answer. The input [0:0] has no direction."""
    u, v = arithmetic_layout(operation, left, right)
    if not hypot(*u) or not hypot(*v):
        raise ValueError("[0:0] cannot encode a number")
    return trajectory_channels(u, v)


def arithmetic_channels(operation, a, b):
    return projective_channels(operation, (a, 1), (b, 1))


def polynomial_channels(coefficients, argument):
    """Host routes measured pairs to new gates in Horner order."""
    if not coefficients:
        raise ValueError("Supply at least the constant coefficient")
    result = coefficients[0]
    for coefficient in coefficients[1:]:
        result = projective_channels("multiply", result, argument)
        result = projective_channels("add", result, coefficient)
    return result


def check_circle(radius):
    """Recover a turn and quarter-turn integral using particle section crossings."""
    p = 2 * radius / sqrt(1 + radius**2)
    omega = p / radius**2
    period = 2*pi / omega
    r = (0, 0, radius)
    s = (p, 0, 0)
    w = scale(cross(s, r), -1/radius**2)
    state = launch(((-radius/2, *scale(sub(s, w), 0.5)),
                    (radius/2, *scale(add(s, w), 0.5))))
    u0, v0 = state[0][1], state[1][1]
    assert isclose(hypot(*u0), 1) and isclose(hypot(*v0), 1)
    assert hypot(*cross(u0, v0)) > 0
    e, f = scale(r, 1/radius), scale(w, 1/hypot(*w))
    x, y = radius, 0.0
    elapsed = integral = 0.0
    quarter = None
    # The chosen step deliberately places both section crossings inside a step.
    h = period / 1200.5
    for _ in range(1210):
        state = step(state, h)
        r, w = relative(state)
        next_x, next_y = dot(r, e), dot(r, f)
        phase = omega * (elapsed + h)
        assert abs(next_x - radius*cos(phase)) < 2e-8
        assert abs(next_y - radius*sin(phase)) < 2e-8
        assert abs(dot(w, e) + radius*omega*sin(phase)) < 2e-8
        assert abs(hypot(*r) - radius) < 2e-8
        if quarter is None and x > 0 >= next_x:
            fraction = x / (x - next_x)
            quarter = elapsed + fraction*h
            swept_integral = integral + x*fraction*h/2
            assert isclose(quarter, period/4, rel_tol=2e-7)
            assert isclose(swept_integral, radius/omega, rel_tol=5e-6)
            assert isclose(dot(w, e), -radius*omega, rel_tol=2e-5)
        if quarter is not None and y < 0 <= next_y and next_x > 0:
            turn = elapsed + h*(-y)/(next_y-y)
            assert isclose(turn, period, rel_tol=2e-7)
            assert dist(r, scale(e, radius)) <= 1.01*h*radius*omega
            return turn, swept_integral
        integral += h*(x+next_x)/2
        elapsed += h
        x, y = next_x, next_y
    raise AssertionError("No particle section return detected")


def check():
    # Three headings exercise every pair of the shared force sum.
    triple = (((0, 0, 0), (1, 0, 0)), ((1, 0, 0), (0, 1, 0)),
              ((0, 2, 0), (0, 0, 1)))
    torques = [torque for _, torque in rhs(triple)]
    assert torques == [(0, -0.25, 1), (0.2, 0, -1), (-0.2, 0.25, 0)]
    angle_rate = dot(torques[0], triple[1][1]) + dot(triple[0][1], torques[1])
    assert isclose(angle_rate, -1/20)
    inputs = (-1, -0.75, 0, 0.25, 0.8, 1)
    error = max(abs(acceleration_product(a, b) - a*b) for a in inputs for b in inputs)
    assert error < 2e-6
    print(f"36 bounded product readouts: maximum absolute error {error:.3g}")
    # Both channels have the form c0+c1*a+c2*b+c3*a*b because each input
    # vector is affine in its own operand. Four corners fix all coefficients.
    for a in (0, 1):
        for b in (0, 1):
            pairs = {"add": (a+b, 1), "subtract": (a-b, 1),
                     "multiply": (a*b, 1), "divide": (a, b)}
            for operation, pair in pairs.items():
                u, v = arithmetic_layout(operation, (a, 1), (b, 1))
                assert (cross(u, v)[2], dot(u, v)) == pair
    count = 0
    error = 0
    for a in (-3, -0.5, 0, 2, 4):
        for b in (-3, -0.5, 0, 2, 4):
            answers = {"add": a+b, "subtract": a-b, "multiply": a*b}
            if b:
                answers["divide"] = a/b
            else:
                _, denominator = arithmetic_channels("divide", a, 0)
                assert abs(denominator) < 2e-7
            for operation, expected in answers.items():
                numerator, denominator = arithmetic_channels(operation, a, b)
                error = max(error, abs(numerator/denominator - expected))
                count += 1
    assert error < 5e-5
    print(f"{count} affine arithmetic readings: maximum absolute error {error:.3g}")
    # -2*x³+3*x²-x+5, read from six separately evolved pairs.
    coeffs = [(-2, 1), (3, 1), (-1, 1), (5, 1)]
    n, d = polynomial_channels(coeffs, (-3, 2))
    assert abs(n/d - 20) < 2e-4
    print(f"Six routed cubic gates at x=-3/2: {n/d:.8f} (exact 20)")
    for radius in (1, 2):
        period, integral = check_circle(radius)
        print(f"R={radius}: first full return {period:.9f}, quarter-turn integral {integral:.9f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", nargs="?", choices=("add", "subtract", "multiply", "divide"))
    parser.add_argument("operands", nargs="*", type=float)
    args = parser.parse_args()
    if args.operation is None and not args.operands:
        check()
    elif len(args.operands) != 2:
        parser.error("Supply one operation and two real operands")
    elif args.operation == "divide" and args.operands[1] == 0:
        parser.exit(1, "Division by zero has no finite reading.\n")
    else:
        c, d = arithmetic_channels(args.operation, *args.operands)
        print(f"Measured turn {c:.9g}, alignment {d:.9g}")
        if d == 0:
            parser.exit(1, "The sampled alignment is below numerical resolution.\n")
        print(f"Trajectory reading {c/d:.9g}")
