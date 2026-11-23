"""Particle incidence arithmetic in the collinear sector of the turning model.

Initial quaternion coordinates (tag, x, y, z) encode a particle. Its heading
is tag times the unit direction between two material fiducials. All pairwise
turning torques vanish here, so the exact trajectory is x(t) = x(0) + t s.
The tag is an encoding choice. Only the decoded headings enter the torque.
Run without arguments for examples and self-checks, or e.g. "mul 2 4".
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
import argparse


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w - z*v, z*u - x*w, x*v - y*u)


@dataclass(frozen=True)
class Particle:
    tag: int
    xyz: tuple

    def at(self, t, axis):
        return tuple(x + self.tag*t*s for x, s in zip(self.xyz, axis))


def particle(tag, x, y, z):
    return Particle(tag, (F(x), F(y), F(z)))


def fiducials():
    return particle(-1, 0, 0, -3), particle(-1, 0, 1, -3)


def scan_axis(origin, up):
    axis = sub(up.xyz, origin.xyz)
    if dot(axis, axis) != 1 or origin.tag != up.tag:
        raise ValueError("the two fiducials must be comoving and one unit apart")
    return axis


def gate_layout(op, a, b):
    """Two reflected material planes. Each operand sets its own coordinates."""
    if op == "mul":
        x0, y0, x1, y1 = 0, 0, 1, b
    elif op == "div":
        x0, y0, x1, y1 = 0, 0, b, 1
    elif op == "add":
        x0, y0, x1, y1 = 0, b, 1, b + 1
    elif op == "sub":
        x0, y0, x1, y1 = 0, -b, 1, 1 - b
    else:
        raise ValueError(op)
    planes = []
    for sign, depth in ((1, 4), (-1, 8)):
        planes.append((sign, particle(-1, x0, sign*y0, depth),
                       particle(-1, x1, sign*y1, depth+1),
                       particle(-1, x0, sign*y0, depth+2)))
    return (*fiducials(), particle(1, a, 0, 0), planes)


def read_gate(origin, up, probe, planes):
    axis = scan_axis(origin, up)
    hits = []
    for sign, p, q, r in planes:
        normal = cross(sub(q.xyz, p.xyz), sub(r.xyz, p.xyz))
        side = dot(sub(probe.xyz, p.xyz), normal)
        rate = (probe.tag - p.tag)*dot(axis, normal)
        if rate == 0:
            if side == 0:
                raise ZeroDivisionError("probe lies in the plane at every time (0/0)")
            continue
        time = -side/rate
        if time >= 0:
            hits.append((time, sign))
    if not hits:
        raise ZeroDivisionError("probe never meets either plane (nonzero/0)")
    time, sign = min(hits)
    relative = sub(probe.at(time, axis), origin.at(time, axis))
    initial = sub(probe.xyz, origin.xyz)
    return sign * dot(sub(relative, initial), axis)


def compute(op, a, b):
    return read_gate(*gate_layout(op, F(a), F(b)))


def polynomial(a, b, c, x):
    """Evaluate ax²+bx+c with four separately prepared runs, routed by the host."""
    ax = compute("mul", a, x)
    slope = compute("add", ax, b)
    value = compute("mul", slope, x)
    return compute("add", value, c)


@dataclass(frozen=True)
class SquareRoot:
    radicand: F

    def __str__(self):
        return f"sqrt({self.radicand})"


def right_angle_root(a):
    origin, up = fiducials()
    axis = scan_axis(origin, up)
    # The depth offset keeps the a=0 case collision-free. R and P share
    # depth but occupy different tracks, so the offset contributes zero.
    left = particle(-1, -F(a), 0, 1)
    right = particle(-1, 1, 0, 0)
    probe = particle(1, 0, 0, 0)
    l, r = sub(left.xyz, probe.xyz), sub(right.xyz, probe.xyz)
    speed = probe.tag - origin.tag
    # Dot(L(t)-P(t), R(t)-P(t)) is constant + quadratic*t².
    assert dot(l, axis) == dot(r, axis) == 0
    constant = dot(l, r)
    quadratic = speed*speed*dot(axis, axis)
    time_squared = -constant/quadratic
    if time_squared < 0:
        raise ValueError("the moving probe sees no right angle")
    height_squared = speed*speed*time_squared
    n, d = isqrt(height_squared.numerator), isqrt(height_squared.denominator)
    if n*n == height_squared.numerator and d*d == height_squared.denominator:
        return F(n, d)
    return SquareRoot(height_squared)


def quadratic_sightlines(b, c):
    """A single forward sweep for monic quadratics, independent input offsets."""
    origin, up = fiducials()
    axis = scan_axis(origin, up)
    probe = particle(1, 0, 0, 0)
    left = particle(-1, 1, 0, 1)
    right = particle(-1, F(c)-2, -F(b), 2)

    def alignment(t):
        p = probe.at(t, axis)
        return dot(sub(left.at(t, axis), p), sub(right.at(t, axis), p))

    return alignment


def self_check():
    samples = [F(-5, 3), F(-1), F(0), F(1, 4), F(1), F(2), F(4)]
    for a in samples:
        for b in samples:
            for op, expected in (("add", a+b), ("sub", a-b), ("mul", a*b)):
                assert compute(op, a, b) == expected
            if b:
                assert compute("div", a, b) == a/b
            else:
                try:
                    compute("div", a, b)
                except ZeroDivisionError as error:
                    assert ("every time" if a == 0 else "never meets") in str(error)
                else:
                    raise AssertionError("division by zero produced a value")
    assert right_angle_root(0) == 0 and right_angle_root(2) == SquareRoot(F(2))
    assert right_angle_root(F(9, 16)) == F(3, 4)
    assert polynomial(2, -3, 1, F(1, 4)) == F(3, 8)
    # Observe successive events in the same run. The detector sees only
    # sightlines. Its samples are in half-unit height increments (height=2t).
    alignment = quadratic_sightlines(-5, 6)
    times = [F(n,4) for n in range(11)]
    assert [2*t for t in times if alignment(t) == 0] == [2, 3]
    assert alignment(F(5,4)) < 0
    try:
        right_angle_root(-1)
    except ValueError:
        pass
    else:
        raise AssertionError("negative radicand produced a real value")
    # Rigid coordinate change applied to the particles and both fiducials.
    def move(p):
        x, y, z = p.xyz
        return particle(p.tag, y+7, z-3, x+9)
    o, up, p, planes = gate_layout("mul", F(-3, 2), F(4))
    moved = [(sign, move(u), move(v), move(w)) for sign, u, v, w in planes]
    assert read_gate(move(o), move(up), move(p), moved) == -6


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", nargs="?", choices=("add", "sub", "mul", "div", "sqrt", "poly"))
    parser.add_argument("operands", nargs=argparse.REMAINDER, type=F)
    args = parser.parse_args()
    if args.op is None:
        self_check()
        print("49 operand pairs checked for +, -, *, / including zero; square root and rigid-frame checks passed.")
        for op, a, b in (("add", 2, 3), ("sub", 2, 3), ("mul", 2, 4), ("div", 2, 4)):
            print(op, a, b, "=", compute(op, a, b))
        print("sqrt 2 =", right_angle_root(2))
        print("2x² − 3x + 1 at x=1/4 =", polynomial(2, -3, 1, F(1, 4)), "(four runs)")
    else:
        count = {"sqrt": 1, "poly": 4}.get(args.op, 2)
        if len(args.operands) != count:
            parser.error(f"{args.op} takes {count} operand(s)")
        try:
            if args.op == "sqrt":
                print(right_angle_root(*args.operands))
            elif args.op == "poly":
                print(polynomial(*args.operands))
            else:
                print(compute(args.op, *args.operands))
        except (ValueError, ZeroDivisionError) as error:
            parser.exit(1, f"{error}\n")
