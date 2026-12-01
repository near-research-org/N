#!/usr/bin/env python3
"""
ToN/kernel/kernel.py — Zero-Dependency Python 3 Mirror of `Kernel.Algebra` & `Kernel.Analysis`

Pure Python 3 stdlib only (`dataclasses`, `fractions`, `decimal`, `math`).
Mirrors the exact rational / quaternion / dual-quaternion / biquaternion /
exponential-series primitives verified in `ToN/kernel/Kernel/{Algebra,Analysis}.lean`.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
import math
from typing import Generic, TypeVar

Scalar = TypeVar("Scalar", Fraction, Decimal, int, float)


# =====================================================================
# 1. QUATERNIONS (`Quat` — mirrors `Kernel.Algebra.QuatQ`)
# =====================================================================

@dataclass(frozen=True)
class Quat(Generic[Scalar]):
    """Quaternion `w + x·i + y·j + z·k` over `Fraction`, `Decimal`, `int`, or `float`."""
    w: Scalar
    x: Scalar
    y: Scalar
    z: Scalar


Q_ZERO: Quat[Fraction] = Quat(Fraction(0), Fraction(0), Fraction(0), Fraction(0))
Q_ONE:  Quat[Fraction] = Quat(Fraction(1), Fraction(0), Fraction(0), Fraction(0))
Q_I:    Quat[Fraction] = Quat(Fraction(0), Fraction(1), Fraction(0), Fraction(0))
Q_J:    Quat[Fraction] = Quat(Fraction(0), Fraction(0), Fraction(1), Fraction(0))
Q_K:    Quat[Fraction] = Quat(Fraction(0), Fraction(0), Fraction(0), Fraction(1))


def q_add(a: Quat[Scalar], b: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qAdd`."""
    return Quat(a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z)


def q_sub(a: Quat[Scalar], b: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qSub`."""
    return Quat(a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z)


def q_neg(a: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qNeg`."""
    return Quat(-a.w, -a.x, -a.y, -a.z)


def q_scale(r: Scalar, a: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qScale`."""
    return Quat(r * a.w, r * a.x, r * a.y, r * a.z)


def q_conj(a: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qConj`."""
    return Quat(a.w, -a.x, -a.y, -a.z)


def q_mul(a: Quat[Scalar], b: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qMul` (Hamilton quaternion product)."""
    return Quat(
        a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
        a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
        a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
        a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w,
    )


def q_dot(a: Quat[Scalar], b: Quat[Scalar]) -> Scalar:
    """Mirrors `Kernel.Algebra.qDot`."""
    return a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z


def q_norm2(a: Quat[Scalar]) -> Scalar:
    """Mirrors `Kernel.Algebra.qNorm2` (`‖a‖² = ⟨a, a⟩`)."""
    return q_dot(a, a)


def q_cross(a: Quat[Scalar], b: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qCross` (pure-imaginary 3D cross product)."""
    zero = a.w - a.w
    return Quat(
        zero,
        a.y * b.z - a.z * b.y,
        a.z * b.x - a.x * b.z,
        a.x * b.y - a.y * b.x,
    )


def q_agree(a: Quat[Scalar], b: Quat[Scalar]) -> Scalar:
    """Mirrors `Kernel.Algebra.qAgree`: `(1 + (a · b̄).w) / 2`."""
    rel_w = q_mul(a, q_conj(b)).w
    if isinstance(rel_w, Fraction):
        return (Fraction(1) + rel_w) / Fraction(2)
    if isinstance(rel_w, Decimal):
        return (Decimal(1) + rel_w) / Decimal(2)
    return (1 + rel_w) / 2  # type: ignore[return-value]


def q_spin_conj(u: Quat[Scalar], v: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qSpinConj`: `u · v · ū`."""
    return q_mul(q_mul(u, v), q_conj(u))


def q_reflect(n: Quat[Scalar], s: Quat[Scalar]) -> Quat[Scalar]:
    """Mirrors `ToN.Physics.Angle.qReflect`: `(n · s) · n`."""
    return q_mul(q_mul(n, s), n)


def q_pow(q: Quat[Scalar], n: int) -> Quat[Scalar]:
    """Mirrors `Kernel.Algebra.qPow`: exact non-negative integer power `q^n`."""
    if n < 0:
        raise ValueError("q_pow requires n >= 0")
    zero = q.w - q.w
    if isinstance(q.w, Fraction):
        one: Scalar = Fraction(1)  # type: ignore[assignment]
    elif isinstance(q.w, Decimal):
        one = Decimal(1)  # type: ignore[assignment]
    elif isinstance(q.w, float):
        one = 1.0  # type: ignore[assignment]
    else:
        one = 1  # type: ignore[assignment]
    acc: Quat[Scalar] = Quat(one, zero, zero, zero)
    for _ in range(n):
        acc = q_mul(acc, q)
    return acc


def is_pure_im(q: Quat[Scalar]) -> bool:
    """Mirrors `Kernel.Algebra.PureIm`: `q.w == 0`."""
    return q.w == 0


# =====================================================================
# 2. DUAL QUATERNIONS (`Dual` — mirrors `Kernel.Algebra.DualQ`, `ε² = 0`)
# =====================================================================

@dataclass(frozen=True)
class Dual(Generic[Scalar]):
    """Dual quaternion `r + ε·d` with central `ε² = 0` (`Kernel.Algebra.DualQ`)."""
    r: Quat[Scalar]
    d: Quat[Scalar]


def d_add(a: Dual[Scalar], b: Dual[Scalar]) -> Dual[Scalar]:
    """Mirrors `Kernel.Algebra.dAdd`."""
    return Dual(q_add(a.r, b.r), q_add(a.d, b.d))


def d_mul(a: Dual[Scalar], b: Dual[Scalar]) -> Dual[Scalar]:
    """Mirrors `Kernel.Algebra.dMul`: `(a.r·b.r) + ε·(a.r·b.d + a.d·b.r)`."""
    return Dual(
        q_mul(a.r, b.r),
        q_add(q_mul(a.r, b.d), q_mul(a.d, b.r)),
    )


def d_conj(a: Dual[Scalar]) -> Dual[Scalar]:
    """Mirrors `Kernel.Algebra.dConj`: `a.r̄ + ε·a.d̄`."""
    return Dual(q_conj(a.r), q_conj(a.d))


# =====================================================================
# 3. BIQUATERNIONS (`BiQuat` — mirrors `Kernel.Algebra.BiQuatQ`, `I² = -1`)
# =====================================================================

@dataclass(frozen=True)
class BiQuat(Generic[Scalar]):
    """Biquaternion `re + I·im ∈ ℂ ⊗ ℍ` with central `I² = -1` (`Kernel.Algebra.BiQuatQ`)."""
    re: Quat[Scalar]
    im: Quat[Scalar]


def bq_add(a: BiQuat[Scalar], b: BiQuat[Scalar]) -> BiQuat[Scalar]:
    """Componentwise biquaternion addition."""
    return BiQuat(q_add(a.re, b.re), q_add(a.im, b.im))


def bq_mul(a: BiQuat[Scalar], b: BiQuat[Scalar]) -> BiQuat[Scalar]:
    """Mirrors `Kernel.Algebra.bqMul`: `(re·re - im·im) + I·(re·im + im·re)`."""
    return BiQuat(
        q_sub(q_mul(a.re, b.re), q_mul(a.im, b.im)),
        q_add(q_mul(a.re, b.im), q_mul(a.im, b.re)),
    )


def bq_conj(a: BiQuat[Scalar]) -> BiQuat[Scalar]:
    """Mirrors `Kernel.Algebra.bqQConj`: quaternion conjugate `rē + I·im̄`."""
    return BiQuat(q_conj(a.re), q_conj(a.im))


def bq_interval(t: Scalar, v: Quat[Scalar]) -> Scalar:
    """Mirrors `Kernel.Algebra.biQuat_minkowski_interval`:
    for event `X = t·1 + I·v` (`v.w == 0`), returns `(X · qConj(X)).re.w = t² - ‖v‖²`."""
    if not is_pure_im(v):
        raise ValueError("bq_interval requires pure-imaginary spatial vector v (v.w == 0)")
    zero = t - t
    event: BiQuat[Scalar] = BiQuat(Quat(t, zero, zero, zero), v)
    return bq_mul(event, bq_conj(event)).re.w


# =====================================================================
# 4. ANALYSIS PRIMITIVES (`exp_series`, `exp_dec`, `clock_factor`)
# =====================================================================

def exp_series(x: Fraction | int, n: int) -> Fraction:
    """Mirrors `Kernel.Analysis.expSeries`: exact rational partial sum `∑_{k=0}^n x^k / k!`."""
    if n < 0:
        raise ValueError("exp_series requires n >= 0")
    xf = Fraction(x)
    total = Fraction(0)
    term = Fraction(1)
    for k in range(n + 1):
        if k > 0:
            term = term * xf / Fraction(k)
        total += term
    return total


def exp_dec(x: Decimal | Fraction | int | float | str, digits: int = 70) -> Decimal:
    """High-precision `Decimal` evaluation of `exp(x)` to `digits` significant digits."""
    with localcontext() as ctx:
        ctx.prec = digits + 10
        xd = Decimal(x.numerator) / Decimal(x.denominator) if isinstance(x, Fraction) else Decimal(str(x))
        val = xd.exp()
    with localcontext() as ctx:
        ctx.prec = digits
        return +val


def clock_factor(c: Decimal | Fraction | int | float | str,
                 v: Decimal | Fraction | int | float | str,
                 digits: int = 70) -> Decimal:
    """Relativistic clock factor `r = sqrt(1 - (v/c)²)` in high-precision `Decimal`."""
    with localcontext() as ctx:
        ctx.prec = digits + 10
        cd = Decimal(c.numerator) / Decimal(c.denominator) if isinstance(c, Fraction) else Decimal(str(c))
        vd = Decimal(v.numerator) / Decimal(v.denominator) if isinstance(v, Fraction) else Decimal(str(v))
        beta = vd / cd
        radicand = Decimal(1) - beta * beta
        if radicand < 0:
            raise ValueError("clock_factor requires |v| <= |c|")
        val = radicand.sqrt()
    with localcontext() as ctx:
        ctx.prec = digits
        return +val


# =====================================================================
# 5. UNIFIED DYNAMICS (`Ray`, `s_force`, `Cancel`, `split60` — mirrors `Kernel.Dynamics`)
# =====================================================================

@dataclass(frozen=True)
class Ray(Generic[Scalar]):
    """Weighted speed-c quaternion ray (`E > 0`, unit pure-imaginary direction `s`, `q = E·s`)."""
    E: Scalar
    s: Quat[Scalar]

    @property
    def mom(self) -> Quat[Scalar]:
        return q_scale(self.E, self.s)


def s_force(r1: Ray[Scalar], r2: Ray[Scalar], n12: Quat[Scalar]) -> Quat[Scalar]:
    """Smooth `(E, P)`-conserving pair force: `(1/2)·(E₁E₂/(E₁+E₂))·((d₁₂ × n₁₂) × d₁₂)`."""
    d = q_sub(r1.s, r2.s)
    mu = (r1.E * r2.E) / (r1.E + r2.E)
    half = Fraction(1, 2) if isinstance(mu, Fraction) else (Decimal("0.5") if isinstance(mu, Decimal) else 0.5)
    return q_scale(mu * half, q_cross(q_cross(d, n12), d))  # type: ignore[arg-type]


def total_mass2(rays: list[Ray[Fraction]]) -> Fraction:
    """Invariant mass squared `(Σ Eᵢ)² - ‖Σ qᵢ‖² = Σ_{i ≠ j} Eᵢ Eⱼ (1 - sᵢ·sⱼ)`."""
    e_tot = sum((r.E for r in rays), Fraction(0))
    p_tot = Q_ZERO
    for r in rays:
        p_tot = q_add(p_tot, r.mom)
    return e_tot * e_tot - q_norm2(p_tot)


def cancel_once(bag: list[Quat[Fraction]]) -> list[Quat[Fraction]] | None:
    """Apply one local directed `Cancel` step on the first disagreeing pair (`⟨a, b⟩ < 0`)."""
    for i in range(len(bag)):
        for j in range(i + 1, len(bag)):
            if q_dot(bag[i], bag[j]) < 0:
                merged = q_add(bag[i], bag[j])
                rest = [q for k, q in enumerate(bag) if k != i and k != j]
                return rest if merged == Q_ZERO else [merged] + rest
    return None


def split60(omega: Quat[Scalar], a: Quat[Scalar]) -> tuple[Quat[Scalar], Quat[Scalar]]:
    """Local `60°` unit birth on `Re(ω) = 1/2`: `a ↦ (ω·a, ω̄·a)`."""
    return (q_mul(omega, a), q_mul(q_conj(omega), a))


HURWITZ_T: Quat[Fraction] = Quat(Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2))


# =====================================================================
# 6. EXACT `Fraction` SELF-TEST SUITE
# =====================================================================

if __name__ == "__main__":
    F = Fraction

    # 1. Quaternion associativity
    q1 = Quat(F(1, 2), F(-3, 5), F(7, 4), F(2, 3))
    q2 = Quat(F(-2, 7), F(4, 3), F(-1, 2), F(5, 6))
    q3 = Quat(F(3, 4), F(1, 5), F(2, 9), F(-7, 8))
    assert q_mul(q_mul(q1, q2), q3) == q_mul(q1, q_mul(q2, q3)), "q_mul associativity failed"

    # 2. Lagrange identity (`qNorm2_qCross`): ‖a × b‖² + ⟨a, b⟩² = ‖a‖² ‖b‖²
    a = Quat(F(0), F(3, 2), F(-5, 3), F(7, 5))
    b = Quat(F(0), F(-2, 3), F(4, 7), F(11, 4))
    assert is_pure_im(a) and is_pure_im(b)
    lhs = q_norm2(q_cross(a, b)) + q_dot(a, b) ** 2
    rhs = q_norm2(a) * q_norm2(b)
    assert lhs == rhs, f"Lagrange identity failed: {lhs} != {rhs}"

    # 3. `q_reflect` involution for unit pure-imaginary n = (3/5)i + (4/5)j
    n_unit = Quat(F(0), F(3, 5), F(4, 5), F(0))
    assert is_pure_im(n_unit) and q_norm2(n_unit) == F(1)
    assert q_reflect(n_unit, q_reflect(n_unit, a)) == a, "q_reflect involution failed"
    assert q_norm2(q_reflect(n_unit, a)) == q_norm2(a), "q_reflect norm preservation failed"

    # 4. `q_spin_conj` norm & cross-product preservation for unit spin u = (1/7)(2 + 3i + 6j + 0k)
    u_unit = Quat(F(2, 7), F(3, 7), F(6, 7), F(0))
    assert q_norm2(u_unit) == F(1)
    assert q_norm2(q_spin_conj(u_unit, a)) == q_norm2(a), "q_spin_conj norm preservation failed"
    assert is_pure_im(q_spin_conj(u_unit, a)), "q_spin_conj pure-im preservation failed"
    assert q_spin_conj(u_unit, q_cross(a, b)) == q_cross(
        q_spin_conj(u_unit, a), q_spin_conj(u_unit, b)
    ), "q_spin_conj cross preservation failed"

    # 5. Dual quaternion ε² = 0 & associativity
    d_eps = Dual(Q_ZERO, Q_ONE)
    assert d_mul(d_eps, d_eps) == Dual(Q_ZERO, Q_ZERO), "Dual ε² = 0 failed"
    d1, d2, d3 = Dual(q1, q2), Dual(q2, q3), Dual(q3, q1)
    assert d_mul(d_mul(d1, d2), d3) == d_mul(d1, d_mul(d2, d3)), "d_mul associativity failed"

    # 6. `BiQuat` Minkowski interval: X · qConj(X) = (t² - ‖v‖²) · 1 + I · 0
    t_val = F(13, 5)
    v_vec = Quat(F(0), F(3, 5), F(4, 5), F(12, 5))
    X = BiQuat(Quat(t_val, F(0), F(0), F(0)), v_vec)
    interval = t_val * t_val - q_norm2(v_vec)
    assert bq_mul(X, bq_conj(X)) == BiQuat(Quat(interval, F(0), F(0), F(0)), Q_ZERO)
    assert bq_interval(t_val, v_vec) == interval, "BiQuat Minkowski interval failed"

    # 7. Exact `exp_series` bounds: 2 < exp_series(1, 5) < 3, plus `exp_dec` & `clock_factor`
    e5 = exp_series(F(1), 5)
    assert F(2) < e5 < F(3), f"exp_series(1, 5) out of bounds: {e5}"
    e_dec = exp_dec(1, digits=70)
    assert Decimal("2.718281828459045") < e_dec < Decimal("2.718281828459046")
    # 3-4-5 Pythagorean clock factor: sqrt(1 - (3/5)²) = 4/5 = 0.8
    r_345 = clock_factor(5, 3, digits=50)
    assert abs(r_345 - Decimal("0.8")) < Decimal("1e-45"), f"clock_factor(5,3)={r_345}"
    assert math.isclose(float(r_345), 0.8, rel_tol=1e-15)

    # 8. `Kernel.Dynamics`: `s_force` exact (E, P) conservation, energy exchange, `Cancel`, & `split60`
    rA = Ray(F(1), Quat(F(0), F(0), F(3, 5), F(4, 5)))
    rB = Ray(F(1), Quat(F(0), F(0), F(3, 5), F(-4, 5)))
    fAB = s_force(rA, rB, Q_J)
    fBA = s_force(rB, rA, q_neg(Q_J))
    assert q_add(fAB, fBA) == Q_ZERO, "s_force Newton 3rd law failed"
    assert q_dot(fAB, rA.s) == F(48, 125) and q_dot(fBA, rB.s) == F(-48, 125), "s_force energy exchange failed"
    assert total_mass2([rA, rB]) == F(64, 25), "total_mass2 failed"
    bag = [q_scale(F(2), Q_I), q_scale(F(2), Q_I), q_scale(F(-4), Q_I)]
    bag = cancel_once(bag)  # -> [-2i, +2i]
    assert bag is not None
    bag = cancel_once(bag)  # -> []
    assert bag == [], f"2 + 2 = 4 Cancel failed: {bag}"
    wa, wba = split60(HURWITZ_T, Q_I)
    assert q_add(wa, wba) == Q_I and q_norm2(wa) == F(1) and q_norm2(wba) == F(1), "split60 failed"

    print(f"ToN/kernel/kernel.py self-test PASS (e_5 = {e5}, clock_factor(5,3) = {r_345:.6f})")
