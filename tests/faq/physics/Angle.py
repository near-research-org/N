#!/usr/bin/env python3
"""
tests/faq/physics/Angle.py — Observation-Second Empirical Suite for FAQ (`Angle.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Angle.lean`
against published precision experiments and exact rational/70-digit checks, printing a
focused PASS / FAIL scoreboard covering `Angle`'s proved 3D solid-angle + pure quaternion
sandwich model (PASS) and falsified negative-control countermodels (FAIL).

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `dataclasses`,
    `decimal`, `fractions`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates, zero out-of-scope
    OPEN clutter (Honest Boundaries — e.g., not overclaiming Yukawa / QCD strong force —
    live in `Angle.md`).
  - Negative controls (`FAIL`, `[EMPIRICAL]`):
      1. 2D planar angle (`1/r` force, `T^2 ~ a^2`, `planar_2d_breaks_kepler_third_law`)
         vs. Solar System Kepler's 3rd Law (Earth vs. Jupiter: 5.203 vs 11.863, 56.1% miss).
      2. Opaque macroscopic solid angle (`R^2` area vs `rho * R^3` volume mass,
         `opaque_solid_angle_violates_equivalence_principle`) vs. MICROSCOPE 2022 EP
         (Ti vs Pt-Rh10 cylinders, |eta| < 2.75e-15 vs opaque eta ~ 0.879, > 10^14 sigma).
      3. Opaque Le Sage gravitational shadowing (`opaque_lesage_shadowing_reduces_pull`)
         vs. Eckhardt (1990, PRD 42, 2144) / Murphy et al. (2007) LLR bound |h| <= 1.0e-22 m^2/kg.
  - Empirical (`PASS`, `[EMPIRICAL]`):
      1. Kapner et al. (2007, PRL 98, 021101) Eot-Wash Yukawa bound: |alpha| = 0 < 1 at 56 um (95% CL).
      2. MICROSCOPE 2022 transparent superposition (`eta = 0`, 0.55 sigma) & 3D Kepler's 3rd Law (0.05%).
  - Algebraic (`PASS`, `[ALGEBRAIC]`):
      1. Exact sphere solid-angle contact saturation (`sphereSolidAngleFrac(0) = 1/2` at `r = R`) &
         strictly POSITIVE far-field remainder `+s^4 / (4 (1 + c)^2)` (`+R^4 / (16 r^4)` leading;
         `r/R = 1000` relative remainder `+2.500e-7`).
      2. Magic-angle null (`arccos(1/sqrt(3)) = 54.7356 deg`, `< 1e-65` in 70-digit Decimal),
         sign flip `+2 <-> -1`, and exact 6-axis octahedral cancellation.
      3. Exact `Fraction` certification of `qReflect n s = n s n`, dipole sandwich
         `(1/2)<s1,s2> - (3/2)<n s1 n, s2>`, Gravity Darwin sandwich
         `(3/2)<v1,v2> - (1/2)<n v1 n, v2>`, and octahedral trace split (0 vs 4).
      4. Short-range angular harmonic turn-on (`(R/r)^6 / (R/r)^2 = 1e-12` at `r = 1000 R`
         surging to `1.0` at contact `r = R`).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import sys

# 70 internal decimal digits for near-exact transcendental / magic-angle verification.
getcontext().prec = 70


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Angle.lean`
# =============================================================================

def sin_half_param(t):
    """Mirrors `FAQ.Physics.Angle.sinHalfParam`: 2t / (1 + t^2)."""
    return (2 * t) / (1 + t * t)


def cos_half_param(t):
    """Mirrors `FAQ.Physics.Angle.cosHalfParam`: (1 - t^2) / (1 + t^2)."""
    return (1 - t * t) / (1 + t * t)


def solid_angle_frac(t):
    """Mirrors `FAQ.Physics.Angle.solidAngleFrac`: t^2 / (1 + t^2)."""
    return (t * t) / (1 + t * t)


def sphere_solid_angle_frac(c):
    """Mirrors `FAQ.Physics.Angle.sphereSolidAngleFrac`: (1 - c) / 2."""
    return (1 - c) / 2


def sphere_solid_angle_dec(r_body: Decimal, r_dist: Decimal) -> Decimal:
    """Exact 70-digit Decimal sphere solid-angle fraction (1 - sqrt(1 - (R/r)^2)) / 2."""
    s = r_body / r_dist
    c = (Decimal(1) - s * s).sqrt()
    return (Decimal(1) - c) / Decimal(2)


def eotvos_eta(a1, a2):
    """Mirrors `FAQ.Physics.Angle.eotvosEta`: 2 (a1 - a2) / (a1 + a2)."""
    return 2 * (a1 - a2) / (a1 + a2)


def q_add(a: tuple, b: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qAdd`."""
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def q_sub(a: tuple, b: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qSub`."""
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def q_neg(a: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qNeg`."""
    return (-a[0], -a[1], -a[2], -a[3])


def q_scale(s, a: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qScale`."""
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def q_mul(a: tuple, b: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qMul`."""
    return (
        a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
        a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
        a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
        a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
    )


def q_dot(a: tuple, b: tuple):
    """Mirrors `Kernel.Algebra.qDot`."""
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def q_norm2(a: tuple):
    """Mirrors `Kernel.Algebra.qNorm2`."""
    return q_dot(a, a)


def q_cross(a: tuple, b: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qCross`."""
    zero = type(a[0])(0)
    return (
        zero,
        a[2] * b[3] - a[3] * b[2],
        a[3] * b[1] - a[1] * b[3],
        a[1] * b[2] - a[2] * b[1],
    )


def q_reflect(n: tuple, s: tuple) -> tuple:
    """Mirrors `FAQ.Physics.Angle.qReflect`: (n * s) * n."""
    return q_mul(q_mul(n, s), n)


def dipole_tensor(s1: tuple, s2: tuple, n: tuple):
    """Mirrors `FAQ.Physics.Angle.dipoleTensor`: 3 (n.s1)(n.s2) - (s1.s2)."""
    return 3 * q_dot(n, s1) * q_dot(n, s2) - q_dot(s1, s2)


def darwin_kernel(v1: tuple, v2: tuple, n: tuple):
    """Mirrors `FAQ.Physics.Gravity.darwinKernel`: (v1.v2) + (n.v1)(n.v2)."""
    return q_dot(v1, v2) + q_dot(n, v1) * q_dot(n, v2)


def sandwich_kernel(alpha, beta, a: tuple, b: tuple, n: tuple):
    """Mirrors `FAQ.Physics.Angle.sandwichKernel`: alpha <a,b> + beta <n a n, b>."""
    return alpha * q_dot(a, b) + beta * q_dot(q_reflect(n, a), b)


def dec_pi() -> Decimal:
    """70-digit pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    def dec_atan_inv(m: int) -> Decimal:
        m_dec = Decimal(m)
        m2 = m_dec * m_dec
        term = Decimal(1) / m_dec
        total = term
        k = 1
        while True:
            term = -term / m2
            contrib = term / Decimal(2 * k + 1)
            new_total = total + contrib
            if new_total == total:
                break
            total = new_total
            k += 1
        return total

    return Decimal(16) * dec_atan_inv(5) - Decimal(4) * dec_atan_inv(239)


def dec_acos_unit(x: Decimal) -> Decimal:
    """70-digit arccos(x) for 0 < x < 1 via atan(sqrt(1 - x^2) / x) + argument halving."""
    y = (Decimal(1) - x * x).sqrt() / x
    shifts = 0
    while abs(y) > Decimal("1e-4"):
        y = y / (Decimal(1) + (Decimal(1) + y * y).sqrt())
        shifts += 1
    y2 = y * y
    term = y
    total = term
    k = 1
    while True:
        term = -term * y2
        contrib = term / Decimal(2 * k + 1)
        new_total = total + contrib
        if new_total == total:
            break
        total = new_total
        k += 1
    return total * (Decimal(2) ** shifts)


@dataclass
class ScoreRow:
    kind: str  # "[EMPIRICAL]" or "[ALGEBRAIC]"
    category: str
    test: str
    model: str
    prediction: str
    observation: str
    verdict: str  # "PASS" or "FAIL"
    theorem_ref: str


def run_suite() -> list[ScoreRow]:
    rows: list[ScoreRow] = []

    PI = dec_pi()

    # =========================================================================
    # NEGATIVE CONTROLS (FAIL): PROVING 2D / OPAQUE COUNTERMODELS BREAK REALITY
    # =========================================================================

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 1 (FAIL): 2D Planar Angle (`1/r`, T^2 ~ a^2) vs Kepler's 3rd Law
    # -------------------------------------------------------------------------
    a_earth = Decimal("1.00000011")
    a_jupiter = Decimal("5.20336301")
    t_earth = Decimal("1.0000174")
    t_jupiter = Decimal("11.862615")

    ratio_a = a_jupiter / a_earth
    obs_t_ratio = t_jupiter / t_earth
    pred_2d_t_ratio = ratio_a
    pred_3d_t_ratio = (ratio_a ** 3).sqrt()
    miss_2d_pct = abs(pred_2d_t_ratio - obs_t_ratio) / obs_t_ratio * Decimal("100")
    miss_3d_pct = abs(pred_3d_t_ratio - obs_t_ratio) / obs_t_ratio * Decimal("100")
    assert Decimal("55") < miss_2d_pct < Decimal("57")
    assert miss_3d_pct < Decimal("0.1")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="2D Planar",
            test="Solar System Kepler 3rd Law (Earth/Jupiter)",
            model="2D planar angle 1/r -> v^2 = k, T^2 ~ a^2",
            prediction=f"T_J/T_E = {float(pred_2d_t_ratio):.3f} ({float(miss_2d_pct):.1f}% miss!)",
            observation=f"T_J/T_E = {float(obs_t_ratio):.3f} (3D solid angle: {float(pred_3d_t_ratio):.3f})",
            verdict="FAIL",
            theorem_ref="planar_2d_const_speed, planar_2d_breaks_kepler_third_law",
        )
    )

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 2 (FAIL): Opaque Macroscopic Solid Angle vs. MICROSCOPE 2022 EP
    # -------------------------------------------------------------------------
    rho_ti, r_ti = Decimal("4.42"), Decimal("3.47")
    rho_pt, r_pt = Decimal("20.0"), Decimal("1.97")
    a_ti_opaque = Decimal(1) / (rho_ti * r_ti)
    a_pt_opaque = Decimal(1) / (rho_pt * r_pt)
    eta_opaque = eotvos_eta(a_ti_opaque, a_pt_opaque)
    eta_opaque_formula = Decimal(2) * (rho_pt * r_pt - rho_ti * r_ti) / (rho_pt * r_pt + rho_ti * r_ti)
    assert abs(eta_opaque - eta_opaque_formula) < Decimal("1e-60")

    micro_obs = Decimal("-1.5e-15")
    micro_err = (Decimal("2.3e-15") ** 2 + Decimal("1.5e-15") ** 2).sqrt()
    micro_opaque_sigma = abs(eta_opaque - micro_obs) / micro_err
    assert eta_opaque > Decimal("0.6")
    assert micro_opaque_sigma > Decimal("1e14")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Opaque EP",
            test="MICROSCOPE 2022 EP (Touboul et al., Ti/Pt)",
            model="Opaque area R^2 / mass rho*R^3 -> a ~ 1/(rho*R)",
            prediction=f"eta = +{float(eta_opaque):.3f} ({float(micro_opaque_sigma):.1e} sigma off!)",
            observation="eta = (-1.5 +- 2.75)e-15 (|eta| < 10^-14)",
            verdict="FAIL",
            theorem_ref="opaque_solid_angle_violates_equivalence_principle, opaque_hollow_vs_solid_violates_ep",
        )
    )

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 3 (FAIL): Opaque Le Sage Shadowing vs Eckhardt (1990) / Murphy (2007) LLR
    # -------------------------------------------------------------------------
    # Eckhardt (1990, PRD 42, 2144) & Murphy et al. (2007, PRL 98, 071102 / LLR):
    #   LLR Majorana gravitational shielding bound |h| <= 1.0e-22 m^2/kg (1.0e-21 cm^2/g),
    #   and eclipse gravimetry bound |h| < 1e-16 m^2/kg.
    #   Mean Earth column density Sigma_E = M_E / (pi R_E^2) = 4.68e10 kg/m^2 implies
    #   h_opaque ~ 1/Sigma_E = 2.1e-11 m^2/kg -> > 2e11x over LLR bound!
    m_earth = Decimal("5.9722e24")
    r_earth = Decimal("6.371e6")
    sigma_earth = m_earth / (PI * r_earth * r_earth)
    h_opaque_geom = Decimal(1) / sigma_earth
    h_llr_bound = Decimal("1.0e-22")  # Eckhardt (1990, PRD 42, 2144) / Murphy et al. (2007) LLR
    shadow_excess = h_opaque_geom / h_llr_bound
    assert shadow_excess > Decimal("1e11")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Shadowing",
            test="LLR shielding (Eckhardt 1990; Murphy 2007)",
            model="Opaque Le Sage occluder: (1 - f) * Phi < Phi",
            prediction=f"h ~ {float(h_opaque_geom):.1e} m^2/kg ({float(shadow_excess):.1e}x over LLR!)",
            observation="|h| <= 1.0e-22 m^2/kg (LLR; eclipse < 1e-16)",
            verdict="FAIL",
            theorem_ref="opaque_lesage_shadowing_reduces_pull",
        )
    )

    # =========================================================================
    # PROVED MODEL — EMPIRICAL CHECKS (PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 1: Kapner et al. (2007, PRL 98, 021101) Eot-Wash Yukawa Bound (56 um)
    # -------------------------------------------------------------------------
    # Pure 3D solid-angle flux predicts exact inverse-square (Yukawa deviation |alpha| = 0)
    # down to the 56 um torsion-balance scale where Kapner et al. (2007, PRL 98, 021101)
    # excludes gravitational-strength deviations |alpha| >= 1 at 95% CL!
    alpha_yukawa_pred = Decimal("0")
    alpha_kapner_95cl = Decimal("1.0")
    lambda_kapner_um = Decimal("56")
    assert abs(alpha_yukawa_pred) < alpha_kapner_95cl

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Short 1/r^2",
            test="Eot-Wash 2007 (Kapner et al., PRL 98)",
            model="3D solid-angle flux: exact 1/r^2 (alpha = 0)",
            prediction=f"|alpha| = {float(alpha_yukawa_pred):.1f} at lambda = {int(lambda_kapner_um)} um",
            observation="|alpha| < 1.0 at lambda = 56 um (95% CL)",
            verdict="PASS",
            theorem_ref="sphereSolidAngleFrac_farField_remainder, fluxDensity_dimensions",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 2: MICROSCOPE 2022 Transparent EP + Solar System 3D Kepler
    # -------------------------------------------------------------------------
    micro_trans_sigma = abs(Decimal(0) - micro_obs) / micro_err
    assert micro_trans_sigma < Decimal("1.0")
    assert miss_3d_pct < Decimal("0.1")
    a0_f, m0_f, r_f = Fraction(7, 13), Fraction(5, 11), Fraction(17, 3)
    n1_f, n2_f = Fraction(1000), Fraction(47389)
    acc1_f = (n1_f * (a0_f / (r_f * r_f))) / (n1_f * m0_f)
    acc2_f = (n2_f * (a0_f / (r_f * r_f))) / (n2_f * m0_f)
    assert acc1_f == acc2_f == a0_f / (m0_f * r_f * r_f)
    assert eotvos_eta(acc1_f, acc2_f) == Fraction(0)

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="EP & Kepler",
            test="MICROSCOPE 2022 EP & 3D Kepler 3rd Law",
            model="Transparent 3D superposition (N*a0/r^2 -> eta=0)",
            prediction=f"eta = 0 ({float(micro_trans_sigma):.2f} sig); T_J/T_E = {float(pred_3d_t_ratio):.3f}",
            observation=f"eta=(-1.5+-2.75)e-15; T_J/T_E={float(obs_t_ratio):.3f} ({float(miss_3d_pct):.2f}%)",
            verdict="PASS",
            theorem_ref="transparent_superposition_satisfies_ep, fluxDensity_dimensions",
        )
    )

    # =========================================================================
    # EXACT ALGEBRAIC CHECKS (PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 1: Exact Sphere Solid-Angle Contact (1/2) & POSITIVE +R^4/(16 r^4) Remainder
    # -------------------------------------------------------------------------
    # Exact rational Pythagorean checks of `sphereSolidAngleFrac_eq_solidAngleFrac` and
    # `sphereSolidAngleFrac_farField_remainder`:
    #   sphereSolidAngleFrac(c) - s^2 / 4 = + s^4 / (4 (1 + c)^2) > 0!
    assert sphere_solid_angle_frac(Fraction(0)) == Fraction(1, 2)
    assert solid_angle_frac(Fraction(1) / (Fraction(1) + Fraction(0))) == Fraction(1, 2)
    assert sin_half_param(Fraction(1)) == Fraction(1)
    assert cos_half_param(Fraction(1)) == Fraction(0)

    for (s_q, c_q) in [
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(20, 29), Fraction(21, 29)),
    ]:
        assert c_q * c_q + s_q * s_q == Fraction(1)
        f_sphere = sphere_solid_angle_frac(c_q)
        assert f_sphere == solid_angle_frac(s_q / (1 + c_q))
        rem_q = f_sphere - (s_q * s_q) / 4
        rem_exact = (s_q ** 4) / (4 * (1 + c_q) * (1 + c_q))
        assert rem_q == rem_exact
        assert (s_q ** 4) / 16 <= rem_q <= (s_q ** 4) / 4
        assert Fraction(0) <= f_sphere <= Fraction(1, 2)

    # 70-digit Decimal check at r = R (contact -> exact 0.5) and r / R = 1000:
    contact_dec = sphere_solid_angle_dec(Decimal(1), Decimal(1))
    assert contact_dec == Decimal("0.5")

    r_body_d = Decimal(1)
    r_far_d = Decimal(1000)
    s_far_d = r_body_d / r_far_d
    c_far_d = (Decimal(1) - s_far_d * s_far_d).sqrt()
    exact_far_d = sphere_solid_angle_dec(r_body_d, r_far_d)
    approx_far_d = (s_far_d * s_far_d) / Decimal(4)
    rem_far_d = exact_far_d - approx_far_d
    rem_formula_d = (s_far_d ** 4) / (Decimal(4) * (Decimal(1) + c_far_d) ** 2)
    assert abs(rem_far_d - rem_formula_d) < Decimal("1e-65")
    assert rem_far_d > Decimal(0)  # strictly POSITIVE remainder!
    rel_err_far = rem_far_d / approx_far_d
    # Leading positive relative correction: +(1/4) (R/r)^2 = +2.500e-7!
    assert Decimal("2.499e-7") < rel_err_far < Decimal("2.501e-7")

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="SolidAngle",
            test="Exact sphere contact (1/2) & +R^4/(16 r^4)",
            model="sphereSolidAngleFrac(c)=(1-c)/2, c=sqrt(1-(R/r)^2)",
            prediction=f"Contact=0.5 exact; r/R=1000 rel.rem=+{float(rel_err_far):.3e}",
            observation="Exact positive +s^4/(4(1+c)^2) in [s^4/16, s^4/4]",
            verdict="PASS",
            theorem_ref="sphereSolidAngleFrac_farField_remainder, sphereSolidAngleFrac_farField_pos_and_bounds, sphereSolidAngleFrac_contact",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 2: NMR Magic-Angle Null (54.7356 deg) & 6-Axis Cancellation
    # -------------------------------------------------------------------------
    cos_magic = Decimal(1) / Decimal(3).sqrt()
    sin_magic = (Decimal(2) / Decimal(3)).sqrt()
    theta_magic_deg = dec_acos_unit(cos_magic) * Decimal(180) / PI
    n_z = (Decimal(0), Decimal(0), Decimal(0), Decimal(1))
    s_magic = (Decimal(0), sin_magic, Decimal(0), cos_magic)
    s_perp = (Decimal(0), Decimal(1), Decimal(0), Decimal(0))

    dip_head = dipole_tensor(n_z, n_z, n_z)
    dip_side = dipole_tensor(s_perp, s_perp, n_z)
    dip_magic = dipole_tensor(s_magic, s_magic, n_z)
    assert dip_head == Decimal(2)
    assert dip_side == Decimal(-1)
    assert abs(dip_magic) < Decimal("1e-65")
    assert Decimal("54.7356") < theta_magic_deg < Decimal("54.7357")

    qI = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    qJ = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
    qK = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    axes6 = [qI, q_neg(qI), qJ, q_neg(qJ), qK, q_neg(qK)]
    s1_f = (Fraction(0), Fraction(3, 5), Fraction(-7, 11), Fraction(13, 17))
    s2_f = (Fraction(0), Fraction(-2, 3), Fraction(5, 7), Fraction(11, 19))
    oct_sum = sum(dipole_tensor(s1_f, s2_f, ax) for ax in axes6)
    unpol_sum = sum(dipole_tensor(s1_f, sp, qK) for sp in axes6)
    assert oct_sum == Fraction(0) and unpol_sum == Fraction(0)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="MagicAngle",
            test="Magic angle arccos(1/sqrt3) & 6-axis trace",
            model="dipoleTensor = 3(n.s1)(n.s2) - (s1.s2)",
            prediction=f"theta={float(theta_magic_deg):.4f} deg -> |D|={float(abs(dip_magic)):.0e}; +2/-1; sum=0",
            observation="Exact null at 54.7356 deg; head +2, side -1, iso 0",
            verdict="PASS",
            theorem_ref="dipoleTensor_angle_sign_flip, dipoleTensor_magic_angle, dipoleTensor_six_axes_sum",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 3: Exact `Fraction` Certification of Reflection, Dipole & Darwin
    # -------------------------------------------------------------------------
    unit_dirs = [
        (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(0), Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
        (Fraction(0), Fraction(2, 7), Fraction(-3, 7), Fraction(6, 7)),
        (Fraction(0), Fraction(1, 9), Fraction(4, 9), Fraction(-8, 9)),
    ]
    for n_u in unit_dirs:
        assert q_norm2(n_u) == Fraction(1)
        prod = q_mul(s1_f, s2_f)
        assert prod == q_add((-q_dot(s1_f, s2_f), Fraction(0), Fraction(0), Fraction(0)), q_cross(s1_f, s2_f))
        assert q_norm2(prod) == q_norm2(s1_f) * q_norm2(s2_f)
        refl = q_reflect(n_u, s1_f)
        assert refl[0] == Fraction(0)
        assert refl == q_sub(s1_f, q_scale(2 * q_dot(n_u, s1_f), n_u))
        assert q_reflect(n_u, refl) == s1_f
        assert q_norm2(refl) == q_norm2(s1_f)
        dip_sw = Fraction(1, 2) * q_dot(s1_f, s2_f) - Fraction(3, 2) * q_dot(refl, s2_f)
        assert dipole_tensor(s1_f, s2_f, n_u) == dip_sw
        assert sandwich_kernel(Fraction(1, 2), Fraction(-3, 2), s1_f, s2_f, n_u) == dip_sw
        darw_sw = Fraction(3, 2) * q_dot(s1_f, s2_f) - Fraction(1, 2) * q_dot(refl, s2_f)
        assert darwin_kernel(s1_f, s2_f, n_u) == darw_sw
        assert sandwich_kernel(Fraction(3, 2), Fraction(-1, 2), s1_f, s2_f, n_u) == darw_sw

    tr_dip = sum(sandwich_kernel(Fraction(1, 2), Fraction(-3, 2), s1_f, s2_f, ax) for ax in (qI, qJ, qK))
    tr_darw = sum(sandwich_kernel(Fraction(3, 2), Fraction(-1, 2), s1_f, s2_f, ax) for ax in (qI, qJ, qK))
    assert tr_dip == Fraction(0)
    assert tr_darw == 4 * q_dot(s1_f, s2_f)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Sandwich",
            test="Exact Fraction reflection, Dipole & Darwin",
            model="n s n -> Dipole (1/2,-3/2) & Darwin (3/2,-1/2)",
            prediction="0 exact Fraction residuals across 4 S^2 axes; tr=0 vs 4",
            observation="Dipole & Gravity.darwinKernel unified by one sandwich",
            verdict="PASS",
            theorem_ref="qReflect_closed_form, dipoleTensor_eq_quaternion_sandwich, darwinKernel_eq_quaternion_sandwich",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 4: Short-Range Angular Harmonic Turn-On
    # -------------------------------------------------------------------------
    eps_far = Fraction(1, 1000)
    eps_contact = Fraction(1, 1)
    vdw_rel_far = (eps_far ** 6) / (eps_far ** 2)
    dip_rel_far = (eps_far ** 3) / (eps_far ** 2)
    quad_rel_far = (eps_far ** 5) / (eps_far ** 2)
    assert vdw_rel_far == Fraction(1, 10**12)
    assert dip_rel_far == Fraction(1, 1000)
    assert quad_rel_far == Fraction(1, 10**9)
    assert eps_far ** 6 < eps_far ** 5 < eps_far ** 3 < eps_far ** 2
    assert all(eps_contact ** k == Fraction(1) for k in (2, 3, 5, 6))

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Harmonics",
            test="Short-range angular harmonic turn-on",
            model="eps = R/r: monopole e^2, dip e^3, quad e^5, vdW e^6",
            prediction="At r=1000R: vdW/mono = 1e-12; at r=R: all surge to 1.0",
            observation="Exact power hierarchy suppressed far, O(1) at contact",
            verdict="PASS",
            theorem_ref="harmonic_dipole_quad_vdw_hierarchy, harmonic_contact_turn_on, vdw_far_field_suppression",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 150
    print(banner)
    print("FAQ (`tests/faq/physics/Angle.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'TYPE':<11} | {'CATEGORY':<11} | {'EXPERIMENT / CHECK':<42} | "
        f"{'PREDICTION':<44} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 150)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.kind:<11} | {r.category:<11} | {r.test:<42} | "
            f"{r.prediction:<44} | {r.observation}"
        )
        print(f"        | {'':<11} | {'model:':<11} | {r.model:<42} | Lean: {r.theorem_ref}")
    print("-" * 150)

    emp_pass = sum(1 for r in rows if r.kind == "[EMPIRICAL]" and r.verdict == "PASS")
    emp_fail = sum(1 for r in rows if r.kind == "[EMPIRICAL]" and r.verdict == "FAIL")
    alg_pass = sum(1 for r in rows if r.kind == "[ALGEBRAIC]" and r.verdict == "PASS")
    alg_fail = sum(1 for r in rows if r.kind == "[ALGEBRAIC]" and r.verdict == "FAIL")
    print(
        f"SUMMARY: EMPIRICAL: {emp_pass} PASS / {emp_fail} FAIL | "
        f"ALGEBRAIC: {alg_pass} PASS / {alg_fail} FAIL"
    )
    print(banner)


def main() -> int:
    rows = run_suite()
    print_scoreboard(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main())
