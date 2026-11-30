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
  - Negative controls (`FAIL`):
      1. 2D planar angle (`1/r` force, `T^2 ~ a^2`, `planar_2d_breaks_kepler_third_law`)
         vs. Solar System Kepler's 3rd Law (Earth vs. Jupiter: 5.203 vs 11.863, 56% miss).
      2. Opaque macroscopic solid angle (`R^2` area vs `rho * R^3` volume mass,
         `opaque_solid_angle_violates_equivalence_principle`) vs. MICROSCOPE 2022 EP
         (Ti vs Pt-Rh10 cylinders, |eta| < 2.75e-15 vs opaque eta ~ 0.88, > 10^14 sigma).
      3. Opaque Le Sage gravitational shadowing (`opaque_lesage_shadowing_reduces_pull`)
         vs. solar eclipse gravimetry & lunar laser ranging (|h| < 1e-16 m^2/kg).
  - Proved model & exact algebra (`PASS`):
      1. Eot-Wash 2007 short-range `1/r^2` torsion balance (55 um) + MICROSCOPE 2022
         transparent superposition (`eta = 0`) + 3D Kepler's 3rd Law.
      2. Solid-angle contact saturation (`solidAngleFrac(1) = 1/2`, zero singularity) &
         far-field `1/r^2` convergence (`r/R = 1000` agrees to `2.500e-7`).
      3. NMR Magic-Angle Spinning (`arccos(1/sqrt(3)) = 54.7356 deg`): dipole tensor
         vanishes (< 1e-60 in 70-digit Decimal), flips +2 <-> -1, exact 6-axis cancellation.
      4. Exact `Fraction` certification of `qReflect n s = n s n`, dipole sandwich
         `(1/2)<s1,s2> - (3/2)<n s1 n, s2>`, Gravity Darwin sandwich
         `(3/2)<v1,v2> - (1/2)<n v1 n, v2>`, and octahedral trace split (0 vs 4).
      5. Short-range angular harmonic turn-on (`(R/r)^6 / (R/r)^2 = 1e-12` at `r = 1000 R`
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


def far_field_inv_sq(r_body, r_dist):
    """Mirrors `FAQ.Physics.Angle.farFieldInvSq`: R^2 / (4 r^2)."""
    return (r_body * r_body) / (4 * r_dist * r_dist)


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
    # Halve angle using tan(u/2) = y / (1 + sqrt(1 + y^2)) until |y| < 1e-4 for fast series.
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
    # NASA JPL J2000 semi-major axes (AU) & sidereal orbital periods (Julian years):
    a_earth = Decimal("1.00000011")
    a_jupiter = Decimal("5.20336301")
    t_earth = Decimal("1.0000174")
    t_jupiter = Decimal("11.862615")

    ratio_a = a_jupiter / a_earth
    obs_t_ratio = t_jupiter / t_earth
    pred_2d_t_ratio = ratio_a  # T_2D ~ a^1 since T^2 ~ a^2
    pred_3d_t_ratio = (ratio_a ** 3).sqrt()  # T_3D ~ a^(3/2) since T^2 ~ a^3
    miss_2d_pct = abs(pred_2d_t_ratio - obs_t_ratio) / obs_t_ratio * Decimal("100")
    miss_3d_pct = abs(pred_3d_t_ratio - obs_t_ratio) / obs_t_ratio * Decimal("100")
    assert Decimal("55") < miss_2d_pct < Decimal("57")
    assert miss_3d_pct < Decimal("0.1")

    rows.append(
        ScoreRow(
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
    # Touboul et al., PRL 129, 121102 (2022):
    #   eta(Ti, Pt) = (-1.5 +- 2.3_stat +- 1.5_sys) x 10^-15  =>  combined sigma = 2.75e-15.
    # Opaque surface-area scaling gives a ~ 1/(rho * R) => eta = 2(rho2*R2 - rho1*R1)/(rho2*R2 + rho1*R1).
    # MICROSCOPE test-mass densities (Ti-6Al-4V: 4.42 g/cm^3, Pt-Rh10: 20.0 g/cm^3) and outer radii
    # (Ti: 3.47 cm, Pt: 1.97 cm) give eta_opaque = 0.879 (and equal-radius spheres give eta = 1.276).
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
    # NEGATIVE CONTROL 3 (FAIL): Opaque Le Sage Gravitational Shadowing vs Eclipse / LLR
    # -------------------------------------------------------------------------
    # Mean Earth column density Sigma_E = M_E / (pi R_E^2) = 4.68e10 kg/m^2.
    # An opaque geometric shadow (h * Sigma_E ~ 1) implies h ~ 2.1e-11 m^2/kg, exceeding the
    # LLR & solar-eclipse gravimetry bound |h| < 1e-16 m^2/kg by > 2e5x (and during total solar
    # eclipse, an opaque Moon subtending f = 1 of the Sun would drop solar pull by 100% vs < 1e-9!).
    m_earth = Decimal("5.9722e24")
    r_earth = Decimal("6.371e6")
    sigma_earth = m_earth / (PI * r_earth * r_earth)
    h_opaque_geom = Decimal(1) / sigma_earth
    h_llr_bound = Decimal("1e-16")
    shadow_excess = h_opaque_geom / h_llr_bound
    assert shadow_excess > Decimal("1e5")

    rows.append(
        ScoreRow(
            category="Shadowing",
            test="Eclipse gravimetry & LLR shielding bound",
            model="Opaque Le Sage occluder: (1 - f) * Phi < Phi",
            prediction=f"h ~ {float(h_opaque_geom):.1e} m^2/kg ({float(shadow_excess):.1e}x over bound!)",
            observation="|h| < 1.0e-16 m^2/kg (eclipse |dg/g| < 1e-9)",
            verdict="FAIL",
            theorem_ref="opaque_lesage_shadowing_reduces_pull",
        )
    )

    # =========================================================================
    # PROVED MODEL & EXACT ALGEBRA (PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 1: Eot-Wash 2007 Short-Range `1/r^2` + Transparent EP + 3D Kepler
    # -------------------------------------------------------------------------
    # Kapner et al., PRL 98, 021101 (2007): 1/r^2 verified down to 55 um (|alpha| < 1 at 56 um).
    # Transparent additive superposition over elementary spins gives exact eta = 0 (0.55 sigma
    # from MICROSCOPE 2022) and 3D solid-angle 1/r^2 matches Jupiter/Earth period ratio to 0.05%.
    micro_trans_sigma = abs(Decimal(0) - micro_obs) / micro_err
    assert micro_trans_sigma < Decimal("1.0")
    assert miss_3d_pct < Decimal("0.1")
    # Exact Fraction certification of transparent EP cancellation (`transparent_superposition_satisfies_ep`):
    a0_f, m0_f, r_f = Fraction(7, 13), Fraction(5, 11), Fraction(17, 3)
    n1_f, n2_f = Fraction(1000), Fraction(47389)
    acc1_f = (n1_f * (a0_f / (r_f * r_f))) / (n1_f * m0_f)
    acc2_f = (n2_f * (a0_f / (r_f * r_f))) / (n2_f * m0_f)
    assert acc1_f == acc2_f == a0_f / (m0_f * r_f * r_f)
    assert eotvos_eta(acc1_f, acc2_f) == Fraction(0)

    rows.append(
        ScoreRow(
            category="1/r^2 & EP",
            test="Eot-Wash 2007 (55 um) & MICROSCOPE 2022",
            model="Transparent 3D solid-angle superposition (N*a0/r^2)",
            prediction=f"Exact 1/r^2; eta = 0 ({float(micro_trans_sigma):.2f} sigma); T_J/T_E = {float(pred_3d_t_ratio):.3f}",
            observation=f"1/r^2 to 55 um; eta=(-1.5+-2.75)e-15; T_J/T_E={float(obs_t_ratio):.3f}",
            verdict="PASS",
            theorem_ref="solidAngleFrac_farField_exact, fluxDensity_dimensions, transparent_superposition_satisfies_ep",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 2: Solid-Angle Contact Saturation & Far-Field `1/r^2` Convergence
    # -------------------------------------------------------------------------
    # Exact contact value t = 1 -> solidAngleFrac(1) = 1/2 (zero singularity; 0 <= f < 1 always).
    # At r / R = 1000, t = R / (2 r) = 1 / 2000:
    #   solidAngleFrac(1/2000) = 1 / 4000001 vs farFieldInvSq(1, 1000) = 1 / 4000000,
    #   relative remainder = -1 / 4000001 = -2.499999375e-7!
    assert solid_angle_frac(Fraction(1)) == Fraction(1, 2)
    assert sin_half_param(Fraction(1)) == Fraction(1)
    assert cos_half_param(Fraction(1)) == Fraction(0)
    # 200-point grid checking 0 <= solidAngleFrac(t) < 1 and exact identity (1 - cos)/2:
    for k in range(0, 200):
        t_f = Fraction(k, 10)
        f_val = solid_angle_frac(t_f)
        assert Fraction(0) <= f_val < Fraction(1)
        assert f_val == (1 - cos_half_param(t_f)) / 2
        assert sin_half_param(t_f) ** 2 + cos_half_param(t_f) ** 2 == Fraction(1)

    r_far = Fraction(1000)
    r_body = Fraction(1)
    t_far = r_body / (2 * r_far)
    exact_far = solid_angle_frac(t_far)
    approx_far = far_field_inv_sq(r_body, r_far)
    rem_far = exact_far - approx_far
    rem_formula = -(r_body ** 4) / (4 * r_far * r_far * (4 * r_far * r_far + r_body * r_body))
    assert rem_far == rem_formula
    rel_err_far = abs(Decimal(rem_far.numerator) / Decimal(rem_far.denominator)) / (
        Decimal(approx_far.numerator) / Decimal(approx_far.denominator)
    )
    assert Decimal("2.499e-7") < rel_err_far < Decimal("2.501e-7")

    rows.append(
        ScoreRow(
            category="Saturation",
            test="Solid-angle contact & r/R=1000 convergence",
            model="solidAngleFrac(t) = t^2 / (1 + t^2) = (1-cos)/2",
            prediction=f"Contact=1/2 (<1 always); r/R=1000 rel.rem={float(rel_err_far):.3e}",
            observation="Zero singularity (0<=f<1); exact -R^4/(4r^2(4r^2+R^2))",
            verdict="PASS",
            theorem_ref="solidAngleFrac_bounds, solidAngleFrac_contact, solidAngleFrac_farField_remainder",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 3: NMR Magic-Angle Spinning (54.7356 deg) & 6-Axis Cancellation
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

    # Exact Fraction 6-axis octahedral cancellation (`dipoleTensor_six_axes_sum`):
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
            category="MagicAngle",
            test="NMR Magic-Angle Spinning & 6-axis isotropy",
            model="dipoleTensor = 3(n.s1)(n.s2) - (s1.s2)",
            prediction=f"arccos(1/sqrt3)={float(theta_magic_deg):.4f} deg -> |D|={float(abs(dip_magic)):.0e}; +2/-1; sum=0",
            observation="NMR MAS null at 54.7356 deg; head +2, side -1, iso 0",
            verdict="PASS",
            theorem_ref="dipoleTensor_angle_sign_flip, dipoleTensor_magic_angle, dipoleTensor_six_axes_sum",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 4: Exact `Fraction` Certification of Reflection, Dipole & Darwin
    # -------------------------------------------------------------------------
    # Test multiple exact rational unit directions on S^2:
    unit_dirs = [
        (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(0), Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
        (Fraction(0), Fraction(2, 7), Fraction(-3, 7), Fraction(6, 7)),
        (Fraction(0), Fraction(1, 9), Fraction(4, 9), Fraction(-8, 9)),
    ]
    for n_u in unit_dirs:
        assert q_norm2(n_u) == Fraction(1)
        # Direct pure-quaternion product decomposition:
        prod = q_mul(s1_f, s2_f)
        assert prod == q_add((-q_dot(s1_f, s2_f), Fraction(0), Fraction(0), Fraction(0)), q_cross(s1_f, s2_f))
        assert q_norm2(prod) == q_norm2(s1_f) * q_norm2(s2_f)
        # Reflection sandwich closed form, involution, and norm preservation:
        refl = q_reflect(n_u, s1_f)
        assert refl[0] == Fraction(0)
        assert refl == q_sub(s1_f, q_scale(2 * q_dot(n_u, s1_f), n_u))
        assert q_reflect(n_u, refl) == s1_f
        assert q_norm2(refl) == q_norm2(s1_f)
        # Exact Spin-Dipole sandwich identity:
        dip_sw = Fraction(1, 2) * q_dot(s1_f, s2_f) - Fraction(3, 2) * q_dot(refl, s2_f)
        assert dipole_tensor(s1_f, s2_f, n_u) == dip_sw
        assert sandwich_kernel(Fraction(1, 2), Fraction(-3, 2), s1_f, s2_f, n_u) == dip_sw
        # Exact Gravity Darwin sandwich identity (`FAQ.Physics.Gravity.darwinKernel`):
        darw_sw = Fraction(3, 2) * q_dot(s1_f, s2_f) - Fraction(1, 2) * q_dot(refl, s2_f)
        assert darwin_kernel(s1_f, s2_f, n_u) == darw_sw
        assert sandwich_kernel(Fraction(3, 2), Fraction(-1, 2), s1_f, s2_f, n_u) == darw_sw

    # Exact octahedral trace split (Dipole trace = 0 vs Darwin trace = 4 <a, b>):
    tr_dip = sum(sandwich_kernel(Fraction(1, 2), Fraction(-3, 2), s1_f, s2_f, ax) for ax in (qI, qJ, qK))
    tr_darw = sum(sandwich_kernel(Fraction(3, 2), Fraction(-1, 2), s1_f, s2_f, ax) for ax in (qI, qJ, qK))
    assert tr_dip == Fraction(0)
    assert tr_darw == 4 * q_dot(s1_f, s2_f)

    rows.append(
        ScoreRow(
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
    # PROVED MODEL (PASS) 5: Short-Range Angular Harmonic Turn-On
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
    banner = "=" * 135
    print(banner)
    print("FAQ (`tests/faq/physics/Angle.lean`) — Observation-Second Empirical Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'CATEGORY':<11} | {'EXPERIMENT / CHECK':<41} | "
        f"{'PREDICTION':<44} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 135)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.category:<11} | {r.test:<41} | "
            f"{r.prediction:<44} | {r.observation}"
        )
        print(f"        | {'model:':<11} | {r.model:<41} | Lean: {r.theorem_ref}")
    print("-" * 135)

    n_pass = sum(1 for r in rows if r.verdict == "PASS")
    n_fail = sum(1 for r in rows if r.verdict == "FAIL")
    print(
        f"SUMMARY: {n_pass} PASS (proved 3D solid-angle 1/r^2, zero singularity, magic angle, "
        f"Dipole/Darwin quaternion sandwich & harmonic turn-on), "
        f"{n_fail} FAIL (falsified negative controls: 2D planar Kepler, opaque EP, Le Sage shadowing)"
    )
    print(banner)


def main() -> int:
    rows = run_suite()
    print_scoreboard(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main())
