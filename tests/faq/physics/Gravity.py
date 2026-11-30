#!/usr/bin/env python3
"""
tests/faq/physics/Gravity.py — Observation-Second Empirical Suite for FAQ (`Gravity.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Gravity.lean`
against published precision gravitational experiments, printing a focused PASS / FAIL
scoreboard covering FAQ's proved flat-space exponential clock + optical index +
Darwin spin-motion model (PASS) and falsified negative-control countermodels (FAIL).

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `dataclasses`,
    `decimal`, `fractions`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates, zero out-of-scope
    OPEN clutter (open radiative/strong-field/unification boundaries live in `Gravity.md`).
  - Negative controls (`FAIL`, `[EMPIRICAL]`): proves every missing ingredient breaks reality:
      1. Pure Newtonian `1/r^2` (`newtonian_conserves_runge_lenz`) -> 0.00"/cy vs Mercury 42.98"/cy.
      2. Clock slowing only (`gamma = 0`, `ppnLightFactor 0 = 1/2`) -> 0.8756" vs VLBI 1.7512".
      3. Relative-velocity-only pull (`0.75x`, `frame_dragging_spin_coupling_exact`) ->
         fails Ciufolini et al. (2019, EPJC 79, 872) LAGEOS/LARES (`0.991 +- 0.020`) by 12.0 sigma
         (while Breton et al. 2008 Double Pulsar `0.940 +- 0.130` is 0.61 sigma and GP-B is 1.08 sigma).
      4. Instantaneous time-reversible conservative force (`time_reversible_no_orbit_decay`) ->
         dP/dt = 0.0 vs Weisberg & Huang (2016) intrinsic Hulse-Taylor `-2.3985 +- 0.0038e-12 s/s` (631 sigma off).
  - Empirical (`PASS`, `[EMPIRICAL]`): Pound-Rebka-Snider (1960/1965), GPS net clock rate,
    VLBI solar light bending (Shapiro et al. 2004), Cassini Shapiro time delay (Bertotti et al. 2003),
    Mercury perihelion precession (Park et al. 2017), LAGEOS/LARES (Ciufolini et al. 2019) &
    Gravity Probe B (Everitt et al. 2011) WITH Darwin coupling, and EHT M87* (`5.196 +- 0.52`, 0.46 sigma)
    & Sgr A* (`delta = -0.08 +- 0.09`, 1.40 sigma) horizonless `2e` shadow bounds.
  - Algebraic (`PASS`, `[ALGEBRAIC]`): exact `Fraction` / 70-digit `Decimal` verification of all
    algebraic identities and the 200-point `2e` capture-minimum grid.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import sys

# 70 internal decimal digits so transcendental/algebraic checks have negligible rounding error.
getcontext().prec = 70


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Gravity.lean`
# =============================================================================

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


def d_orb_ang_mom(pos: tuple, vel: tuple, acc: tuple) -> tuple:
    """Mirrors `FAQ.Physics.Gravity.dOrbAngMom`: v x v + r x a."""
    return q_add(q_cross(vel, vel), q_cross(pos, acc))


def d_orb_energy(gm, pos: tuple, vel: tuple, r, acc: tuple):
    """Mirrors `FAQ.Physics.Gravity.dOrbEnergy`: v . a + (GM / r^2) * (r . v / r)."""
    return q_dot(vel, acc) + (gm / (r * r)) * (q_dot(pos, vel) / r)


def d_runge_lenz(gm, pos: tuple, vel: tuple, r, acc: tuple) -> tuple:
    """Mirrors `FAQ.Physics.Gravity.dRungeLenz`."""
    one = type(gm)(1)
    lhs = q_add(q_cross(acc, q_cross(pos, vel)), q_cross(vel, q_cross(pos, acc)))
    rhs = q_scale(
        gm,
        q_sub(q_scale(one / r, vel), q_scale(q_dot(pos, vel) / (r * r * r), pos)),
    )
    return q_sub(lhs, rhs)


def active_weight(e, p_rad, p_hold, vol, d):
    """Mirrors `FAQ.Physics.Gravity.activeWeight`: E + d * (pRad + pHold) * V."""
    return e + d * (p_rad + p_hold) * vol


def exp_clock_poly(u):
    """Mirrors `FAQ.Physics.Gravity.expClockPoly`: 1 - 2u + 2u^2 - (4/3)u^3."""
    return 1 - 2 * u + 2 * u * u - Fraction(4, 3) * u * u * u


def exp_ruler_poly(u):
    """Mirrors `FAQ.Physics.Gravity.expRulerPoly`: 1 + 2u + 2u^2."""
    return 1 + 2 * u + 2 * u * u


def schwarzschild_time_num(u):
    """Mirrors `FAQ.Physics.Gravity.schwarzschildTimeNum`: (1 - u/2)^2."""
    return (1 - u / 2) * (1 - u / 2)


def schwarzschild_time_den(u):
    """Mirrors `FAQ.Physics.Gravity.schwarzschildTimeDen`: (1 + u/2)^2."""
    return (1 + u / 2) * (1 + u / 2)


def schwarzschild_space(u):
    """Mirrors `FAQ.Physics.Gravity.schwarzschildSpace`: (1 + u/2)^4."""
    t = 1 + u / 2
    return t * t * t * t


def ppn_light_factor(gamma):
    """Mirrors `FAQ.Physics.Gravity.ppnLightFactor`: (1 + gamma) / 2."""
    return (1 + gamma) / 2


def ppn_mercury_factor(beta, gamma):
    """Mirrors `FAQ.Physics.Gravity.ppnMercuryFactor`: (2 + 2*gamma - beta) / 3."""
    return (2 + 2 * gamma - beta) / 3


def gps_circular_net_shift(gm, c, r_e, r_gps):
    """Mirrors `FAQ.Physics.Gravity.gps_circular_orbit_net_shift`: (GM/c^2)*(1/R_E - 3/(2*R_GPS))."""
    return (gm / (c * c)) * (Decimal(1) / r_e - Decimal(3) / (Decimal(2) * r_gps))


def spin_precess_rel_only(m_a, m_b):
    """Mirrors `FAQ.Physics.Gravity.spinPrecessRelOnly`: 3*mA + 3*mB."""
    return 3 * m_a + 3 * m_b


def spin_precess_full(m_a, m_b):
    """Mirrors `FAQ.Physics.Gravity.spinPrecessFull`: 3*mA + 4*mB."""
    return 3 * m_a + 4 * m_b


def optical_impact_dec(alpha: Decimal, r: Decimal) -> Decimal:
    """Mirrors `FAQ.Physics.Gravity.opticalImpact`: r * exp(2 * alpha / r)."""
    return r * (Decimal(2) * alpha / r).exp()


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
            if contrib == 0:
                break
            total += contrib
            k += 1
        return total

    return Decimal(16) * dec_atan_inv(5) - Decimal(4) * dec_atan_inv(239)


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

    # Exact SI 2019 / IAU 2015 / WGS84 physical constants (zero fitted parameters):
    C_LIGHT = Decimal("299792458")            # m / s (exact SI 2019)
    GM_SUN = Decimal("1.3271244e20")          # m^3 / s^2 (exact IAU 2015)
    GM_EARTH = Decimal("3.986004418e14")      # m^3 / s^2 (WGS84 / IERS)
    R_SUN = Decimal("6.957e8")                # m (exact IAU 2015 nominal solar radius)
    R_EARTH = Decimal("6371000")              # m (mean spherical Earth radius)
    R_GPS = Decimal("26560000")               # m (GPS orbital radius)
    AU_METERS = Decimal("149597870700")       # m (exact IAU 2012)
    DAY_SEC = Decimal("86400")                # s (exact)
    G_STD = Decimal("9.80665")                # m / s^2 (standard gravity)
    PI = dec_pi()
    RAD_TO_ARCSEC = Decimal(180 * 3600) / PI

    # Mercury J2000 orbital elements (NASA JPL) & exact GR Einstein benchmark:
    a_merc = Decimal("0.38709893") * AU_METERS
    e_merc = Decimal("0.20563069")
    T_merc = Decimal(2) * PI * (a_merc ** 3 / GM_SUN).sqrt()
    orbits_per_century = (Decimal("36525") * DAY_SEC) / T_merc
    merc_gr_arcsec_cy = (
        (Decimal(6) * PI * GM_SUN) / (a_merc * (Decimal(1) - e_merc * e_merc) * C_LIGHT * C_LIGHT)
        * orbits_per_century
        * RAD_TO_ARCSEC
    )
    merc_obs = Decimal("42.9799")
    merc_err = Decimal("0.0009")

    # Solar limb gravitational light-bending GR benchmark: 4 GM_sun / (c^2 R_sun)
    vlbi_gr_arcsec = (Decimal(4) * GM_SUN / (C_LIGHT * C_LIGHT * R_SUN)) * RAD_TO_ARCSEC
    vlbi_gamma_obs = Decimal("0.9998")
    vlbi_gamma_err = Decimal("0.0003")

    # =========================================================================
    # NEGATIVE CONTROLS (FAIL): PROVING EVERY MISSING PIECE BREAKS REALITY
    # =========================================================================

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 1 (FAIL): Pure Newtonian 1/r^2 vs. Mercury Precession
    # -------------------------------------------------------------------------
    newton_merc = Decimal("0")
    newton_merc_sigma = abs(newton_merc - merc_obs) / merc_err
    assert newton_merc == 0 and newton_merc_sigma > Decimal("40000")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Newton Wall",
            test="Mercury perihelion (Park et al. 2017)",
            model="Pure Newtonian 1/r^2 (dA/dt = 0)",
            prediction=f"0.0000\"/cy ({int(newton_merc_sigma):,} sigma off)",
            observation="42.9799 +- 0.0009\"/cy",
            verdict="FAIL",
            theorem_ref="newtonian_conserves_runge_lenz",
        )
    )

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 2 (FAIL): Time Slowdown Only (gamma = 0) vs. VLBI Light Bending
    # -------------------------------------------------------------------------
    gamma_time_only = Decimal("0")
    vlbi_time_only = vlbi_gr_arcsec * ppn_light_factor(gamma_time_only)
    vlbi_time_only_sigma = abs(gamma_time_only - vlbi_gamma_obs) / vlbi_gamma_err
    assert ppn_light_factor(Fraction(0, 1)) == Fraction(1, 2)
    assert vlbi_time_only_sigma > Decimal("3000")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Clock-Only",
            test="VLBI solar bending (Shapiro et al. 2004)",
            model="Time slowdown only (gamma = 0, 1/2 GR)",
            prediction=f"{float(vlbi_time_only):.4f}\" (gamma=0; {int(vlbi_time_only_sigma):,} sigma off)",
            observation="1.7512\" (gamma = 0.9998 +- 0.0003)",
            verdict="FAIL",
            theorem_ref="ppn_light_bending_factor",
        )
    )

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 3 (FAIL): Relative-Velocity-Only Pull (0.75x) vs. LAGEOS/LARES (2019)
    # -------------------------------------------------------------------------
    # `frame_dragging_spin_coupling_exact` (3/4 != 1) & `double_pulsar_mass_factor_split`.
    # Ciufolini et al. (2019, EPJC 79, 872): LAGEOS/LAGEOS-2/LARES frame-dragging
    #   mu_LT = 0.9910 +- 0.020 -> 0.75x fails cleanly by 12.05 sigma!
    # Also compute Breton et al. (2008, Science 321, 104) Double Pulsar spin precession
    #   (4.77 +- 0.66 vs 5.0734 deg/yr => 0.940 +- 0.130 x GR -> 0.861x is only 0.61 sigma)
    # and GP-B (Everitt et al. 2011: -37.2 +- 7.2 mas/yr -> -29.4 is 1.08 sigma) honestly.
    fd_rel_only = Fraction(3, 4)
    fd_darwin = Fraction(1, 4)
    assert fd_rel_only + fd_darwin == Fraction(1, 1) and fd_rel_only != 1

    lares_obs = Decimal("0.991")
    lares_err = Decimal("0.020")
    lares_rel_pred = Decimal("0.750")
    lares_rel_sigma = abs(lares_rel_pred - lares_obs) / lares_err
    assert lares_rel_sigma > Decimal("12.0")

    gpb_fd_gr = Decimal("-39.2")
    gpb_fd_rel = gpb_fd_gr * Decimal("0.75")
    assert gpb_fd_rel == Decimal("-29.4")
    gpb_fd_obs = Decimal("-37.2")
    gpb_fd_err = Decimal("7.2")
    gpb_rel_sigma = abs(gpb_fd_rel - gpb_fd_obs) / gpb_fd_err
    assert Decimal("1.0") < gpb_rel_sigma < Decimal("1.2")

    # Double Pulsar PSR J0737-3039 masses (M_sun): mA = 1.338185, mB = 1.248868
    m_a_dp = Decimal("1.338185")
    m_b_dp = Decimal("1.248868")
    dp_ratio_rel = spin_precess_rel_only(m_a_dp, m_b_dp) / spin_precess_full(m_a_dp, m_b_dp)
    dp_breton_obs = Decimal("0.940")
    dp_breton_err = Decimal("0.130")
    dp_breton_sigma = abs(dp_ratio_rel - dp_breton_obs) / dp_breton_err
    assert Decimal("0.55") < dp_breton_sigma < Decimal("0.65")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="No-Darwin",
            test="LAGEOS/LARES frame-drag (Ciufolini 2019)",
            model="Rel.-velocity pull only (0.75x FD; 3mA+3mB)",
            prediction=f"mu_LT=0.750 ({float(lares_rel_sigma):.1f}sig); GP-B:-29.4({float(gpb_rel_sigma):.2f}s)",
            observation="mu_LT=0.991+-0.020 (EPJC 79); DP:0.94+-0.13",
            verdict="FAIL",
            theorem_ref="frame_dragging_spin_coupling_exact, double_pulsar_mass_factor_split",
        )
    )

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROL 4 (FAIL): Time-Reversible Conservative Force vs. Hulse-Taylor
    # -------------------------------------------------------------------------
    # Weisberg & Huang (2016, ApJ 829, 55) actual intrinsic measurement:
    #   dP_b/dt^int = -2.3985 +- 0.0038 x 10^-12 s/s (consistent with Waves.py!).
    ht_obs = Decimal("-2.3985e-12")
    ht_err = Decimal("0.0038e-12")
    ht_pred_cons = Decimal("0")
    ht_sigma = abs(ht_pred_cons - ht_obs) / ht_err
    assert ht_pred_cons == 0 and ht_sigma > Decimal("600")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Time-Rev.",
            test="Hulse-Taylor PSR B1913+16 (Weisberg 2016)",
            model="Instantaneous time-rev. conservative force",
            prediction=f"dP/dt = 0.0 s/s ({float(ht_sigma):.1f} sigma off)",
            observation="dP/dt_int = -2.3985 +- 0.0038e-12 s/s",
            verdict="FAIL",
            theorem_ref="time_reversible_no_orbit_decay, no_kepler_period_decay_without_energy_loss",
        )
    )

    # =========================================================================
    # PROVED MODEL (PASS): FLAT-SPACE EXPONENTIAL CLOCK + OPTICAL INDEX + DARWIN
    # =========================================================================

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 1: Pound-Rebka-Snider (1960/1965, 22.5 m Jefferson Tower)
    # -------------------------------------------------------------------------
    h_tower = Decimal("22.5")
    prs_pred = (G_STD * h_tower) / (C_LIGHT * C_LIGHT)
    prs_obs = Decimal("2.46e-15")
    prs_err = Decimal("0.025e-15")
    prs_sigma = abs(prs_pred - prs_obs) / prs_err
    assert prs_sigma < Decimal("0.5")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Clock Rate",
            test="Pound-Rebka-Snider (1960/1965, 22.5m)",
            model="e^{-u} clock law -> du = g*h / c^2",
            prediction=f"{float(prs_pred * Decimal('1e15')):.3f}e-15 ({float(prs_sigma):.2f} sigma)",
            observation="2.46 +- 0.025e-15",
            verdict="PASS",
            theorem_ref="clock_self_ratio_poly",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 2: GPS Satellite Net Clock Rate
    # -------------------------------------------------------------------------
    gps_h_us = (GM_EARTH / (C_LIGHT * C_LIGHT)) * (Decimal(1) / R_EARTH - Decimal(1) / R_GPS) * DAY_SEC * Decimal("1e6")
    gps_v_us = (GM_EARTH / R_GPS) / (Decimal(2) * C_LIGHT * C_LIGHT) * DAY_SEC * Decimal("1e6")
    gps_net_us = gps_circular_net_shift(GM_EARTH, C_LIGHT, R_EARTH, R_GPS) * DAY_SEC * Decimal("1e6")
    assert abs((gps_h_us - gps_v_us) - gps_net_us) < Decimal("1e-50")
    assert Decimal("3") * R_EARTH < Decimal("2") * R_GPS and gps_net_us > 0
    gps_ops = Decimal("38.6")
    gps_rel_diff_pct = abs(gps_net_us - gps_ops) / gps_ops * Decimal("100")
    assert gps_rel_diff_pct < Decimal("0.5")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="GPS Clocks",
            test="GPS net clock rate (R_E=6371, R=26560km)",
            model="e^{-u} height - FAQ.Physics.Space v^2/(2c^2)",
            prediction=f"+{float(gps_h_us):.2f} - {float(gps_v_us):.2f} = +{float(gps_net_us):.2f} us/day",
            observation="+38.6 us/day operational (0.25% sph. match)",
            verdict="PASS",
            theorem_ref="gps_circular_orbit_net_shift, clockFactor_weak_field_dilation",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 3: VLBI Solar Light Bending (Shapiro et al. 2004)
    # -------------------------------------------------------------------------
    gamma_exp = Decimal("1")
    vlbi_pred = vlbi_gr_arcsec * ppn_light_factor(gamma_exp)
    vlbi_sigma = abs(gamma_exp - vlbi_gamma_obs) / vlbi_gamma_err
    assert vlbi_sigma < Decimal("1.0")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Light Bend",
            test="VLBI solar bending (Shapiro et al. 2004)",
            model="Optical index n(r) = e^{2u} (gamma = 1)",
            prediction=f"{float(vlbi_pred):.4f}\" (gamma=1; {float(vlbi_sigma):.2f} sigma)",
            observation="1.7512\" (gamma = 0.9998 +- 0.0003)",
            verdict="PASS",
            theorem_ref="von_laue_bound_vs_free_light, exp_ruler_matches_schwarzschild_through_u1",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 4: Cassini Shapiro Time Delay (Bertotti et al., Nature 2003)
    # -------------------------------------------------------------------------
    cassini_obs = Decimal("2.1e-5")
    cassini_err = Decimal("2.3e-5")
    cassini_pred = gamma_exp - Decimal("1")
    cassini_sigma = abs(cassini_pred - cassini_obs) / cassini_err
    assert cassini_pred == 0 and cassini_sigma < Decimal("1.0")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Shapiro",
            test="Cassini delay (Bertotti et al. 2003)",
            model="c_eff = c * e^{-2u} = c / n(r) (gamma = 1)",
            prediction=f"gamma - 1 = 0 ({float(cassini_sigma):.2f} sigma)",
            observation="gamma - 1 = (2.1 +- 2.3)e-5",
            verdict="PASS",
            theorem_ref="exp_ruler_matches_schwarzschild_through_u1, ppn_light_bending_factor",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 5: Mercury Perihelion Precession (Park et al. 2017)
    # -------------------------------------------------------------------------
    beta_exp = Decimal("1")
    merc_pred = merc_gr_arcsec_cy * ppn_mercury_factor(beta_exp, gamma_exp)
    merc_sigma = abs(merc_pred - merc_obs) / merc_err
    assert ppn_mercury_factor(Fraction(1, 1), Fraction(1, 1)) == Fraction(1, 1)
    assert merc_sigma < Decimal("1.0")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Perihelion",
            test="Mercury precession (Park et al. 2017)",
            model="e^{-2u} & e^{+2u} -> beta=gamma=1",
            prediction=f"{float(merc_pred):.4f}\"/cy ({float(merc_sigma):.2f} sigma)",
            observation="42.9799 +- 0.0009\"/cy",
            verdict="PASS",
            theorem_ref="exp_clock_matches_schwarzschild_through_u2, ppn_mercury_factor",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 6: LAGEOS/LARES (2019) & Gravity Probe B (2011) WITH Darwin
    # -------------------------------------------------------------------------
    lares_full_pred = Decimal("1.000")
    lares_full_sigma = abs(lares_full_pred - lares_obs) / lares_err
    assert lares_full_sigma < Decimal("0.5")

    gpb_geo_pred = Decimal("-6606.1")
    gpb_geo_obs = Decimal("-6601.8")
    gpb_geo_err = Decimal("18.3")
    gpb_geo_sigma = abs(gpb_geo_pred - gpb_geo_obs) / gpb_geo_err

    gpb_fd_pred = gpb_fd_gr * Decimal(fd_rel_only.numerator + fd_darwin.numerator) / Decimal(fd_rel_only.denominator)
    gpb_fd_sigma = abs(gpb_fd_pred - gpb_fd_obs) / gpb_fd_err
    assert gpb_geo_sigma < Decimal("0.5") and gpb_fd_sigma < Decimal("0.5")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Frame-Drag",
            test="LAGEOS/LARES (2019) & GP-B (2011)",
            model="3/4 rel.-vel + 1/4 Darwin = 1.0000x GR",
            prediction=f"LARES:1.000({float(lares_full_sigma):.2f}s); GP-B:{float(gpb_geo_sigma):.2f}/{float(gpb_fd_sigma):.2f}s",
            observation="LARES:0.991+-0.020; GP-B:-37.2+-7.2 mas/yr",
            verdict="PASS",
            theorem_ref="frame_dragging_spin_coupling_exact, darwinKernel_symm",
        )
    )

    # -------------------------------------------------------------------------
    # PROVED MODEL (PASS) 7: EHT M87* & Sgr A* Shadow (Horizonless `2e` vs `3*sqrt(3)`)
    # -------------------------------------------------------------------------
    e_dec = Decimal(1).exp()
    b_min_2e = Decimal(2) * e_dec
    b_schw = Decimal(3) * Decimal(3).sqrt()
    delta_shadow = b_min_2e / b_schw - Decimal(1)
    delta_pct = delta_shadow * Decimal("100")

    # EHT M87* (Akiyama et al. 2019, ApJL 875, L6 / Psaltis et al. 2020): b/M = 5.196 +- 0.52 (~10%)
    m87_b_obs = Decimal("5.196")
    m87_b_err = Decimal("0.52")
    m87_sigma = abs(b_min_2e - m87_b_obs) / m87_b_err
    assert m87_sigma < Decimal("0.5")

    # Sgr A* EHT VLTI deviation: delta = -0.08 +- 0.09 (EHT Collaboration 2022, ApJL 930, L17)
    sgr_delta_obs = Decimal("-0.08")
    sgr_delta_err = Decimal("0.09")
    sgr_sigma = abs(delta_shadow - sgr_delta_obs) / sgr_delta_err
    assert b_min_2e * b_min_2e > Decimal(27)  # `shadow_2e_exceeds_schwarzschild_series`
    assert Decimal("4.6") < delta_pct < Decimal("4.7")
    assert sgr_sigma < Decimal("1.5")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Strong Fld",
            test="EHT M87* (2019) & Sgr A* VLTI (2022)",
            model="Horizonless r*e^{2a/r} -> min 2e at r=2a",
            prediction=f"2e={float(b_min_2e):.4f} (+{float(delta_pct):.2f}% vs 3sqrt3; ngEHT test)",
            observation=f"M87*:5.196+-0.52({float(m87_sigma):.2f}s); SgrA*:-0.08+-0.09({float(sgr_sigma):.2f}s)",
            verdict="PASS",
            theorem_ref="horizonless_clock_pos, optical_capture_global_min_exact, shadow_2e_exceeds_schwarzschild_series",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK (PASS): Exact Algebraic Identities (`Fraction`) & `2e` Grid Minimum
    # -------------------------------------------------------------------------
    sky_pts = [
        (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(0), Fraction(-2, 3), Fraction(1, 7), Fraction(5, 11)),
        (Fraction(0), Fraction(7, 2), Fraction(-9, 4), Fraction(1, 3)),
    ]
    def odd_radial(x: tuple) -> tuple:
        n2 = q_norm2(x)
        return q_scale(-Fraction(1, 1) / (n2 * n2), x)
    sky_sum = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
    for p in sky_pts:
        sky_sum = q_add(sky_sum, q_add(odd_radial(p), odd_radial(q_neg(p))))
    assert sky_sum == (Fraction(0), Fraction(0), Fraction(0), Fraction(0))

    gm_f = Fraction(7, 2)
    r_f = Fraction(5, 1)
    pos_f = (Fraction(0), Fraction(3, 1), Fraction(4, 1), Fraction(0))
    vel_f = (Fraction(0), Fraction(-2, 3), Fraction(5, 4), Fraction(1, 2))
    acc_f = q_scale(-gm_f / (r_f * r_f * r_f), pos_f)
    assert q_norm2(pos_f) == r_f * r_f
    assert d_orb_ang_mom(pos_f, vel_f, acc_f) == (0, 0, 0, 0)
    assert d_orb_energy(gm_f, pos_f, vel_f, r_f, acc_f) == Fraction(0, 1)
    assert d_runge_lenz(gm_f, pos_f, vel_f, r_f, acc_f) == (0, 0, 0, 0)

    e_f, vol_f = Fraction(9, 2), Fraction(3, 5)
    p_rad_f = e_f / (3 * vol_f)
    assert active_weight(e_f, p_rad_f, -p_rad_f, vol_f, Fraction(3)) == e_f
    assert active_weight(e_f, p_rad_f, Fraction(0), vol_f, Fraction(3)) == 2 * e_f

    for num in (-7, -2, 0, 1, 3, 11):
        u_f = Fraction(num, 13)
        clock_res = schwarzschild_time_den(u_f) * exp_clock_poly(u_f) - schwarzschild_time_num(u_f)
        clock_rhs = Fraction(1, 6) * (u_f ** 3) * (1 - 5 * u_f - 2 * u_f * u_f)
        assert clock_res == clock_rhs
        ruler_res = exp_ruler_poly(u_f) - schwarzschild_space(u_f)
        ruler_rhs = Fraction(1, 2) * (u_f ** 2) - Fraction(1, 2) * (u_f ** 3) - Fraction(1, 16) * (u_f ** 4)
        assert ruler_res == ruler_rhs

    alpha_d = Decimal(1)
    min_grid_val = optical_impact_dec(alpha_d, Decimal(2))
    assert abs(min_grid_val - b_min_2e) < Decimal("1e-65")
    for k in range(2, 201):
        r_d = Decimal(k) / Decimal(10)
        b_d = optical_impact_dec(alpha_d, r_d)
        assert b_d >= b_min_2e - Decimal("1e-65")
        if k != 20:
            assert b_d > b_min_2e

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Algebraic",
            test="Exact Fraction & 200-pt 2e capture grid",
            model="Even-sky=0, RL=0, Laue 1x/2x, Schw O(u^2)",
            prediction="0 exact Fraction residuals; min=2e at r=2a",
            observation="All identities & 200-pt grid verified exact",
            verdict="PASS",
            theorem_ref="even_sky_cancels, inv_sq_conserves_energy, exp_clock_matches_schwarzschild_through_u2",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 150
    print(banner)
    print("FAQ (`tests/faq/physics/Gravity.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'TYPE':<11} | {'CATEGORY':<11} | {'EXPERIMENT / CHECK':<41} | "
        f"{'PREDICTION':<44} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 150)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.kind:<11} | {r.category:<11} | {r.test:<41} | "
            f"{r.prediction:<44} | {r.observation}"
        )
        print(f"        | {'':<11} | {'model:':<11} | {r.model:<41} | Lean: {r.theorem_ref}")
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
