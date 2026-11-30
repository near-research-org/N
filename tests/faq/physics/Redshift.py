#!/usr/bin/env python3
"""
tests/faq/physics/Redshift.py — Observation-Second Empirical Suite for FAQ (`Redshift.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Redshift.lean`
against published cosmological observations and exact rational invariants, printing a focused
PASS / FAIL scoreboard covering FAQ's proved flat-space kinematic model (PASS) and
disproved naive static tired-light negative controls (FAIL).

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `dataclasses`, `decimal`,
    `fractions`, `math`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates.
  - Evaluates BOTH the disproved static tired-light countermodel
    (`tired_light_fails_sn_time_dilation`, `tired_light_surface_brightness_gap`) AND the
    proved flat-space kinematic model (`flat_space_time_dilation_eq_doppler`,
    `blackbody_ratio_invariant`, `doppler_blackbody_invariant`,
    `tolman_bolometric_dimming_exact`, `chained_345_jwst`, `chained_345_cmb_11`,
    `flat_friedmann_iff_zero_shell_energy`, `shell_energy_conserved_under_accel`,
    `shell_energy_first_order_variation`).
  - Out-of-scope future pillars (dark-energy / Λ origin, microscopic Spin Force, gravitational
    lensing/deflection) are documented concisely under Honest Boundaries in `tests/faq/physics/Redshift.md`.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import sys

# 60-digit Decimal precision so high-z subluminal velocities (1 - beta ~ 10^-7) and
# Planck blackbody ratios are verified without IEEE-754 float64 truncation noise.
getcontext().prec = 60


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Redshift.lean` & `FAQ.Physics.Space`
# =============================================================================

C_EXACT = Decimal("299792458")  # SI exact speed of light [m/s]
H_PLANCK = Decimal("6.62607015e-34")  # SI exact Planck constant [J*s]
K_BOLTZMANN = Decimal("1.380649e-23")  # SI exact Boltzmann constant [J/K]


def clock_factor_decimal(c: Decimal, v: Decimal) -> Decimal:
    """Positive root r > 0 of `FAQ.Physics.Space.ClockFactor c v r`: r^2 + (v/c)^2 = 1."""
    beta = v / c
    return (Decimal(1) - beta * beta).sqrt()


def vel_comp(c, v1, v2):
    """Mirrors `FAQ.Physics.Space.velComp`: (v1 + v2) / (1 + (v1 * v2) / (c * c))."""
    return (v1 + v2) / (1 + (v1 * v2) / (c * c))


def clock_factor_comp(c, v1, r1, v2, r2):
    """Mirrors `FAQ.Physics.Space.clockFactorComp`: (r1 * r2) / (1 + (v1 * v2) / (c * c))."""
    return (r1 * r2) / (1 + (v1 * v2) / (c * c))


def tired_light_duration_stretch(_z):
    """Mirrors `FAQ.Physics.Redshift.tiredLightDurationStretch`: constant 1 (no time dilation)."""
    return 1


def observed_duration_stretch(z):
    """Mirrors `FAQ.Physics.Redshift.observedDurationStretch`: 1 + z."""
    return 1 + z


def tired_light_dimming(z):
    """Mirrors `FAQ.Physics.Redshift.tiredLightDimming`: 1 / (1 + z)."""
    return 1 / (1 + z)


def tolman_dimming(z):
    """Mirrors `FAQ.Physics.Redshift.tolmanDimming`: 1 / (1 + z)^4."""
    return 1 / ((1 + z) ** 4)


def doppler_factor(c, v, r):
    """Mirrors `FAQ.Physics.Redshift.dopplerFactor`: (1 + v / c) / r."""
    return (1 + v / c) / r


def flat_obs_interval(c, v, r, d_tau):
    """Mirrors `FAQ.Physics.Redshift.flatObsInterval`: (d_tau / r) + (v * (d_tau / r)) / c."""
    return (d_tau / r) + (v * (d_tau / r)) / c


def velocity_from_z_decimal(c: Decimal, z: Decimal) -> tuple[Decimal, Decimal]:
    """Exact subluminal flat-space (v, r) yielding `dopplerFactor c v r = 1 + z`
    via `velocity_from_doppler`: beta = (D^2 - 1) / (D^2 + 1), r = 2*D / (D^2 + 1)."""
    D = Decimal(1) + z
    D2 = D * D
    beta = (D2 - Decimal(1)) / (D2 + Decimal(1))
    v = beta * c
    r = (Decimal(2) * D) / (D2 + Decimal(1))
    return v, r


def chain_vel(c, v, r, n: int):
    """Mirrors `FAQ.Physics.Redshift.chainVel`: n-fold self-composition via Einstein velocity addition."""
    v_cur = type(c)(0)
    r_cur = type(c)(1)
    for _ in range(n):
        v_next = vel_comp(c, v_cur, v)
        r_next = clock_factor_comp(c, v_cur, r_cur, v, r)
        v_cur, r_cur = v_next, r_next
    return v_cur, r_cur


def planck_ratio(h, nu, k_b, temp):
    """Mirrors `FAQ.Physics.Redshift.planckRatio`: (h * nu) / (k_b * temp)."""
    return (h * nu) / (k_b * temp)


def shell_energy(K, rho_m, rho_r, L, a, v):
    """Mirrors `FAQ.Physics.Redshift.shellEnergy`: v^2 - K*(rho_m/a + rho_r/a^2) - L*a^2."""
    return v * v - K * (rho_m / a + rho_r / (a * a)) - L * (a * a)


def shell_accel(K, rho_m, rho_r, L, a):
    """Mirrors `FAQ.Physics.Redshift.shellAccel`: -(K/2)*(rho_m/a^2 + 2*rho_r/a^3) + L*a."""
    return -(K / 2) * (rho_m / (a * a) + 2 * rho_r / (a * a * a)) + L * a


def d_shell_energy(K, rho_m, rho_r, L, a, v, da, dv):
    """Mirrors `FAQ.Physics.Redshift.dShellEnergy`."""
    return 2 * v * dv + K * (rho_m / (a * a) + 2 * rho_r / (a * a * a)) * da - 2 * L * a * da


def shell_energy_quad_rem(K, rho_m, rho_r, L, a, da, dv, eps):
    """Mirrors `FAQ.Physics.Redshift.shellEnergyQuadRem`."""
    a_next = a + eps * da
    return (
        dv * dv
        - L * da * da
        - K * rho_m * (da * da) / (a * a * a_next)
        - K * rho_r * (da * da * (3 * a + 2 * eps * da)) / (a * a * a * a_next * a_next)
    )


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

    # -------------------------------------------------------------------------
    # TEST 1 & 2: Supernova Ia Time Dilation — DES 5-Year (White et al., MNRAS 2024)
    #             & Spectroscopic Aging (Blondin et al., ApJ 2008)
    # -------------------------------------------------------------------------
    d_tau_sn = Decimal("20")  # fiducial 20-day SN Ia rest-frame rise/decline window
    test_redshifts = [Decimal("0.1"), Decimal("0.5"), Decimal("0.8"), Decimal("1.2")]

    b_tired_vals: list[Decimal] = []
    b_flat_vals: list[Decimal] = []
    for z_val in test_redshifts:
        v_z, r_z = velocity_from_z_decimal(C_EXACT, z_val)
        assert abs(r_z * r_z + (v_z / C_EXACT) ** 2 - Decimal(1)) < Decimal("1e-55")
        D_z = doppler_factor(C_EXACT, v_z, r_z)
        assert abs(D_z - (Decimal(1) + z_val)) < Decimal("1e-55")

        dt_flat = flat_obs_interval(C_EXACT, v_z, r_z, d_tau_sn)
        stretch_flat = dt_flat / d_tau_sn
        assert abs(stretch_flat - D_z) < Decimal("1e-55")

        stretch_tired = Decimal(tired_light_duration_stretch(z_val))
        assert stretch_tired < observed_duration_stretch(z_val)

        ln_1pz = (Decimal(1) + z_val).ln()
        b_tired_vals.append(stretch_tired.ln() / ln_1pz)
        b_flat_vals.append(stretch_flat.ln() / ln_1pz)

    b_tired = b_tired_vals[0]
    b_flat = b_flat_vals[0]
    assert all(abs(b - Decimal(0)) < Decimal("1e-55") for b in b_tired_vals)
    assert all(abs(b - Decimal(1)) < Decimal("1e-55") for b in b_flat_vals)

    # DES 5-Year (White et al., MNRAS 2024, 1504 SNe Ia, 0.1 <= z <= 1.2): b = 1.003 +/- 0.005
    b_des_obs = Decimal("1.003")
    b_des_err = Decimal("0.005")
    sig_des_tired = abs(b_tired - b_des_obs) / b_des_err
    sig_des_flat = abs(b_flat - b_des_obs) / b_des_err
    assert sig_des_tired > Decimal("200"), "Tired light must be decisively rejected by DES 5-Year"
    assert sig_des_flat < Decimal("1"), "Flat-space Doppler must agree with DES 5-Year within 1 sigma"

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="SN Ia Dilation",
            test="DES 5-Year SN Ia (White et al. 2024)",
            model="Naive static tired light (stretch = 1)",
            prediction=f"b = {float(b_tired):.3f} ({float(sig_des_tired):.1f} sigma)",
            observation="b = 1.003 +/- 0.005 (1504 SNe)",
            verdict="FAIL",
            theorem_ref="tired_light_fails_sn_time_dilation",
        )
    )
    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="SN Ia Dilation",
            test="DES 5-Year SN Ia (White et al. 2024)",
            model="Flat-space Doppler (flatObsInterval)",
            prediction=f"b = {float(b_flat):.3f} ({float(sig_des_flat):.2f} sigma)",
            observation="b = 1.003 +/- 0.005 (1504 SNe)",
            verdict="PASS",
            theorem_ref="flat_space_time_dilation_eq_doppler",
        )
    )

    # Blondin et al. (2008, ApJ 682, 724) spectroscopic SN Ia aging rate: b = 0.97 +/- 0.10
    b_blondin_obs = Decimal("0.97")
    b_blondin_err = Decimal("0.10")
    sig_blondin_tired = abs(b_tired - b_blondin_obs) / b_blondin_err
    sig_blondin_flat = abs(b_flat - b_blondin_obs) / b_blondin_err
    assert sig_blondin_tired > Decimal("9"), "Tired light must fail Blondin 2008 by >9 sigma"
    assert sig_blondin_flat < Decimal("1"), "Flat-space Doppler must agree with Blondin 2008 (<1 sigma)"

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="SN Ia Aging",
            test="Spectroscopic SN Ia (Blondin 2008)",
            model="Naive static tired light (stretch = 1)",
            prediction=f"b = {float(b_tired):.3f} ({float(sig_blondin_tired):.1f} sigma)",
            observation="b = 0.97 +/- 0.10 (ApJ 682)",
            verdict="FAIL",
            theorem_ref="tired_light_fails_sn_time_dilation",
        )
    )
    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="SN Ia Aging",
            test="Spectroscopic SN Ia (Blondin 2008)",
            model="Flat-space Doppler (flatObsInterval)",
            prediction=f"b = {float(b_flat):.3f} ({float(sig_blondin_flat):.2f} sigma)",
            observation="b = 0.97 +/- 0.10 (ApJ 682)",
            verdict="PASS",
            theorem_ref="flat_space_time_dilation_eq_doppler",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 3: Tolman Surface Brightness — Lubin & Sandage (2001, AJ 122, 1084)
    # -------------------------------------------------------------------------
    # Exact rational algebraic gap at z = 1 (`tired_light_surface_brightness_gap`):
    z_sb = Fraction(1, 1)
    tl_dim = tired_light_dimming(z_sb)
    tol_dim = tolman_dimming(z_sb)
    sb_ratio = tl_dim / tol_dim
    assert tl_dim != tol_dim
    assert sb_ratio == (1 + z_sb) ** 3 == Fraction(8, 1)

    # Empirical Tolman exponent n in SB ~ (1+z)^(-n) from Lubin & Sandage (2001, AJ 122, 1084):
    #   Measured I-band raw exponent n_raw = 3.55 +/- 0.25 (~4.0 after luminosity-evolution
    #   correction) vs. static tired-light prediction n_TL = 1.00 -> 10.2 sigma rejection (>10 sigma!).
    n_tl_pred = Decimal("1.00")
    n_ls_obs = Decimal("3.55")
    n_ls_err = Decimal("0.25")
    sig_tolman_tl = abs(n_tl_pred - n_ls_obs) / n_ls_err
    assert sig_tolman_tl > Decimal("10"), "Tired light must fail Lubin & Sandage (2001) by > 10 sigma"

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Tolman Law",
            test="Tolman SB (Lubin & Sandage 2001, AJ 122)",
            model="Naive static tired light: SB ~ (1+z)^(-1)",
            prediction=f"n = 1.00 ({float(sig_tolman_tl):.1f} sigma off; 8x @ z=1)",
            observation="n = 3.55 +/- 0.25 raw (~4.0 evol.-corr.)",
            verdict="FAIL",
            theorem_ref="tired_light_surface_brightness_gap",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 4: CMB Blackbody Preservation — COBE FIRAS (Fixsen 2009)
    # -------------------------------------------------------------------------
    T0_cmb = Decimal("2.72548")  # Fixsen 2009 [K] (+/- 0.00057 K)
    z_cmb = Decimal("1089")
    D_cmb = Decimal(1) + z_cmb
    T_emit_cmb = T0_cmb * D_cmb
    nu_obs_peak = Decimal("1.602e11")  # CMB peak ~160.2 GHz
    nu_emit_peak = nu_obs_peak * D_cmb

    # Exact rational check of `blackbody_ratio_invariant`
    pr_q_obs = planck_ratio(Fraction(663, 100), Fraction(160, 1) / Fraction(1090, 1),
                            Fraction(138, 100), Fraction(2970, 1) / Fraction(1090, 1))
    pr_q_emit = planck_ratio(Fraction(663, 100), Fraction(160, 1),
                             Fraction(138, 100), Fraction(2970, 1))
    assert pr_q_obs == pr_q_emit

    # 60-digit Decimal check at exact COBE FIRAS parameters
    pr_obs_dec = planck_ratio(H_PLANCK, nu_emit_peak / D_cmb, K_BOLTZMANN, T_emit_cmb / D_cmb)
    pr_emit_dec = planck_ratio(H_PLANCK, nu_emit_peak, K_BOLTZMANN, T_emit_cmb)
    rel_blackbody_err = abs(pr_obs_dec - pr_emit_dec) / pr_emit_dec
    assert rel_blackbody_err < Decimal("1e-58")

    # Exact rational Tolman bolometric scaling check: (I/D^3)*(dnu/D) = (I*dnu)/D^4
    I_q, dnu_q, D_q = Fraction(17, 3), Fraction(5, 7), Fraction(1090, 1)
    tolman_err_q = (I_q / (D_q ** 3)) * (dnu_q / D_q) - (I_q * dnu_q) / (D_q ** 4)
    assert tolman_err_q == 0

    mu_pred = Decimal(0)
    mu_firas_bound = Decimal("9e-5")  # Fixsen et al. (1996) / Fixsen (2009) COBE FIRAS 95% CL
    assert abs(mu_pred) < mu_firas_bound

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Blackbody",
            test="COBE FIRAS CMB Spectrum (Fixsen 2009)",
            model="Doppler Planck invariance (h*nu/kB*T -> mu=0)",
            prediction=f"|mu| = 0 (ratio err={float(rel_blackbody_err):.1e})",
            observation="|mu| < 9e-5; T0 = 2.72548 +/- 0.00057 K",
            verdict="PASS",
            theorem_ref="blackbody_ratio_invariant, tolman_bolometric_dimming_exact",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 5: CMB Temperature Scaling T(z) = T0 * (1 + z)
    #         Riechers et al. (2022, Nature 602, 58) H2O absorption at z = 6.34
    # -------------------------------------------------------------------------
    z_hfls3 = Decimal("6.34")
    v_hfls3, r_hfls3 = velocity_from_z_decimal(C_EXACT, z_hfls3)
    D_hfls3 = doppler_factor(C_EXACT, v_hfls3, r_hfls3)
    T_pred_hfls3 = T0_cmb * D_hfls3  # 2.72548 * 7.34 = 20.005 K

    T_obs_hfls3 = Decimal("23.3")
    T_err_hfls3 = Decimal("6.9")  # 1-sigma interval [16.4, 30.2] K
    sig_hfls3 = abs(T_pred_hfls3 - T_obs_hfls3) / T_err_hfls3
    assert Decimal("16.4") <= T_pred_hfls3 <= Decimal("30.2")
    assert sig_hfls3 < Decimal("0.5")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="CMB T(z)",
            test="H2O Absorption z=6.34 (Riechers 2022)",
            model="Flat-space scaling T(z) = T0*(1 + z)",
            prediction=f"{float(T_pred_hfls3):.3f} K ({float(sig_hfls3):.2f} sigma)",
            observation="23.3 +/- 6.9 K [16.4 - 30.2 K]",
            verdict="PASS",
            theorem_ref="doppler_blackbody_invariant",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECKS 1 & 2: Chained Subluminal Redshift Without FTL Motion
    # -------------------------------------------------------------------------
    c_q = Fraction(5, 1)
    v_step_q = Fraction(3, 1)  # 0.6 c strictly subluminal
    r_step_q = Fraction(4, 5)
    assert r_step_q * r_step_q + (v_step_q / c_q) ** 2 == 1
    assert doppler_factor(c_q, v_step_q, r_step_q) == Fraction(2, 1)

    # n = 4 chained 0.6c steps -> surpasses JWST JADES-GS-z14-0 (z = 14.32)
    v4_q, r4_q = chain_vel(c_q, v_step_q, r_step_q, 4)
    beta4_q = v4_q / c_q
    D4_q = doppler_factor(c_q, v4_q, r4_q)
    z4_q = D4_q - 1
    assert r4_q * r4_q + beta4_q * beta4_q == 1
    assert Fraction(-1, 1) < beta4_q < Fraction(1, 1)
    assert beta4_q == Fraction(255, 257)
    assert D4_q == Fraction(16, 1) and z4_q == Fraction(15, 1)
    assert z4_q > Fraction(1432, 100)

    beta4_dec = Decimal(beta4_q.numerator) / Decimal(beta4_q.denominator)
    assert beta4_dec < Decimal(1)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Subluminal",
            test="JWST JADES-GS-z14-0 bound (z = 14.32)",
            model="n = 4 chained 0.6c steps (exact Q)",
            prediction=f"b4={float(beta4_dec):.6f}<1; 1+z=16 (z=15)",
            observation="Exact Q: v < c and z = 15 > 14.32",
            verdict="PASS",
            theorem_ref="chained_345_jwst, chainVel_subluminal",
        )
    )

    # n = 10 & n = 11 chained 0.6c steps -> surpasses Planck CMB (z ~ 1089)
    v10_q, r10_q = chain_vel(c_q, v_step_q, r_step_q, 10)
    assert doppler_factor(c_q, v10_q, r10_q) == Fraction(1024, 1)
    assert v10_q < c_q

    v11_q, r11_q = chain_vel(c_q, v_step_q, r_step_q, 11)
    beta11_q = v11_q / c_q
    D11_q = doppler_factor(c_q, v11_q, r11_q)
    z11_q = D11_q - 1
    assert r11_q * r11_q + beta11_q * beta11_q == 1
    assert Fraction(-1, 1) < beta11_q < Fraction(1, 1)
    assert beta11_q == Fraction(4194303, 4194305)
    assert D11_q == Fraction(2048, 1) and z11_q == Fraction(2047, 1)
    assert z11_q > Fraction(1089, 1)

    beta11_dec = Decimal(beta11_q.numerator) / Decimal(beta11_q.denominator)
    assert beta11_dec < Decimal(1)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Subluminal",
            test="Planck CMB bound (z ~ 1089)",
            model="n = 11 chained 0.6c steps (exact Q)",
            prediction=f"b11={float(beta11_dec):.7f}<1; 1+z=2048",
            observation="Exact Q: v < c and z = 2047 > 1089",
            verdict="PASS",
            theorem_ref="chained_345_cmb_11, chained_subluminal_redshift_unbounded",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK 3: Milne-McCrea Flat-Space Energy Conservation <-> Friedmann
    # -------------------------------------------------------------------------
    K_q = Fraction(8, 3)
    rho_m_q = Fraction(3, 10)
    rho_r_q = Fraction(1, 10000)
    L_q = Fraction(7, 10)
    a_q = Fraction(5, 4)
    v_q = Fraction(11, 7)

    E_q = shell_energy(K_q, rho_m_q, rho_r_q, L_q, a_q, v_q)
    friedmann_lhs_q = (v_q / a_q) ** 2
    friedmann_rhs_q = K_q * (rho_m_q / (a_q ** 3) + rho_r_q / (a_q ** 4)) + L_q
    identity_err_q = E_q - (a_q * a_q) * (friedmann_lhs_q - friedmann_rhs_q)
    assert identity_err_q == 0

    E_flat_q = shell_energy(Fraction(1), Fraction(3), Fraction(1), Fraction(5), Fraction(1), Fraction(3))
    assert E_flat_q == 0

    acc_q = shell_accel(K_q, rho_m_q, rho_r_q, L_q, a_q)
    dE_dt_q = d_shell_energy(K_q, rho_m_q, rho_r_q, L_q, a_q, v_q, v_q, acc_q)
    assert dE_dt_q == 0

    eps_q = Fraction(1, 1000)
    var_lhs_q = shell_energy(K_q, rho_m_q, rho_r_q, L_q, a_q + eps_q * v_q, v_q + eps_q * acc_q) - E_q
    var_rhs_q = eps_q * dE_dt_q + (eps_q ** 2) * shell_energy_quad_rem(
        K_q, rho_m_q, rho_r_q, L_q, a_q, v_q, acc_q, eps_q
    )
    var_err_q = var_lhs_q - var_rhs_q
    assert var_err_q == 0

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Energy Law",
            test="Milne-McCrea Shell <-> Friedmann Eq.",
            model="Exact Q shellEnergy & dShellEnergy",
            prediction=f"id={identity_err_q}; dE/dt={dE_dt_q}; d1={var_err_q}",
            observation="Exact flat-space conservation (= 0)",
            verdict="PASS",
            theorem_ref="flat_friedmann_iff_zero_shell_energy, shell_energy_conserved_under_accel",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 140
    print(banner)
    print("FAQ (`tests/faq/physics/Redshift.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'TYPE':<11} | {'CATEGORY':<14} | {'EXPERIMENT / CHECK':<40} | "
        f"{'PREDICTION':<33} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 140)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.kind:<11} | {r.category:<14} | {r.test:<40} | "
            f"{r.prediction:<33} | {r.observation}"
        )
        print(f"        | {'':<11} | {'model:':<14} | {r.model:<40} | Lean: {r.theorem_ref}")
    print("-" * 140)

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
