#!/usr/bin/env python3
"""
physics/ToE/Space.py — Observation-Second Empirical Suite for ToE Pillar 1 (`Space.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `physics/ToE/Space.lean`
against published precision experiments, printing an honest PASS / FAIL / OPEN scoreboard.

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `decimal`, `fractions`, `math`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates.
  - Evaluates BOTH the disproved countermodels (`rigid_rod_fails_michelson_morley`,
    `kennedy_thorndike_needs_clock_dilation`, undilated Doppler/muon decay) AND the proved
    flat-space + Lorentz–Bell formulas (`contracted_rod_passes_michelson_morley`,
    `kennedy_thorndike_proper_time`, `ives_stilwell_exact`, `dilated_lifetime_exact`,
    `flat_space_preserves_minkowski_interval`, `flat_space_lorentz_comp`).
  - Explicitly records out-of-scope physics (microscopic Spin-Force derivation of `r`,
    gravitational redshift/GPS, 2x light bending, Mercury precession, Gravity Probe B,
    Hulse–Taylor / LIGO radiation) as `OPEN`.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import sys

# High-precision decimal context (60 digits) so 10^-17 cryogenic cavity bounds are tested
# honestly without IEEE-754 float64 truncation noise (~2.22e-16).
getcontext().prec = 60


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `physics/ToE/Space.lean`
# =============================================================================

C_EXACT = Decimal("299792458")  # SI exact speed of light [m/s]


def clock_factor_decimal(c: Decimal, v: Decimal) -> Decimal:
    """Positive root r > 0 of `ClockFactor c v r`: r^2 + (v/c)^2 = 1."""
    beta = v / c
    return (Decimal(1) - beta * beta).sqrt()


def t_perp(L: Decimal, c: Decimal, r: Decimal) -> Decimal:
    """Mirrors `ToE.Space.tPerp`: (2 * L) / (c * r)."""
    return (Decimal(2) * L) / (c * r)


def t_par(L_par: Decimal, c: Decimal, v: Decimal) -> Decimal:
    """Mirrors `ToE.Space.tPar`: L_par / (c - v) + L_par / (c + v)."""
    return L_par / (c - v) + L_par / (c + v)


def t_rear(L: Decimal, c: Decimal, v: Decimal, r: Decimal) -> Decimal:
    """Mirrors `ToE.Space.tRear`: (r * L) / (2 * (c + v))."""
    return (r * L) / (Decimal(2) * (c + v))


def t_front(L: Decimal, c: Decimal, v: Decimal, r: Decimal) -> Decimal:
    """Mirrors `ToE.Space.tFront`: (r * L) / (2 * (c - v))."""
    return (r * L) / (Decimal(2) * (c - v))


def lorentz_t(c, v, r, t, x):
    """Mirrors `ToE.Space.lorentzT`: (t - (v * x) / (c * c)) / r."""
    return (t - (v * x) / (c * c)) / r


def lorentz_x(v, r, t, x):
    """Mirrors `ToE.Space.lorentzX`: (x - v * t) / r."""
    return (x - v * t) / r


def event_interval(c, t, x, y, z):
    """Mirrors `ToE.Space.eventInterval`: (c * t)^2 - (x^2 + y^2 + z^2)."""
    return (c * t) * (c * t) - (x * x + y * y + z * z)


def vel_comp(c, v1, v2):
    """Mirrors `ToE.Space.velComp`: (v1 + v2) / (1 + (v1 * v2) / (c * c))."""
    return (v1 + v2) / (1 + (v1 * v2) / (c * c))


def clock_factor_comp(c, v1, r1, v2, r2):
    """Mirrors `ToE.Space.clockFactorComp`: (r1 * r2) / (1 + (v1 * v2) / (c * c))."""
    return (r1 * r2) / (1 + (v1 * v2) / (c * c))


def doppler_parallel(c: Decimal, v: Decimal, r: Decimal, nu0: Decimal) -> Decimal:
    """Mirrors `ToE.Space.dopplerParallel`: nu0 * r / (1 - v / c)."""
    return nu0 * r / (Decimal(1) - v / c)


def doppler_antiparallel(c: Decimal, v: Decimal, r: Decimal, nu0: Decimal) -> Decimal:
    """Mirrors `ToE.Space.dopplerAntiParallel`: nu0 * r / (1 + v / c)."""
    return nu0 * r / (Decimal(1) + v / c)


def dilated_lifetime(r: Decimal, tau0: Decimal) -> Decimal:
    """Mirrors `ToE.Space.dilatedLifetime`: tau0 / r."""
    return tau0 / r


@dataclass
class ScoreRow:
    category: str
    test: str
    model: str
    prediction: str
    observation: str
    verdict: str  # "PASS", "FAIL", or "OPEN"
    theorem_ref: str


def run_suite() -> list[ScoreRow]:
    rows: list[ScoreRow] = []

    # -------------------------------------------------------------------------
    # TEST 1: Michelson–Morley (1887) & Nagel et al. (2015, Nature Comm.)
    # -------------------------------------------------------------------------
    v_earth = Decimal("29780")  # Earth orbital speed [m/s]
    L_arm = Decimal("1")  # Reference arm length [m]
    r_earth = clock_factor_decimal(C_EXACT, v_earth)

    tp = t_perp(L_arm, C_EXACT, r_earth)
    tpar_rigid = t_par(L_arm, C_EXACT, v_earth)
    tpar_contracted = t_par(r_earth * L_arm, C_EXACT, v_earth)

    aniso_rigid = abs(tpar_rigid - tp) / tp
    aniso_contracted = abs(tpar_contracted - tp) / tp
    bound_mm1887 = Decimal("5e-10")  # Michelson–Morley (1887) ~5e-10 (fringe shift < 0.01 of 0.4)
    bound_nagel2015 = Decimal("1.0e-17")  # Nagel et al. (2015) cryogenic optical cavity

    # Verify exact algebraic ratio 1/r - 1 from `rigid_rod_ratio`
    expected_rigid_aniso = (Decimal(1) / r_earth) - Decimal(1)
    assert abs(aniso_rigid - expected_rigid_aniso) < Decimal("1e-50")
    assert aniso_rigid > bound_mm1887, "Countermodel must fail Michelson–Morley 1887"
    assert aniso_rigid > bound_nagel2015, "Countermodel must fail Nagel 2015"
    assert aniso_contracted < bound_nagel2015, "Contracted rod must pass Nagel 2015"

    rows.append(
        ScoreRow(
            category="Isotropy",
            test="Michelson–Morley (1887) / Nagel (2015)",
            model="Naive rigid rod (L_par = L)",
            prediction=f"|dt|/t = {float(aniso_rigid):.3e}",
            observation="< 1.0e-17 (Nagel), < 5e-10 (MM87)",
            verdict="FAIL",
            theorem_ref="rigid_rod_fails_michelson_morley",
        )
    )
    rows.append(
        ScoreRow(
            category="Isotropy",
            test="Michelson–Morley (1887) / Nagel (2015)",
            model="Flat-space contraction (L_par = r*L)",
            prediction=f"|dt|/t = {float(aniso_contracted):.1e} (exact 0)",
            observation="< 1.0e-17 (Nagel 2015)",
            verdict="PASS",
            theorem_ref="contracted_rod_passes_michelson_morley",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 2: Kennedy–Thorndike (1932) & Tobar et al. (2010, Phys. Rev. D)
    # -------------------------------------------------------------------------
    L1 = Decimal("1.000")
    L2 = Decimal("0.318")  # Unequal arms (KT 1932 path difference 31.8 cm)
    t_rest_1 = Decimal(2) * L1 / C_EXACT
    t_rest_2 = Decimal(2) * L2 / C_EXACT

    # Countermodel: contracted rod WITHOUT clock dilation
    kt_no_dilation_drift = abs(t_par(r_earth * L1, C_EXACT, v_earth) - t_rest_1) / t_rest_1
    # Full model: contracted rod WITH clock dilation (d_tau = r * dt)
    tau_par_1 = r_earth * t_par(r_earth * L1, C_EXACT, v_earth)
    tau_perp_2 = r_earth * t_perp(L2, C_EXACT, r_earth)
    kt_full_drift_1 = abs(tau_par_1 - t_rest_1) / t_rest_1
    kt_full_drift_2 = abs(tau_perp_2 - t_rest_2) / t_rest_2
    kt_full_drift = max(kt_full_drift_1, kt_full_drift_2)

    bound_tobar2010 = Decimal("1.0e-15")  # Tobar et al. (2010) unequal-arm resonator
    assert kt_no_dilation_drift > bound_tobar2010, "Undilated clock must fail KT / Tobar"
    assert kt_full_drift < bound_tobar2010, "Full contraction+clock model must pass KT / Tobar"

    rows.append(
        ScoreRow(
            category="Speed-Indep.",
            test="Kennedy–Thorndike (1932) / Tobar (2010)",
            model="Contraction ONLY (no clock slowing)",
            prediction=f"|dnu/nu| = {float(kt_no_dilation_drift):.3e}",
            observation="< 1.0e-15 (Tobar 2010)",
            verdict="FAIL",
            theorem_ref="kennedy_thorndike_needs_clock_dilation",
        )
    )
    rows.append(
        ScoreRow(
            category="Speed-Indep.",
            test="Kennedy–Thorndike (1932) / Tobar (2010)",
            model="Contraction + slowed clock (d_tau=r*dt)",
            prediction=f"|dnu/nu| = {float(kt_full_drift):.1e} (exact 0)",
            observation="< 1.0e-15 (Tobar 2010)",
            verdict="PASS",
            theorem_ref="kennedy_thorndike_proper_time",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 3: Ives–Stilwell / Botermann et al. (2014, Phys. Rev. Lett.)
    # -------------------------------------------------------------------------
    beta_ion = Decimal("0.338")
    v_ion = beta_ion * C_EXACT
    r_ion = clock_factor_decimal(C_EXACT, v_ion)
    nu0 = Decimal("5.4646691879e14")  # Li+ clock transition ~548.5 nm [Hz]

    # Classical undilated countermodel (r = 1)
    nu_p_classical = doppler_parallel(C_EXACT, v_ion, Decimal(1), nu0)
    nu_a_classical = doppler_antiparallel(C_EXACT, v_ion, Decimal(1), nu0)
    is_resid_classical = abs((nu_a_classical * nu_p_classical) / (nu0 * nu0) - Decimal(1))

    # Flat-space slowed clock (r = sqrt(1 - beta^2))
    nu_p_flat = doppler_parallel(C_EXACT, v_ion, r_ion, nu0)
    nu_a_flat = doppler_antiparallel(C_EXACT, v_ion, r_ion, nu0)
    is_resid_flat = abs((nu_a_flat * nu_p_flat) / (nu0 * nu0) - Decimal(1))

    bound_botermann2014 = Decimal("2.0e-8")
    assert is_resid_classical > bound_botermann2014, "Undilated Doppler must fail Botermann 2014"
    assert is_resid_flat < bound_botermann2014, "Flat-space clock dilation must pass Botermann 2014"

    rows.append(
        ScoreRow(
            category="Doppler",
            test="Ives–Stilwell / Botermann (2014, b=0.338)",
            model="Classical undilated clock (r = 1)",
            prediction=f"|na*np/n0^2-1| = {float(is_resid_classical):.3e}",
            observation="< 2.0e-8 (Botermann 2014)",
            verdict="FAIL",
            theorem_ref="ives_stilwell_exact (r=1 violation)",
        )
    )
    rows.append(
        ScoreRow(
            category="Doppler",
            test="Ives–Stilwell / Botermann (2014, b=0.338)",
            model="Flat-space slowed clock (r = sqrt(1-b^2))",
            prediction=f"|na*np/n0^2-1| = {float(is_resid_flat):.1e} (0)",
            observation="< 2.0e-8 (Botermann 2014)",
            verdict="PASS",
            theorem_ref="ives_stilwell_exact",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 4: CERN Muon Storage Ring (Bailey et al., Nature 1977)
    # -------------------------------------------------------------------------
    beta_muon = Decimal("0.999418")
    v_muon = beta_muon * C_EXACT
    r_muon = clock_factor_decimal(C_EXACT, v_muon)
    tau0_muon = Decimal("2.19703")  # rest lifetime [us]
    tau_obs = Decimal("64.419")  # Bailey et al. 1977 [us]
    tau_err = Decimal("0.058")  # 1-sigma uncertainty [us]

    tau_pred_undilated = tau0_muon
    z_undilated = abs(tau_pred_undilated - tau_obs) / tau_err

    tau_pred_flat = dilated_lifetime(r_muon, tau0_muon)
    z_flat = abs(tau_pred_flat - tau_obs) / tau_err

    assert z_undilated > Decimal("1000"), "Undilated muon lifetime must fail decisively"
    assert z_flat < Decimal("1"), "Flat-space dilated muon lifetime must agree within 1 sigma"

    rows.append(
        ScoreRow(
            category="Clock Rate",
            test="CERN Muon Ring (Bailey 1977, b=0.999418)",
            model="Undilated Newtonian time (tau = tau0)",
            prediction=f"{float(tau_pred_undilated):.3f} us ({float(z_undilated):.0f} sigma)",
            observation="64.419 +/- 0.058 us",
            verdict="FAIL",
            theorem_ref="dilated_lifetime_exact (r=1 violation)",
        )
    )
    rows.append(
        ScoreRow(
            category="Clock Rate",
            test="CERN Muon Ring (Bailey 1977, b=0.999418)",
            model="Flat-space slowed clock (tau = tau0 / r)",
            prediction=f"{float(tau_pred_flat):.3f} us ({float(z_flat):.2f} sigma)",
            observation="64.419 +/- 0.058 us",
            verdict="PASS",
            theorem_ref="dilated_lifetime_exact",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 5: Exact Sanity Checks of Lorentz–Bell Identities from `Space.lean`
    # -------------------------------------------------------------------------
    # 5a. Exact rational check on Pythagorean triples (3-4-5 and 5-12-13)
    c_q = Fraction(1, 1)
    v1_q, r1_q = Fraction(3, 5), Fraction(4, 5)
    v2_q, r2_q = Fraction(5, 13), Fraction(12, 13)
    assert r1_q * r1_q + (v1_q / c_q) ** 2 == 1
    assert r2_q * r2_q + (v2_q / c_q) ** 2 == 1

    t0_q, x0_q, y0_q, z0_q = Fraction(17, 3), Fraction(-11, 5), Fraction(7, 2), Fraction(13, 7)
    t1_q = lorentz_t(c_q, v1_q, r1_q, t0_q, x0_q)
    x1_q = lorentz_x(v1_q, r1_q, t0_q, x0_q)

    # Interval invariance (exact Fraction == 0 residual)
    inv_err_q = event_interval(c_q, t1_q, x1_q, y0_q, z0_q) - event_interval(c_q, t0_q, x0_q, y0_q, z0_q)
    assert inv_err_q == 0

    # Two-sided reciprocity inverse
    assert lorentz_t(c_q, -v1_q, r1_q, t1_q, x1_q) == t0_q
    assert lorentz_x(-v1_q, r1_q, t1_q, x1_q) == x0_q

    # Light-cone preservation (+/-c)
    assert lorentz_x(v1_q, r1_q, t0_q, c_q * t0_q) == c_q * lorentz_t(c_q, v1_q, r1_q, t0_q, c_q * t0_q)
    assert lorentz_x(v1_q, r1_q, t0_q, -c_q * t0_q) == -c_q * lorentz_t(c_q, v1_q, r1_q, t0_q, -c_q * t0_q)

    # Exact group composition law
    t2_q = lorentz_t(c_q, v2_q, r2_q, t1_q, x1_q)
    x2_q = lorentz_x(v2_q, r2_q, t1_q, x1_q)
    v12_q = vel_comp(c_q, v1_q, v2_q)
    r12_q = clock_factor_comp(c_q, v1_q, r1_q, v2_q, r2_q)
    assert r12_q * r12_q + (v12_q / c_q) ** 2 == 1
    assert t2_q == lorentz_t(c_q, v12_q, r12_q, t0_q, x0_q)
    assert x2_q == lorentz_x(v12_q, r12_q, t0_q, x0_q)

    # 5b. IEEE-754 floating-point check at arbitrary non-rational speeds
    c_f = 299792458.0
    v1_f = 0.62 * c_f
    v2_f = 0.71 * c_f
    r1_f = math.sqrt(1.0 - (v1_f / c_f) ** 2)
    r2_f = math.sqrt(1.0 - (v2_f / c_f) ** 2)
    t_f, x_f, y_f, z_f = 3.7e-6, 420.5, -18.2, 91.4

    t1_f = lorentz_t(c_f, v1_f, r1_f, t_f, x_f)
    x1_f = lorentz_x(v1_f, r1_f, t_f, x_f)
    s0_f = event_interval(c_f, t_f, x_f, y_f, z_f)
    s1_f = event_interval(c_f, t1_f, x1_f, y_f, z_f)
    rel_interval_err = abs(s1_f - s0_f) / abs(s0_f)

    t2_f = lorentz_t(c_f, v2_f, r2_f, t1_f, x1_f)
    x2_f = lorentz_x(v2_f, r2_f, t1_f, x1_f)
    v12_f = vel_comp(c_f, v1_f, v2_f)
    r12_f = clock_factor_comp(c_f, v1_f, r1_f, v2_f, r2_f)
    comp_t_err = abs(t2_f - lorentz_t(c_f, v12_f, r12_f, t_f, x_f)) / abs(t2_f)
    comp_x_err = abs(x2_f - lorentz_x(v12_f, r12_f, t_f, x_f)) / abs(x2_f)

    # Light-sync offset identity check in Decimal
    L_ship = Decimal("100")
    dt_sync = t_front(L_ship, C_EXACT, v_ion, r_ion) - t_rear(L_ship, C_EXACT, v_ion, r_ion)
    sync_err = abs(r_ion * dt_sync - (v_ion * L_ship) / (C_EXACT * C_EXACT))

    assert rel_interval_err < 1e-14
    assert comp_t_err < 1e-14 and comp_x_err < 1e-14
    assert sync_err < Decimal("1e-55")

    rows.append(
        ScoreRow(
            category="Algebraic",
            test="Lorentz–Bell Interval & BiQuatQ Norm",
            model="Exact Q (3-4-5) & IEEE-754 (b=0.62)",
            prediction=f"Q err=0; float rel={rel_interval_err:.2e}",
            observation="Exact invariance (< 1e-14)",
            verdict="PASS",
            theorem_ref="flat_space_preserves_biQuat_interval",
        )
    )
    rows.append(
        ScoreRow(
            category="Algebraic",
            test="Boost Group Comp & Light-Sync Offset",
            model="b1=0.62, b2=0.71 -> b12=0.9235",
            prediction=f"comp={max(comp_t_err, comp_x_err):.2e}; sync={float(sync_err):.1e}",
            observation="Exact group closure (< 1e-14)",
            verdict="PASS",
            theorem_ref="flat_space_lorentz_comp, light_sync_desync_exact",
        )
    )

    # -------------------------------------------------------------------------
    # TEST 6: Honest Open-Boundary Scorecard (`OPEN` — NOT claimed by Space.lean)
    # -------------------------------------------------------------------------
    open_items = [
        (
            "Microscopic",
            "Spin-Force bond contraction -> r(b)",
            "Future Pillar (Matter / Dynamics)",
            "Not yet derived microscopically",
            "Bell dynamical contraction",
            "OPEN — ClockFactor is explicit postulate",
        ),
        (
            "Gravity",
            "Gravitational redshift (Pound–Rebka/GPS)",
            "Future Pillar (Gravity / Potential)",
            "Not modeled in flat space",
            "GPS +38.6 us/day net offset",
            "OPEN — flat SE(3) has zero potential",
        ),
        (
            "Gravity",
            "2x light bending (Eddington / VLBI)",
            "Future Pillar (Gravity / Optics)",
            "Not modeled in flat space",
            "1.75 arcsec at solar limb",
            "OPEN — requires spatial+clock metric/index",
        ),
        (
            "Gravity",
            "Mercury anomalous perihelion precession",
            "Future Pillar (Gravity / Orbits)",
            "Not modeled in flat space",
            "42.98 arcsec / century",
            "OPEN — requires nonlinear 1PN/GR dynamics",
        ),
        (
            "Gravity",
            "Gravity Probe B frame-dragging (2011)",
            "Future Pillar (Gravity / Spin)",
            "Not modeled in flat space",
            "-37.2 +/- 7.2 mas/yr",
            "OPEN — requires gravitomagnetic spin coupling",
        ),
        (
            "Radiation",
            "Hulse–Taylor inspiral & LIGO waves",
            "Future Pillar (Field Waves)",
            "Not modeled in flat space",
            "dP/dt = -2.40e-12 s/s; h ~ 1e-21",
            "OPEN — requires retarded spin-2 wave PDE",
        ),
    ]
    for cat, test, model, pred, obs, ref in open_items:
        rows.append(
            ScoreRow(
                category=cat,
                test=test,
                model=model,
                prediction=pred,
                observation=obs,
                verdict="OPEN",
                theorem_ref=ref,
            )
        )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 124
    print(banner)
    print("ToE Pillar 1 (`physics/ToE/Space.lean`) — Observation-Second Empirical Scoreboard")
    print(banner)

    header = f"{'VERDICT':<7} | {'CATEGORY':<12} | {'EXPERIMENT / CHECK':<42} | {'PREDICTION':<31} | {'OBSERVATION / BOUND'}"
    print(header)
    print("-" * 124)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.category:<12} | {r.test:<42} | {r.prediction:<31} | {r.observation}"
        )
        print(f"        | {'model:':<12} | {r.model:<42} | Lean: {r.theorem_ref}")
    print("-" * 124)

    n_pass = sum(1 for r in rows if r.verdict == "PASS")
    n_fail = sum(1 for r in rows if r.verdict == "FAIL")
    n_open = sum(1 for r in rows if r.verdict == "OPEN")
    print(
        f"SUMMARY: {n_pass} PASS (proved flat-space + Lorentz–Bell model), "
        f"{n_fail} FAIL (disproved rigid-rod / undilated countermodels), "
        f"{n_open} OPEN (out-of-scope future pillars)"
    )
    print(banner)


def main() -> int:
    rows = run_suite()
    print_scoreboard(rows)
    return 0


if __name__ == "__main__":
    sys.exit(main())
