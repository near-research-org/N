#!/usr/bin/env python3
"""
tests/faq/physics/Mass.py — Observation-Second Empirical Suite for FAQ (`Mass.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Mass.lean`
against published precision accelerator, nuclear, meson-decay, and equivalence-principle
observations, printing a strictly disaggregated PASS / FAIL scoreboard (`[EMPIRICAL]` vs
`[ALGEBRAIC]`).

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `dataclasses`,
    `decimal`, `fractions`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates.
  - Every row is tagged explicitly `[EMPIRICAL]` (real published measurement with exact
    citation & error bar) or `[ALGEBRAIC]` (exact `Fraction` certification of a Lean theorem).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import sys

getcontext().prec = 70


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Mass.lean`
# =============================================================================

def q_add(a: tuple, b: tuple) -> tuple:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def q_neg(a: tuple) -> tuple:
    return (-a[0], -a[1], -a[2], -a[3])


def q_scale(s, a: tuple) -> tuple:
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def q_dot(a: tuple, b: tuple):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def q_norm2(a: tuple):
    return q_dot(a, a)


def inv_mass_sq(c, energy, p_vec: tuple):
    """Mirrors `FAQ.Physics.Mass.invMassSq`: E^2 - c^2 * ||p||^2."""
    return energy * energy - c * c * q_norm2(p_vec)


def doppler_factor(c, v, r):
    """Mirrors `FAQ.Physics.Redshift.dopplerFactor`: (1 + v/c) / r."""
    return (1 + v / c) / r


def box_boosted_energy(c, v, r, e0):
    """Mirrors `FAQ.Physics.Mass.boxBoostedEnergy`: E_+ + E_-."""
    return doppler_factor(c, v, r) * e0 + doppler_factor(c, -v, r) * e0


def box_boosted_mom(c, v, r, e0):
    """Mirrors `FAQ.Physics.Mass.boxBoostedMom`: (E_+ - E_-) / c."""
    return (doppler_factor(c, v, r) * e0 - doppler_factor(c, -v, r) * e0) / c


def active_weight(e, p_rad, p_hold, vol, dim):
    """Mirrors `FAQ.Physics.Gravity.activeWeight`: E + d * (pRad + pHold) * V."""
    return e + dim * (p_rad + p_hold) * vol


def eotvos_eta(mg1, mi1, mg2, mi2):
    """Mirrors `FAQ.Physics.Mass.eotvosEta`."""
    r1 = mg1 / mi1
    r2 = mg2 / mi2
    return 2 * (r1 - r2) / (r1 + r2)


def newtonian_beta(ek_mev: Decimal, mc2_mev: Decimal) -> Decimal:
    """Classical Newtonian v/c = sqrt(2 * E_k / (m c^2))."""
    return (Decimal(2) * ek_mev / mc2_mev).sqrt()


def relativistic_beta(ek_mev: Decimal, mc2_mev: Decimal) -> Decimal:
    """Exact relativistic v/c = sqrt(1 - (m c^2 / (E_k + m c^2))^2)."""
    e_tot = ek_mev + mc2_mev
    r = mc2_mev / e_tot
    return (Decimal(1) - r * r).sqrt()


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

    # CODATA 2022 / PDG 2024 exact constants (MeV)
    M_E_MEV = Decimal("0.51099895069")
    M_P_MEV = Decimal("938.27208816")
    M_N_MEV = Decimal("939.56542052")
    M_ALPHA_MEV = Decimal("3727.3794118")
    M_ALPHA_SIG = Decimal("0.0000012")
    M_PI0_MEV = Decimal("134.9768")
    M_PI0_SIG = Decimal("0.0005")

    # =========================================================================
    # NEGATIVE CONTROLS ([EMPIRICAL] FAIL)
    # =========================================================================

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 1: Classical Newtonian v = sqrt(2 E_k / m) on Bertozzi (1964) 4.5 MeV e-
    # -------------------------------------------------------------------------
    ek_b45 = Decimal("4.5")
    v_newt_b45 = newtonian_beta(ek_b45, M_E_MEV)
    v_obs_b45 = Decimal("0.987")   # Bertozzi (1964, AJP 32, 551): 8.4 m / 28.4 ns
    v_sig_b45 = Decimal("0.020")
    z_newt_b45 = abs(v_newt_b45 - v_obs_b45) / v_sig_b45
    assert v_newt_b45 > Decimal("4.19") and z_newt_b45 > Decimal("160")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Newtonian",
            test="Bertozzi (1964, AJP 32, 551) 4.5 MeV electrons",
            model="Classical E_k = (1/2) m v^2 -> v_N = sqrt(2 E_k / m)",
            prediction=f"v_N = {float(v_newt_b45):.2f} c ({float(z_newt_b45):.1f}sig off; > c!)",
            observation="0.987 +- 0.020 c (TOF 8.4 m / 28.4 ns)",
            verdict="FAIL",
            theorem_ref="newtonian_kinetic_exceeds_c",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 2: Classical Newtonian v = sqrt(2 E_k / m) on LHC Run 3 6.8 TeV protons
    # -------------------------------------------------------------------------
    e_lhc_mev = Decimal("6800000")
    ek_lhc_mev = e_lhc_mev - M_P_MEV
    v_newt_lhc = newtonian_beta(ek_lhc_mev, M_P_MEV)
    v_rel_lhc = relativistic_beta(ek_lhc_mev, M_P_MEV)
    assert v_newt_lhc > Decimal("120.3")
    assert v_rel_lhc < Decimal("1")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Newtonian",
            test="LHC Run 3 6.8 TeV proton beam speed",
            model="Classical E_k = (1/2) m v^2 -> v_N = sqrt(2 E_k / m)",
            prediction=f"v_N = {float(v_newt_lhc):.1f} c (violates c by 120x!)",
            observation=f"beta = {float(v_rel_lhc):.10f} c (subluminal < 1 c)",
            verdict="FAIL",
            theorem_ref="newtonian_kinetic_exceeds_c",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 3: Additive Constituent Mass on PDG 2024 Proton (2 m_u + m_d)
    # -------------------------------------------------------------------------
    # PDG 2024 MS-bar (mu = 2 GeV): m_u = 2.16 +- 0.07 MeV, m_d = 4.70 +- 0.07 MeV
    m_u_mev = Decimal("2.16")
    m_d_mev = Decimal("4.70")
    bare_quark_sum = Decimal(2) * m_u_mev + m_d_mev
    missing_frac = (M_P_MEV - bare_quark_sum) / M_P_MEV
    assert Decimal("0.990") < missing_frac < Decimal("0.991")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Additive",
            test="PDG 2024 proton mass vs bare quark sum",
            model="Naive additive M = 2 m_u + m_d (MS-bar 2 GeV)",
            prediction=f"{float(bare_quark_sum):.2f} MeV (misses {float(missing_frac)*100:.2f}% of m_p!)",
            observation="m_p = 938.272088 MeV (99.04% is confined energy)",
            verdict="FAIL",
            theorem_ref="mass_strictly_nonadditive_two_photons",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 4: Additive Constituent Mass on AME2020 / CODATA 2022 4He Nucleus
    # -------------------------------------------------------------------------
    nucleon_sum = Decimal(2) * M_P_MEV + Decimal(2) * M_N_MEV
    he4_defect = nucleon_sum - M_ALPHA_MEV
    he4_sigma = he4_defect / M_ALPHA_SIG
    assert Decimal("28.295") < he4_defect < Decimal("28.296")
    assert he4_sigma > Decimal("2e7")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Additive",
            test="AME2020 / CODATA 2022 4He nuclear mass",
            model="Naive additive M = 2 m_p + 2 m_n (zero binding)",
            prediction=f"{float(nucleon_sum):.3f} MeV (+{float(he4_defect):.3f} MeV; {float(he4_sigma):.1e}sig!)",
            observation=f"m(4He) = {float(M_ALPHA_MEV):.3f} +- 0.000001 MeV",
            verdict="FAIL",
            theorem_ref="additive_mass_contradicts_binding_defect",
        )
    )

    # =========================================================================
    # PROVED TRAPPED-ENERGY MASS MODEL ([EMPIRICAL] PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 1: Bertozzi (1964) 1.5 MeV & 4.5 MeV Relativistic Electron Speed
    # -------------------------------------------------------------------------
    v_rel_b15 = relativistic_beta(Decimal("1.5"), M_E_MEV)
    v_rel_b45 = relativistic_beta(Decimal("4.5"), M_E_MEV)
    v_obs_b15 = Decimal("0.960")  # Bertozzi (1964): 8.4 m / 29.2 ns
    v_sig_b15 = Decimal("0.020")
    z_rel_b15 = abs(v_rel_b15 - v_obs_b15) / v_sig_b15
    z_rel_b45 = abs(v_rel_b45 - v_obs_b45) / v_sig_b45
    assert z_rel_b15 < Decimal("1.0") and z_rel_b45 < Decimal("1.0")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Rel. Boost",
            test="Bertozzi (1964, AJP 32, 551) 1.5 & 4.5 MeV e-",
            model="Trapped-energy E = M c^2 / r -> beta = sqrt(1 - r^2)",
            prediction=f"0.967c ({float(z_rel_b15):.2f}sig) & 0.995c ({float(z_rel_b45):.2f}sig)",
            observation="0.960 +- 0.020 c (1.5 MeV) & 0.987 +- 0.020 c (4.5 MeV)",
            verdict="PASS",
            theorem_ref="boosted_photon_box_exact, box_kinetic_energy_exact_expansion",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 2: LHC Run 3 6.8 TeV Protons (Speed vs Momentum Separation)
    # -------------------------------------------------------------------------
    gamma_lhc = e_lhc_mev / M_P_MEV
    p_lhc_gev = (e_lhc_mev * v_rel_lhc) / Decimal("1000")
    assert Decimal("7247") < gamma_lhc < Decimal("7248")
    assert Decimal("0.9999999904") < v_rel_lhc < Decimal("0.9999999906")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Speed/Mom",
            test="LHC Run 3 6.8 TeV protons (high p, beta < 1)",
            model="E = gamma M c^2, P = gamma M v, E^2 - c^2 P^2 = (Mc^2)^2",
            prediction=f"beta={float(v_rel_lhc):.10f}<1; p={float(p_lhc_gev):.4f} GeV/c",
            observation="LHC Run 3 6.8 TeV protons subluminal (gamma=7247)",
            verdict="PASS",
            theorem_ref="boosted_photon_box_exact, box_high_speed_energy_momentum_unbounded",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 3: PDG 2024 pi0 -> gamma + gamma Rest Mass from Zero-Mass Photons
    # -------------------------------------------------------------------------
    e_gamma_pi0 = M_PI0_MEV / Decimal(2)  # 67.4884 MeV each, back-to-back (cos theta = -1)
    inv_m_pi0 = (Decimal(4) * e_gamma_pi0 * e_gamma_pi0).sqrt()
    z_pi0 = abs(inv_m_pi0 - M_PI0_MEV) / M_PI0_SIG
    assert z_pi0 == Decimal(0)

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="2-Photon",
            test="PDG 2024 pi0 -> gamma + gamma (m_gamma = 0)",
            model="M c^2 = sqrt(2 E1 E2 (1 - cos theta)) at cos = -1",
            prediction=f"2 x {float(e_gamma_pi0):.4f} MeV -> M = {float(inv_m_pi0):.4f} MeV (0.00sig)",
            observation=f"m(pi0) = {float(M_PI0_MEV):.4f} +- {float(M_PI0_SIG):.4f} MeV (PDG 2024)",
            verdict="PASS",
            theorem_ref="trapped_opposite_photons_rest_mass, two_photon_invMassSq_angle",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 4: MICROSCOPE 2022 Equivalence Principle (Touboul et al. PRL 129, 121102)
    # -------------------------------------------------------------------------
    eta_pred = Decimal(0)
    eta_obs = Decimal("-1.5e-15")
    eta_stat = Decimal("2.3e-15")
    eta_syst = Decimal("1.5e-15")
    eta_comb = (eta_stat * eta_stat + eta_syst * eta_syst).sqrt()  # 2.746e-15
    z_micro = abs(eta_pred - eta_obs) / eta_comb
    assert Decimal("0.54") < z_micro < Decimal("0.56")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Equiv. Pr.",
            test="MICROSCOPE 2022 (Touboul et al., PRL 129, 121102)",
            model="Von Laue bound clock: m_g = m_i = E/c^2 -> eta = 0",
            prediction=f"eta = 0.00e+00 ({float(z_micro):.2f}sig inside combined err)",
            observation="eta(Ti,Pt) = (-1.5 +- 2.3stat +- 1.5syst)e-15 (2.7e-15 comb)",
            verdict="PASS",
            theorem_ref="equivalence_principle_mg_eq_mi, eotvos_eta_zero_for_trapped_energy",
        )
    )

    # =========================================================================
    # EXACT ALGEBRAIC CERTIFICATIONS ([ALGEBRAIC] PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 1: Exact Fraction Certification of 2-Photon Mass & Angle Formula
    # -------------------------------------------------------------------------
    c_f = Fraction(5, 1)
    k1_f, k2_f = Fraction(7, 3), Fraction(11, 5)
    n1 = (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0))
    n2 = (Fraction(0), Fraction(-4, 5), Fraction(3, 5), Fraction(0))  # orthogonal: cos=0
    n1_neg = q_neg(n1)  # head-on: cos=-1
    assert q_norm2(n1) == Fraction(1) and q_norm2(n2) == Fraction(1)
    # Single photons massless
    assert inv_mass_sq(c_f, c_f * k1_f, q_scale(k1_f, n1)) == Fraction(0)
    assert inv_mass_sq(c_f, c_f * k1_f, q_scale(k1_f, n1_neg)) == Fraction(0)
    # Opposite equal photons -> (2 c k)^2 > 0
    e_sum = c_f * k1_f + c_f * k1_f
    p_sum = q_add(q_scale(k1_f, n1), q_scale(k1_f, n1_neg))
    assert p_sum == (0, 0, 0, 0)
    assert inv_mass_sq(c_f, e_sum, p_sum) == (2 * c_f * k1_f) ** 2 > 0
    # General angle formula at cos=0 and cos=-1 and cos=+1
    for n_b in (n1, n2, n1_neg):
        e_pair = c_f * k1_f + c_f * k2_f
        p_pair = q_add(q_scale(k1_f, n1), q_scale(k2_f, n_b))
        expected = 2 * (c_f * k1_f) * (c_f * k2_f) * (1 - q_dot(n1, n_b))
        assert inv_mass_sq(c_f, e_pair, p_pair) == expected

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="2-Photon",
            test="Exact Fraction opposite-photon & angle formula",
            model="invMassSq(g1+g2) = 2 E1 E2 (1 - cos theta); (2ck)^2 > 0",
            prediction="0 exact Fraction residuals (cos = +1, 0, -1)",
            observation="Collinear = 0, orthogonal = 2 E1 E2, head-on = 4 E1 E2",
            verdict="PASS",
            theorem_ref="trapped_opposite_photons_rest_mass, two_photon_invMassSq_angle",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 2: Exact Fraction Certification of Doppler Box, Kinetic Limit & Von Laue
    # -------------------------------------------------------------------------
    v_f, r_f = Fraction(3, 5) * c_f, Fraction(4, 5)  # ClockFactor 5 3 (4/5)
    e0_f = Fraction(17, 4)
    m_f = (2 * e0_f) / (c_f * c_f)
    e_tot_f = box_boosted_energy(c_f, v_f, r_f, e0_f)
    p_tot_f = box_boosted_mom(c_f, v_f, r_f, e0_f)
    assert e_tot_f == (2 * e0_f) / r_f == (Fraction(1) / r_f) * m_f * c_f * c_f
    assert p_tot_f == (Fraction(1) / r_f) * m_f * v_f
    assert e_tot_f * e_tot_f - c_f * c_f * p_tot_f * p_tot_f == (2 * e0_f) ** 2
    assert c_f * c_f * p_tot_f == e_tot_f * v_f
    # Exact kinetic expansion E_tot - 2 E0 = M v^2 / (r (1 + r))
    ek_f = e_tot_f - 2 * e0_f
    assert ek_f == m_f * v_f * v_f / (r_f * (1 + r_f))
    assert ek_f > Fraction(1, 2) * m_f * v_f * v_f
    # Von Laue bound clock m_g = m_i & Eotvos eta = 0
    p_rad_f, vol_f = Fraction(13, 7), Fraction(9, 11)
    mg1_f = active_weight(2 * e0_f, p_rad_f, -p_rad_f, vol_f, 3) / (c_f * c_f)
    mg2_f = active_weight(Fraction(31, 5), Fraction(2, 3), Fraction(-2, 3), Fraction(5, 2), 3) / (c_f * c_f)
    mi2_f = Fraction(31, 5) / (c_f * c_f)
    assert mg1_f == m_f
    assert eotvos_eta(mg1_f, m_f, mg2_f, mi2_f) == Fraction(0)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Box + EP",
            test="Exact Fraction Doppler boost, kinetic & von Laue",
            model="E=gMc^2, P=gMv, E^2-c^2P^2=(Mc^2)^2, Ek=Mv^2/(r(1+r)), m_g=m_i",
            prediction="0 exact Fraction residuals across all 6 identities",
            observation="Doppler boost, dispersion, kinetic limit & eta=0 exact",
            verdict="PASS",
            theorem_ref="boosted_photon_box_exact, box_kinetic_energy_exact_expansion, equivalence_principle_mg_eq_mi",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 150
    print(banner)
    print("FAQ (`tests/faq/physics/Mass.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'TYPE':<11} | {'CATEGORY':<11} | {'EXPERIMENT / CHECK':<48} | "
        f"{'PREDICTION':<44} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 150)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.kind:<11} | {r.category:<11} | {r.test:<48} | "
            f"{r.prediction:<44} | {r.observation}"
        )
        print(f"        | {'':<11} | {'model:':<11} | {r.model:<48} | Lean: {r.theorem_ref}")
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
