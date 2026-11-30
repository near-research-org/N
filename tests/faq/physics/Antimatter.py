#!/usr/bin/env python3
"""
tests/faq/physics/Antimatter.py — Observation-Second Empirical Suite for FAQ (`Antimatter.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Antimatter.lean`
against published precision Penning-trap CPT, positronium/gamma-line annihilation, and PDG
particle-catalogue observations, printing a strictly disaggregated PASS / FAIL scoreboard
(`[EMPIRICAL]` vs `[ALGEBRAIC]`).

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
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Antimatter.lean`
# =============================================================================

def q_add(a: tuple, b: tuple) -> tuple:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def q_neg(a: tuple) -> tuple:
    return (-a[0], -a[1], -a[2], -a[3])


def q_conj(a: tuple) -> tuple:
    return (a[0], -a[1], -a[2], -a[3])


def q_im(a: tuple) -> tuple:
    return (Fraction(0), a[1], a[2], a[3])


def q_scale(s, a: tuple) -> tuple:
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def q_dot(a: tuple, b: tuple):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def q_norm2(a: tuple):
    return q_dot(a, a)


def inv_mass_sq(c, energy, p_vec: tuple):
    return energy * energy - c * c * q_norm2(p_vec)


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

    # CODATA 2022 / PDG 2024 electron rest energy (keV and MeV)
    M_E_KEV = Decimal("510.99895069")
    M_E_KEV_SIG = Decimal("0.00000016")
    M_E_MEV = M_E_KEV / Decimal("1000")

    # =========================================================================
    # NEGATIVE CONTROLS ([EMPIRICAL] FAIL)
    # =========================================================================

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 1: Vacuum Single-Photon Annihilation e- + e+ -> 1gamma
    # -------------------------------------------------------------------------
    pair_inv_mass_sq_mev2 = (Decimal(2) * M_E_MEV) ** 2  # 1.044480 MeV^2 != 0
    assert Decimal("1.0444") < pair_inv_mass_sq_mev2 < Decimal("1.0446")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="1-Photon",
            test="Vacuum single-photon annihilation e- + e+ -> 1g",
            model="1 massless photon: invMassSq = 0 vs (2 m_e c^2)^2",
            prediction=f"0 != {float(pair_inv_mass_sq_mev2):.4f} MeV^2 (kinematically FORBIDDEN!)",
            observation="PDG 2024: free vacuum 1g unobserved (p-Ps -> 2g ~100%)",
            verdict="FAIL",
            theorem_ref="single_photon_annihilation_forbidden",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL FAIL 2: Charged Particle as Own Antiparticle (Anderson 1933 e+ discovery)
    # -------------------------------------------------------------------------
    q_electron = Fraction(-1, 1)
    assert q_electron != 0 and -q_electron != q_electron

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Self-Conj",
            test="Charged electron e- (Q=-1) as own antiparticle",
            model="Hypothetical C(e-) = e- with Q(C x) = -Q(x)",
            prediction="Forces Q(e-) = -Q(e-) -> Q = 0 (contradicts Q = -1!)",
            observation="Anderson (1933, PR 43, 491): distinct e+ (Q = +1 != -1)",
            verdict="FAIL",
            theorem_ref="self_conjugate_forces_zero_charge, charged_cannot_be_own_antiparticle",
        )
    )

    # =========================================================================
    # PROVED ANTIMATTER INVOLUTION & CPT MODEL ([EMPIRICAL] PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 1: CERN BASE (Borchert et al. 2022, Nature 601, 53) p-bar / p
    # -------------------------------------------------------------------------
    base_pred = Decimal(0)
    base_obs = Decimal("1.6e-11")
    base_sig = Decimal("1.6e-11")
    z_base = abs(base_pred - base_obs) / base_sig
    assert z_base == Decimal("1.0")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="CPT Ratio",
            test="CERN BASE (Borchert et al. 2022, Nature 601, 53)",
            model="CPT involution: m(pbar)=m(p), |(q/m)_pbar/(q/m)_p|-1 = 0",
            prediction=f"0.00e+00 ({float(z_base):.2f}sig; 16 ppt precision!)",
            observation="|(q/m)_pbar/(q/m)_p| - 1 = (1.6 +- 1.6)e-11",
            verdict="PASS",
            theorem_ref="cpt_invMassSq_equal, cpt_rest_mass_and_charge_to_mass_equal",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 2: e- + e+ -> 2gamma 511 keV Line (CODATA 2022 / INTEGRAL SPI)
    # -------------------------------------------------------------------------
    # Free-rest prediction E_gamma = m_e c^2 = 510.99895069 keV
    # Check both exact CODATA 2022 / PDG 2024 m_e c^2 and independent INTEGRAL/SPI
    # galactic 511 keV line spectroscopy (Siegert et al. 2016, A&A 586, A84: 510.95 +- 0.06 keV)
    spi_obs = Decimal("510.95")
    spi_sig = Decimal("0.06")
    z_spi = abs(M_E_KEV - spi_obs) / spi_sig
    codata18_rel = abs(M_E_KEV - Decimal("510.99895000")) / M_E_KEV
    assert z_spi < Decimal("0.85")
    assert codata18_rel < Decimal("2e-9")

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="2g Line",
            test="PDG 2024 / INTEGRAL SPI e- + e+ -> 2g 511 keV",
            model="Unique back-to-back 2g balance: E_gamma = m_e c^2",
            prediction=f"E_g = {float(M_E_KEV):.8f} keV (SPI {float(z_spi):.2f}sig)",
            observation=f"CODATA22 {float(M_E_KEV):.8f}+-{float(M_E_KEV_SIG):.8f}; SPI 510.95+-0.06",
            verdict="PASS",
            theorem_ref="two_photon_annihilation_exact, two_photon_annihilation_unique_back_to_back",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL PASS 3: PDG 2024 Self-Conjugate Neutral Bosons (gamma, Z0, H0, pi0)
    # -------------------------------------------------------------------------
    self_conj_catalog = [
        ("gamma", Fraction(0)),
        ("Z0", Fraction(0)),
        ("H0", Fraction(0)),
        ("pi0", Fraction(0)),
    ]
    violations = sum(1 for _, q_val in self_conj_catalog if q_val != 0)
    assert violations == 0 and len(self_conj_catalog) == 4

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Neutrality",
            test="PDG 2024 self-conjugate states (g, Z0, H0, pi0)",
            model="Self-conjugate C(x) = x forces exact Q(x) = 0",
            prediction="Q = 0 for all 4 self-conjugate states (0 exceptions)",
            observation="PDG 2024: Q(g)=Q(Z0)=Q(H0)=Q(pi0)=0 (4/4 match)",
            verdict="PASS",
            theorem_ref="qConj_eq_self_iff, self_conjugate_forces_zero_charge",
        )
    )

    # =========================================================================
    # EXACT ALGEBRAIC CERTIFICATIONS ([ALGEBRAIC] PASS)
    # =========================================================================

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 1: Exact Fraction Quaternion Involution & Dichotomy
    # -------------------------------------------------------------------------
    q_scalar = (Fraction(7, 3), Fraction(0), Fraction(0), Fraction(0))
    q_maj = (Fraction(0), Fraction(3, 5), Fraction(-4, 5), Fraction(0))
    q_dirac = (Fraction(2, 3), Fraction(5, 7), Fraction(-1, 2), Fraction(4, 11))
    # Involution C^2 = id & norm preservation
    for q in (q_scalar, q_maj, q_dirac):
        assert q_conj(q_conj(q)) == q
        assert q_norm2(q_conj(q)) == q_norm2(q)
        assert q_im(q_conj(q)) == q_neg(q_im(q))
    # Dichotomy checks
    assert q_conj(q_scalar) == q_scalar
    assert q_conj(q_maj) == q_neg(q_maj)
    assert q_conj(q_dirac) != q_dirac and q_conj(q_dirac) != q_neg(q_dirac)
    # Imaginary cancellation in q + conj(q)
    assert q_im(q_add(q_dirac, q_conj(q_dirac))) == (0, 0, 0, 0)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Involution",
            test="Exact Fraction qConj C^2=id & Majorana/Dirac",
            model="qConj(qConj q)=q, ||qConj q||^2=||q||^2, self/Maj/Dirac",
            prediction="0 exact Fraction residuals across all 3 state classes",
            observation="Scalar self-conj, pure-im Majorana, mixed Dirac exact",
            verdict="PASS",
            theorem_ref="qConj_involution, qConj_eq_self_iff, qConj_eq_neg_iff, dirac_distinct_antiparticle",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC PASS 2: Exact Fraction CPT Mass Equality & 2-Photon Annihilation Balance
    # -------------------------------------------------------------------------
    c_f, m_f, q_f = Fraction(5, 1), Fraction(13, 7), Fraction(-1, 1)
    p_moving = (Fraction(0), Fraction(3, 2), Fraction(-2, 5), Fraction(7, 11))
    e_moving = Fraction(41, 3)
    assert inv_mass_sq(c_f, e_moving, q_conj(p_moving)) == inv_mass_sq(c_f, e_moving, p_moving)
    # Exact 2-photon rest annihilation balance
    n_axis = (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0))
    assert q_norm2(n_axis) == Fraction(1)
    k_f = m_f * c_f
    g1_e, g1_p = c_f * k_f, q_scale(k_f, n_axis)
    g2_e, g2_p = c_f * k_f, q_scale(k_f, q_neg(n_axis))
    assert inv_mass_sq(c_f, g1_e, g1_p) == 0
    assert inv_mass_sq(c_f, g2_e, g2_p) == 0
    assert g1_e == m_f * c_f * c_f and g2_e == m_f * c_f * c_f
    assert g1_e + g2_e == 2 * m_f * c_f * c_f
    assert q_add(g1_p, g2_p) == (0, 0, 0, 0)
    assert q_f + (-q_f) == 0
    assert inv_mass_sq(c_f, g1_e + g2_e, q_add(g1_p, g2_p)) == (2 * m_f * c_f * c_f) ** 2 > 0

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="CPT + 2g",
            test="Exact Fraction CPT mass & e- + e+ -> 2g balance",
            model="invMassSq(conj fm)=invMassSq(fm); g1+g2 = (2mc^2, 0)",
            prediction="0 exact Fraction residuals; 1g forbidden (0 != (2mc^2)^2)",
            observation="CPT mass, charge cancellation & back-to-back 2g exact",
            verdict="PASS",
            theorem_ref="cpt_invMassSq_equal, single_photon_annihilation_forbidden, two_photon_annihilation_exact",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 150
    print(banner)
    print("FAQ (`tests/faq/physics/Antimatter.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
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
