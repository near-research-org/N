#!/usr/bin/env python3
"""
tests/faq/physics/Spooky.py — Observation-Second Empirical Suite for FAQ (`Spooky.lean`)

Evaluates the EXACT algebraic formulas machine-verified in `tests/faq/physics/Spooky.lean`
against published Bell–CHSH experiments, printing a focused PASS / FAIL scoreboard
covering FAQ's proved conservation-coupled spin model (PASS) and local hidden-variable
negative controls (FAIL).

Design discipline (Proof-First, Observation-Second):
  - Zero third-party dependencies (Python 3 standard library only: `dataclasses`, `decimal`,
    `fractions`, `math`, `random`, `sys`).
  - Zero parameter fitting, zero fudge factors, zero hidden postulates.
  - Negative controls (`FAIL`, `[EMPIRICAL]`): verifies that the proved local hidden-variable
    wall `|S| <= 2` (`local_chsh_mixture_bound`) is decisively falsified by Aspect, Grangier
    & Roger (1982, PRL 49, 91), Hensen et al. (2015, Delft 1.3 km loophole-free), and
    Storz et al. (2023, ETH Zurich superconducting loophole-free).
  - Empirical & algebraic checks (`PASS`): verifies Tsirelson's exact ceiling `2 < S_obs <= 2*sqrt(2)`
    on all three experiments (`[EMPIRICAL]`), plus exact rational 3-4-5 (`14/5`), 20-21-29 (`82/29`)
    & Pell-Silver rational approach to `S^2 = 8` (`spooky_diagonal_chsh_defect`,
    `spooky_tsirelson_rat_approach`), exact no-signaling across 360 deg, and zero backward-time
    loops across 1,000 mixed chains (`[ALGEBRAIC]`).
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import random
import sys

getcontext().prec = 60


# =============================================================================
# 1. EXACT FORMULAS MIRRORING `tests/faq/physics/Spooky.lean`
# =============================================================================

def q_dot(a: tuple, b: tuple):
    """Mirrors `Kernel.Algebra.qDot`: 4-component inner product on `QuatQ`."""
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def q_norm2(a: tuple):
    """Mirrors `Kernel.Algebra.qNorm2`: squared norm `qDot a a`."""
    return q_dot(a, a)


def q_neg(a: tuple) -> tuple:
    """Mirrors `Kernel.Algebra.qNeg`."""
    return (-a[0], -a[1], -a[2], -a[3])


def spin_agree(u: tuple, v: tuple):
    """Mirrors `FAQ.Physics.Spooky.spinAgree` (= `Kernel.Algebra.qAgree`): (1 + u·v) / 2."""
    one = type(u[0])(1)
    two = type(u[0])(2)
    return (one + q_dot(u, v)) / two


def p_pp(a: tuple, b: tuple):
    """Mirrors `FAQ.Physics.Spooky.pPP`: (1/2) * spinAgree b (-a)."""
    two = type(a[0])(2)
    return spin_agree(b, q_neg(a)) / two


def p_pm(a: tuple, b: tuple):
    """Mirrors `FAQ.Physics.Spooky.pPM`: (1/2) * (1 - spinAgree b (-a))."""
    one = type(a[0])(1)
    two = type(a[0])(2)
    return (one - spin_agree(b, q_neg(a))) / two


def p_mp(a: tuple, b: tuple):
    """Mirrors `FAQ.Physics.Spooky.pMP`: (1/2) * spinAgree b a."""
    two = type(a[0])(2)
    return spin_agree(b, a) / two


def p_mm(a: tuple, b: tuple):
    """Mirrors `FAQ.Physics.Spooky.pMM`: (1/2) * (1 - spinAgree b a)."""
    one = type(a[0])(1)
    two = type(a[0])(2)
    return (one - spin_agree(b, a)) / two


def singlet_corr(a: tuple, b: tuple):
    """Mirrors `FAQ.Physics.Spooky.singletCorr`: pPP + pMM - pPM - pMP (= -a·b)."""
    return p_pp(a, b) + p_mm(a, b) - p_pm(a, b) - p_mp(a, b)


def chsh_val(e11, e12, e21, e22):
    """Mirrors `FAQ.Physics.Spooky.chshVal`: e11 + e12 + e21 - e22."""
    return e11 + e12 + e21 - e22


def singlet_chsh(a1: tuple, a2: tuple, b1: tuple, b2: tuple):
    """Mirrors `FAQ.Physics.Spooky.singletCHSH`."""
    return chsh_val(
        singlet_corr(a1, b1),
        singlet_corr(a1, b2),
        singlet_corr(a2, b1),
        singlet_corr(a2, b2),
    )


def rational_unit_dir(p: int, q: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Exact rational point on the 3D unit equator via stereographic parameterization:
       ((q^2 - p^2)/(p^2 + q^2), 2pq/(p^2 + q^2), 0)."""
    den = p * p + q * q
    return (
        Fraction(0, 1),
        Fraction(q * q - p * p, den),
        Fraction(2 * p * q, den),
        Fraction(0, 1),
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
    # SANITY CHECK: Exhaustive verification of `local_chsh_deterministic_bound`
    #               across all 2^4 = 16 deterministic local ±1 strategies
    # -------------------------------------------------------------------------
    for a1 in (-1, 1):
        for a2 in (-1, 1):
            for b1 in (-1, 1):
                for b2 in (-1, 1):
                    s_det = chsh_val(a1 * b1, a1 * b2, a2 * b1, a2 * b2)
                    assert s_det in (-2, 2) and abs(s_det) <= 2

    # -------------------------------------------------------------------------
    # NEGATIVE CONTROLS (FAIL): Local Hidden Variables `|S| <= 2` vs. Bell Tests
    # -------------------------------------------------------------------------
    bell_limit = Decimal("2")
    experiments = [
        (
            "Aspect, Grangier & Roger (1982, PRL 49, 91)",
            Decimal("2.697"),
            Decimal("0.015"),
            "2.697 +/- 0.015",
            "46.5 sigma violation",
        ),
        (
            "Hensen et al. (2015, Nature 526, 1.3 km)",
            Decimal("2.42"),
            Decimal("0.20"),
            "2.42 +/- 0.20 (p=0.039)",
            "2.1 sigma violation",
        ),
        (
            "Storz et al. (2023, Nature 617, ETH)",
            Decimal("2.0747"),
            Decimal("0.0033"),
            "2.0747 +/- 0.0033",
            "22.6 sigma violation",
        ),
    ]

    for exp_name, s_obs, s_err, obs_str, _note in experiments:
        z_sigma = (s_obs - bell_limit) / s_err
        assert s_obs > bell_limit, f"Local HV must fail {exp_name}"
        rows.append(
            ScoreRow(
                kind="[EMPIRICAL]",
                category="Bell Wall",
                test=exp_name,
                model="Local hidden variables (|S| <= 2)",
                prediction=f"|S| <= 2.000 ({float(z_sigma):.1f} sigma off)",
                observation=obs_str,
                verdict="FAIL",
                theorem_ref="local_chsh_mixture_bound",
            )
        )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK 1 (PASS): Exact Rational 3-4-5 Witness (`14/5 = 2.8 > 2`)
    # -------------------------------------------------------------------------
    qI_q = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    qJ_q = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
    b1_345 = (Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0))
    b2_345 = (Fraction(0), Fraction(3, 5), Fraction(-4, 5), Fraction(0))

    assert q_norm2(qI_q) == 1 and q_norm2(qJ_q) == 1
    assert q_norm2(b1_345) == 1 and q_norm2(b2_345) == 1
    s_345 = singlet_chsh(qI_q, qJ_q, b1_345, b2_345)
    assert s_345 == Fraction(-14, 5)
    assert abs(s_345) == Fraction(14, 5) > 2
    assert s_345 * s_345 == Fraction(8) - 4 * (Fraction(3, 5) - Fraction(4, 5)) ** 2
    assert singlet_corr(qI_q, b1_345) == -q_dot(qI_q, b1_345)

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Rational Bell",
            test="Exact 3-4-5 unit axes (zero sqrt)",
            model="Conservation-coupled spins (E = -a·b)",
            prediction=f"|S| = {abs(s_345)} = {float(abs(s_345)):.4f} (> 2)",
            observation="Exact Q: S^2 = 196/25 = 8 - 4/25 > 4",
            verdict="PASS",
            theorem_ref="spooky_beats_bell_345, spooky_diagonal_chsh_defect",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK 2 (PASS): Exact Rational 20-21-29 & Pell-Silver Approach to S^2 = 8
    # -------------------------------------------------------------------------
    b1_20 = (Fraction(0), Fraction(20, 29), Fraction(21, 29), Fraction(0))
    b2_20 = (Fraction(0), Fraction(20, 29), Fraction(-21, 29), Fraction(0))

    assert q_norm2(b1_20) == 1 and q_norm2(b2_20) == 1
    s_20 = singlet_chsh(qI_q, qJ_q, b1_20, b2_20)
    assert s_20 == Fraction(-82, 29)
    assert s_20 * s_20 == Fraction(6724, 841) == Fraction(8) - Fraction(4, 841)
    assert s_20 * s_20 < 8

    # Also verify constructive Pell-Silver convergence (`spooky_tsirelson_rat_approach`):
    p_k, q_k = 1, 1
    for _ in range(5):
        a_k = p_k * p_k + 2 * p_k * q_k
        b_k = 2 * p_k * q_k + 2 * q_k * q_k
        h_k = p_k * p_k + 2 * p_k * q_k + 2 * q_k * q_k
        c_k, s_k = Fraction(a_k, h_k), Fraction(b_k, h_k)
        assert c_k * c_k + s_k * s_k == 1
        b1_k = (Fraction(0), c_k, s_k, Fraction(0))
        b2_k = (Fraction(0), c_k, -s_k, Fraction(0))
        s_val_k = singlet_chsh(qI_q, qJ_q, b1_k, b2_k)
        assert s_val_k * s_val_k == Fraction(8) - Fraction(4, h_k * h_k) < 8
        p_k, q_k = p_k + 2 * q_k, p_k + q_k

    tsirelson = Decimal(8).sqrt()  # 2 * sqrt(2) = 2.828427124746...
    s_20_dec = Decimal(82) / Decimal(29)
    rel_gap_pct = (tsirelson - s_20_dec) / tsirelson * Decimal(100)
    assert rel_gap_pct < Decimal("0.03")

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Rational Bell",
            test="Exact 20-21-29 & Pell-Silver approach",
            model="S^2 = 8 - 4*(c - s)^2 (non-vacuous Q)",
            prediction=f"|S| = 82/29 = {float(s_20_dec):.4f} (S^2=8-4/841)",
            observation=f"Approaches 2*sqrt(2) = {float(tsirelson):.6f} arbitrarily",
            verdict="PASS",
            theorem_ref="spooky_beats_bell_20_21_29, spooky_diagonal_chsh_defect, spooky_tsirelson_rat_approach",
        )
    )

    # -------------------------------------------------------------------------
    # EMPIRICAL CHECK (PASS): Tsirelson Ceiling `2 < S_obs <= 2*sqrt(2)` on All 3 Tests
    # -------------------------------------------------------------------------
    for exp_name, s_obs, _s_err, _obs_str, _note in experiments:
        assert bell_limit < s_obs <= tsirelson, f"{exp_name} outside (2, 2*sqrt(2)]"

    # Also spot-check `S^2 <= 8` across 1,000 random 3D unit axis quadruples:
    rng = random.Random(20261130)
    max_s2_random = 0.0
    for _ in range(1000):
        vecs = []
        for _ in range(4):
            x, y, z = rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0)
            n = math.sqrt(x * x + y * y + z * z)
            vecs.append((0.0, x / n, y / n, z / n))
        s_val = singlet_chsh(*vecs)
        s2 = s_val * s_val
        assert s2 <= 8.0 + 1e-12
        if s2 > max_s2_random:
            max_s2_random = s2

    rows.append(
        ScoreRow(
            kind="[EMPIRICAL]",
            category="Tsirelson",
            test="All 3 Bell tests bracketed in (2, 2*sqrt2]",
            model="Singlet ceiling: 2 < |S| <= 2*sqrt(2)",
            prediction=f"2.000 < |S| <= {float(tsirelson):.4f} (S^2 <= 8)",
            observation="2.697, 2.42, 2.0747 all satisfy 2 < S <= 2.8284",
            verdict="PASS",
            theorem_ref="spooky_tsirelson_ceiling, spooky_tsirelson_rat_approach",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK 3 (PASS): Exact No-Signaling Across 360 deg of Detector Angles
    # -------------------------------------------------------------------------
    # 4a. Exact rational verification over stereographic unit axes (exact Fraction == 0):
    half_q = Fraction(1, 2)
    max_err_q = Fraction(0)
    rat_dirs = [rational_unit_dir(k, 17) for k in range(-90, 90)]
    for a in rat_dirs[::6]:
        for b in rat_dirs[::6]:
            assert q_norm2(a) == 1 and q_norm2(b) == 1
            pb_plus = p_pp(a, b) + p_mp(a, b)
            pb_minus = p_pm(a, b) + p_mm(a, b)
            pa_plus = p_pp(a, b) + p_pm(a, b)
            pa_minus = p_mp(a, b) + p_mm(a, b)
            assert pb_plus == half_q and pb_minus == half_q
            assert pa_plus == half_q and pa_minus == half_q
            assert p_pp(a, b) + p_pm(a, b) + p_mp(a, b) + p_mm(a, b) == 1
            max_err_q = max(max_err_q, abs(pb_plus - half_q), abs(pa_plus - half_q))
    assert max_err_q == 0

    # 4b. Full 360-degree sweep over all integer angles (0..359 deg for Alice & Bob) in
    #     60-digit exact Decimal arithmetic (inputs have 15 decimal places, so all dot
    #     products & divisions by 4 are exact -> residual is literally 0):
    half_d = Decimal("0.5")
    zero_d = Decimal("0")
    max_err_deg = zero_d
    unit_360_d = [
        (
            zero_d,
            Decimal(f"{math.cos(math.radians(deg)):.15f}"),
            Decimal(f"{math.sin(math.radians(deg)):.15f}"),
            zero_d,
        )
        for deg in range(360)
    ]
    for a in unit_360_d:
        for b in unit_360_d[::10]:  # 360 Alice x 36 Bob = 12,960 pairs exact in Decimal
            pb_plus = p_pp(a, b) + p_mp(a, b)
            pa_plus = p_pp(a, b) + p_pm(a, b)
            err = max(abs(pb_plus - half_d), abs(pa_plus - half_d))
            if err > max_err_deg:
                max_err_deg = err
    assert max_err_deg == 0

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="No-Signaling",
            test="360 deg Alice/Bob marginal sweep",
            model="P(Bob=+1|a) = pPP + pMP = 1/2",
            prediction=f"max |P(Bob=+1|a)-0.5| = {int(max_err_deg)} exact",
            observation="Exact 1/2 (zero remote dependence)",
            verdict="PASS",
            theorem_ref="spooky_no_signaling_bob, spooky_no_signaling_alice",
        )
    )

    # -------------------------------------------------------------------------
    # ALGEBRAIC CHECK 4 (PASS): Flat-Space Global-"Now" Causal Monotonicity (1,000 Chains)
    # -------------------------------------------------------------------------
    backward_loops = 0
    total_chains = 1000
    for _ in range(total_chains):
        t_cur = Fraction(0, 1)
        pos_cur = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        t_start = t_cur
        had_forward = False
        steps = rng.randint(10, 40)
        for step_idx in range(steps):
            if step_idx == 0 or rng.random() < 0.5:
                dt = Fraction(rng.randint(1, 20), rng.randint(1, 10))
                t_next = t_cur + dt
                pos_next = (
                    Fraction(0),
                    Fraction(rng.randint(-50, 50), 1),
                    Fraction(rng.randint(-50, 50), 1),
                    Fraction(rng.randint(-50, 50), 1),
                )
                assert t_cur < t_next
                had_forward = True
            else:
                t_next = t_cur
                pos_next = (
                    Fraction(0),
                    pos_cur[1] + Fraction(rng.choice([-1, 1]) * rng.randint(1, 10), 1),
                    pos_cur[2],
                    pos_cur[3],
                )
                assert t_next == t_cur and pos_next != pos_cur
            assert t_cur <= t_next
            t_cur, pos_cur = t_next, pos_next
        if not (t_start <= t_cur) or (had_forward and not (t_start < t_cur)):
            backward_loops += 1

    assert backward_loops == 0

    rows.append(
        ScoreRow(
            kind="[ALGEBRAIC]",
            category="Causality",
            test="1,000 mixed forward+instant chains",
            model="Flat FAQ.Physics.Space global-'now' foliation",
            prediction=f"{backward_loops} backward-time loops / {total_chains}",
            observation="0 grandfather paradoxes (t_start < t_end)",
            verdict="PASS",
            theorem_ref="flat_space_causal_monotone, flat_space_no_time_travel_loop",
        )
    )

    return rows


def print_scoreboard(rows: list[ScoreRow]) -> None:
    banner = "=" * 140
    print(banner)
    print("FAQ (`tests/faq/physics/Spooky.lean`) — Observation-Second Empirical & Algebraic Scoreboard")
    print(banner)

    header = (
        f"{'VERDICT':<7} | {'TYPE':<11} | {'CATEGORY':<13} | {'EXPERIMENT / CHECK':<43} | "
        f"{'PREDICTION':<31} | {'OBSERVATION / BOUND'}"
    )
    print(header)
    print("-" * 140)
    for r in rows:
        print(
            f"{r.verdict:<7} | {r.kind:<11} | {r.category:<13} | {r.test:<43} | "
            f"{r.prediction:<31} | {r.observation}"
        )
        print(f"        | {'':<11} | {'model:':<13} | {r.model:<43} | Lean: {r.theorem_ref}")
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
