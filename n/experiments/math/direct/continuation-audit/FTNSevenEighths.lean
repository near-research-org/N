import FTNNarrowing
import OAI.NumberTheory.DirichletL.Nonvanishing

/-!
# A further cut that rests on an upstream theorem: `τ·t ≤ 1/2` to `τ·t ≤ 3/8`

Nothing here proves RH. This file is NOT used by `FTNGap` or `GapFTN`.

It needs one module that is not on the search path of the other gap files:
`OAI.NumberTheory.DirichletL.Nonvanishing`, whose theorem

    OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re : 7/8 < s.re → riemannZeta s ≠ 0

is the one `math/GRH/src/iterations/048-littlewood/Results.lean` already uses
(`zeroFreeAbove_seven_eighths`, `mertens_seven_eighths`).  It compiles only
with three extra package directories on the search path (rellich-kondrachov,
StrongPNT, leancert).  Everything below is exactly as trustworthy as that
upstream theorem.  It was not audited here, and a zero-free half-plane beyond
7/8 is far stronger than the published results this development otherwise
relies on, so treat this cut as conditional on that library.

With it, the walk obeys `|walk n| ≤ C·n^(7/8+ε)` with no hypothesis
(`Littlewood.mertens_bound_of_zero_free`), so the integral exists wherever
`3/8 < τ·t`, and the PDE gap shrinks to the strip `0 < τ·t ≤ 3/8`.
-/
namespace FTNSevenEighths
open FTNSwayPDE FTNLaplaceGap FTNNarrowing

/-- The walk bound of exponent `7/8 + ε`, with a nonnegative constant. -/
theorem walk_bound_seven_eighths {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |((N.walk n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + (3 / 8 + ε)) := by
  have hT : ThetaBound (7 / 8) NoPriors.M :=
    Littlewood.mertens_bound_of_zero_free (by norm_num) (by norm_num)
      (fun s hs _ => OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs)
  obtain ⟨C, hC⟩ := hT ε hε
  refine ⟨|C|, abs_nonneg C, fun n hn => ?_⟩
  have hb := hC n hn
  have heq : NoPriors.M n = N.walk n := by
    rw [N.walk_eq_moebius]
    rfl
  rw [heq] at hb
  have he : (1 : ℝ) / 2 + (3 / 8 + ε) = 7 / 8 + ε := by ring
  rw [he]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- The integral exists wherever `τ·t` exceeds three eighths. -/
theorem integralExists_of_three_eighths_lt {t : ℝ} (ht : 3 / 8 < N.τ * t) :
    IntegralExists t := by
  have hε : 0 < (N.τ * t - 3 / 8) / 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := walk_bound_seven_eighths hε
  exact integralExists_of_walk_bound hC0 (by linarith) hC (by linarith)

/-- The Laplace equation holds wherever `τ·t` exceeds three eighths. -/
theorem laplaceAt_of_three_eighths_lt {t : ℝ} (ht : 3 / 8 < N.τ * t) (u : ℝ) :
    LaplaceAt t u :=
  laplaceAt_of_known_above (fun _ h => integralExists_of_three_eighths_lt h) ht u

/-- **The gap on the shorter strip.**  RH holds exactly when the PDE of `FTNGapPDE`
holds at every pair with `0 < t`, `τ·t ≤ 3/8`, `0 ≤ u`. -/
theorem RH_iff_gap_three_eighths :
    RiemannHypothesis ↔
      ∀ t u : ℝ, 0 < t → N.τ * t ≤ 3 / 8 → 0 ≤ u → FTNGapPDE.PDE t u :=
  RH_iff_gap_of_known (by norm_num) fun _ h => integralExists_of_three_eighths_lt h

/-- **The shorter strip, zero turn only.** -/
theorem RH_iff_zeroTurnGap_three_eighths :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → N.τ * t ≤ 3 / 8 → FTNGapPDE.PDE t 0 :=
  RH_iff_zeroTurnGap_of_known (by norm_num) fun _ h => integralExists_of_three_eighths_lt h

/-- **The shorter strip, zero turn, continuity only.**  RH holds exactly when
the zero-turn first part of the integral is continuous in `t` at every `t`
with `0 < τ·t ≤ 3/8`. -/
theorem RH_iff_zeroTurn_continuous_three_eighths :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ 3 / 8 → ContinuousAt (fun y => part₁ y 0) t :=
  RH_iff_zeroTurn_continuous_of_known (by norm_num)
    fun _ h => integralExists_of_three_eighths_lt h

end FTNSevenEighths
#print axioms OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re
#print axioms FTNSevenEighths.integralExists_of_three_eighths_lt
#print axioms FTNSevenEighths.laplaceAt_of_three_eighths_lt
#print axioms FTNSevenEighths.RH_iff_gap_three_eighths
#print axioms FTNSevenEighths.RH_iff_zeroTurnGap_three_eighths
#print axioms FTNSevenEighths.RH_iff_zeroTurn_continuous_three_eighths
