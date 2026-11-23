import FTNReferenceRemainder

/-! Syntax peeling only: eliminate the initial sign condition and the two
endpoint range comparisons by whole-turn witnesses and finite enumeration.
The one remaining comparison is retained as backend evidence, not proposed
as new FTN surface syntax. No RH claim or new dynamical law is introduced. -/
namespace FTNNative.ReferenceConstruction
open scoped FTNSurfaceSyntax

def completedStageTurns : ℕ → ℕ
  | 0 => 1
  | k+1 => completedStageTurns k + completedStageTurns k

theorem completedStageTurns_amount (k : ℕ) :
    (completedStageTurns k : ℝ) = (clock k).epsilonAmount := by
  induction k with
  | zero =>
    rw [clock_value]
    norm_num [completedStageTurns]
  | succ k ih =>
    simp only [completedStageTurns, Nat.cast_add, clock, doubleAmount_value]
    rw [ih]
    ring

private theorem raw_integral_gap : N.PairProjectionLaw ↔
    ∀ p : PrimeBase, ∃ initial : Expression, 0 ≤ initial.epsilonAmount ∧
      ∀ k t : ℕ, (1 : ℝ) ≤ t → (t : ℝ) ≤ (clock k).epsilonAmount →
        (remainingAccumulation (cutoff p k) t).epsilonAmount ≤
          (reference p initial k).epsilonAmount := by
  simpa only [FTNLeanComparison.le_iff, epsilon_amount] using
    pairProjectionLaw_iff_accumulation_comparison

/-- Same quantified obligation with one whole-turn start per prime and only
actual positive completed returns in each finite stage. All original
quantifier dependencies and integral/cutoff constructions are preserved. -/
theorem pairProjectionLaw_iff_finite_returns : N.PairProjectionLaw ↔
    ∀ p : PrimeBase, ∃ m : ℕ, ∀ k : ℕ, ∀ j : Fin (completedStageTurns k),
      (remainingAccumulation (cutoff p k) (j.val+1)).epsilonAmount ≤
        (reference p (ε^((m : ℝ)·τ)) k).epsilonAmount := by
  rw [raw_integral_gap]
  constructor
  · intro h p
    obtain ⟨initial, _, hbound⟩ := h p
    obtain ⟨m, hm⟩ := exists_nat_ge initial.epsilonAmount
    refine ⟨m, fun k j => ?_⟩
    have hpos : (1 : ℝ) ≤ (j.val+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hstage : ((j.val+1 : ℕ) : ℝ) ≤ (clock k).epsilonAmount := by
      rw [← completedStageTurns_amount]
      exact_mod_cast Nat.succ_le_of_lt j.isLt
    apply (hbound k (j.val+1) hpos hstage).trans
    rw [reference_eq_budget, reference_eq_budget, epsilon_amount]
    exact mul_le_mul_of_nonneg_right hm (budget_nonneg p k)
  · intro h p
    obtain ⟨m, hbound⟩ := h p
    refine ⟨ε^((m : ℝ)·τ), ?_, ?_⟩
    · rw [epsilon_amount]
      exact Nat.cast_nonneg m
    · intro k t ht hstage
      have htNat : 1 ≤ t := by exact_mod_cast ht
      have hn : t ≤ completedStageTurns k := by
        rw [← completedStageTurns_amount] at hstage
        exact_mod_cast hstage
      let j : Fin (completedStageTurns k) := ⟨t-1, by omega⟩
      have hj : j.val+1 = t := by dsimp [j]; omega
      simpa only [hj] using hbound k j

end FTNNative.ReferenceConstruction
#print axioms FTNNative.ReferenceConstruction.pairProjectionLaw_iff_finite_returns
