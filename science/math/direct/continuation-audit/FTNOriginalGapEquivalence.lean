import ClassRH
import FTNGapSyntaxPeeling
import FTNRuleCoordinates

/-! Audit of the preserved gap and the saved PDE; no new FTN syntax.
This file closes the converse of the existing sufficient RH condition and
makes explicit that the already-proved mixed derivative equation does not
remove the remaining proof obligation. It does not prove RH. -/
namespace FTNOriginalGapEquivalence

theorem pairProjectionLaw_of_RH (hRH : RiemannHypothesis) : N.PairProjectionLaw := by
  have hm := LittlewoodResults.RH_iff_classBound.mp hRH
  intro δ hδ
  obtain ⟨C, hC⟩ := hm (δ/2) (by linarith)
  refine ⟨C^2, fun n hn => ?_⟩
  have hb := hC n hn
  have heq : NoPriors.M n = N.walk n := by
    rw [N.walk_eq_moebius]
    rfl
  rw [heq] at hb
  have hp : 0 ≤ (n : ℝ) ^ ((1:ℝ)/2 + δ/2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hb' : |(N.walk n : ℝ)| ≤ |C| * (n : ℝ) ^ ((1:ℝ)/2 + δ/2) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hp)
  have hsq := (sq_le_sq₀ (abs_nonneg (N.walk n : ℝ)) (mul_nonneg (abs_nonneg C) hp)).mpr hb'
  have hr : ((n : ℝ) ^ ((1:ℝ)/2 + δ/2)) ^ 2 = (n : ℝ) ^ (1+δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    push_cast
    ring
  rw [N.pairProjection_eq]
  simpa only [sq_abs, mul_pow, hr] using hsq

theorem RH_iff_pairProjectionLaw : RiemannHypothesis ↔ N.PairProjectionLaw :=
  ⟨pairProjectionLaw_of_RH, N.RH_of_pairProjectionLaw⟩

open FTNNative FTNNative.ReferenceConstruction
open scoped FTNSurfaceSyntax

/-- The exact finite-return remainder from the preserved checkpoint is
necessary and sufficient, not merely sufficient, for RH. Backend statement. -/
theorem RH_iff_preserved_remainder : RiemannHypothesis ↔
    ∀ p : PrimeBase, ∃ m : ℕ, ∀ k : ℕ, ∀ j : Fin (completedStageTurns k),
      (remainingAccumulation (cutoff p k) (j.val+1)).epsilonAmount ≤
        (reference p (ε^((m : ℝ)·τ)) k).epsilonAmount :=
  RH_iff_pairProjectionLaw.trans pairProjectionLaw_iff_finite_returns

/-- A proposition naming the exact existing PDE only for this logical audit.
This is not a proposed FTN surface operator or a new open conjecture. -/
def SavedPDE : Prop :=
  ∀ (p q : PrimeBase) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    N.partial₂ (fun a b =>
      N.partial₁ (fun a b => (ruleTurnPair p q a b).epsilonAmount) a b) a b =
      (p.val : ℝ) * (q.val : ℝ) * N.spinAt ((p.val : ℝ)*a) *
        N.spinAt ((q.val : ℝ)*b)

theorem savedPDE_proved : SavedPDE := fun p q _ _ ha hb =>
  ruleTurnPair_mixed_right p q ha hb

/-- Invoking the saved PDE leaves the same RH obligation: the PDE is already
proved. This does NOT assert that a different PDE characterization is impossible. -/
theorem savedPDE_implication_iff_gap :
    (SavedPDE → N.PairProjectionLaw) ↔ N.PairProjectionLaw :=
  ⟨fun h => h savedPDE_proved, fun h _ => h⟩

theorem savedPDE_implication_iff_RH :
    (SavedPDE → N.PairProjectionLaw) ↔ RiemannHypothesis :=
  savedPDE_implication_iff_gap.trans RH_iff_pairProjectionLaw.symm

end FTNOriginalGapEquivalence
#print axioms FTNOriginalGapEquivalence.RH_iff_preserved_remainder
#print axioms FTNOriginalGapEquivalence.savedPDE_proved
#print axioms FTNOriginalGapEquivalence.savedPDE_implication_iff_RH
