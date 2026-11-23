import OAI.NumberTheory.DirichletL.CubicSieve.Initial
import Mathlib.Algebra.Order.Chebyshev

open scoped BigOperators
open OAI OAI.ActualEisensteinCubic OAI.ConcreteTraceCRT
open OAI.ConcretePrimeRowBridge
open OAI.ShortDraftHeckeBridge OAI.QuadraticInitialBound

set_option autoImplicit false

namespace DetectorCubicTail

local notation "O" => OAI.ActualEisensteinCubic.O

lemma norm_sum_sq_le_card {α : Type*} (A : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ A, f a‖ ^ 2 ≤ (A.card : ℝ) * ∑ a ∈ A, ‖f a‖ ^ 2 := by
  calc
    ‖∑ a ∈ A, f a‖ ^ 2 ≤ (∑ a ∈ A, ‖f a‖) ^ 2 := by
      gcongr
      exact norm_sum_le A f
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

theorem cubic_tail_energy {α : Type*}
    (A : Finset α) (F : Finset (Ideal O))
    (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (hsq : ∀ I ∈ F, Squarefree I)
    (N : ℕ) (hN : 1 ≤ N) (hnorm : ∀ I ∈ F, Ideal.absNorm I ≤ N)
    (coeff : α → Ideal O → ℂ) (phase : O → α → ℂ)
    (M : ℝ) (hM : 1 ≤ M) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ M)
    (hphase : ∀ z ∈ R, ∀ a ∈ A, ‖phase z a‖ ≤ 1) :
    (∑ z ∈ R, ‖∑ a ∈ A, phase z a *
      (∑ I ∈ F, coeff a I * (idealSexticRow F hFpos hFgood I z) ^ 2)‖ ^ 2) ≤
      (A.card : ℝ) * (initialSieveConstant * (M + (N : ℝ) ^ 2)) *
        ∑ a ∈ A, ∑ I ∈ F, ‖coeff a I‖ ^ 2 := by
  classical
  let T := fun z a => ∑ I ∈ F,
    coeff a I * (idealSexticRow F hFpos hFgood I z) ^ 2
  have point (z) (hz : z ∈ R) :
      ‖∑ a ∈ A, phase z a * T z a‖ ^ 2 ≤
        (A.card : ℝ) * ∑ a ∈ A, ‖T z a‖ ^ 2 := by
    apply (norm_sum_sq_le_card A (fun a => phase z a * T z a)).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro a ha
    rw [norm_mul]
    have hh : ‖phase z a‖ * ‖T z a‖ ≤ ‖T z a‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hphase z hz a ha) (norm_nonneg _)
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hh 2
  change (∑ z ∈ R, ‖∑ a ∈ A, phase z a * T z a‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ z ∈ R, (A.card : ℝ) * ∑ a ∈ A, ‖T z a‖ ^ 2 :=
      Finset.sum_le_sum point
    _ = (A.card : ℝ) * ∑ a ∈ A, ∑ z ∈ R, ‖T z a‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (A.card : ℝ) * ∑ a ∈ A,
        (initialSieveConstant * (M + (N : ℝ) ^ 2)) * ∑ I ∈ F, ‖coeff a I‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      exact OAI.SevenEighths.CubicSieve.ideal_initial_cubic_sieve
        F hFpos hFgood hsq N hN hnorm (coeff a) M hM R hR
    _ = _ := by rw [← Finset.mul_sum]; ring

end DetectorCubicTail

#print axioms DetectorCubicTail.cubic_tail_energy
