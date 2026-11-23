import FTNReferenceBounds
import FTNSelectedIntegral

/-! Preserve the original cancellation reductions while replacing the reference
power by a finite construction using the confirmed turn operations. These are
closed equivalences; no comparison is assumed or added to Isomorphism. -/
namespace FTNNative.ReferenceConstruction
open FTNNative
open scoped FTNSurfaceSyntax

/-- Count the completed allowance turns, then add that count to itself once
per completed turn. No coefficient power is used to construct this cutoff. -/
noncomputable def cutoff (p : PrimeBase) (k : ℕ) : ℕ :=
  let turns := ⌊(allowance p k).epsilonAmount⌋₊
  ∑ _ ∈ Finset.range turns, turns

theorem cutoff_eq (p : PrimeBase) (k : ℕ) :
    cutoff p k = (⌊(allowance p k).epsilonAmount⌋₊)^2 := by
  simp [cutoff, pow_two]

theorem allowance_one_le (p : PrimeBase) (k : ℕ) :
    1 ≤ (allowance p k).epsilonAmount := by
  rw [allowance_value]
  apply one_le_pow₀
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  linarith [one_div_pos.mpr hp]

private theorem reference_unit_amount : (ε^τ).epsilonAmount = 1 := by
  simp [Expression.epsilonAmount, ε, Base.period, HPow.hPow]

noncomputable def budget (p : PrimeBase) (k : ℕ) : ℝ :=
  (reference p (ε^τ) k).epsilonAmount

theorem budget_eq (p : PrimeBase) (k : ℕ) :
    budget p k = (clock k).epsilonAmount * (allowance p k).epsilonAmount := by
  rw [budget, reference_tracks_clock_allowance, reference_unit_amount, one_mul]

theorem reference_eq_budget (p : PrimeBase) (initial : Expression) (k : ℕ) :
    (reference p initial k).epsilonAmount = initial.epsilonAmount * budget p k := by
  rw [reference_tracks_clock_allowance, budget_eq]
  ring

theorem budget_nonneg (p : PrimeBase) (k : ℕ) : 0 ≤ budget p k := by
  rw [budget_eq, clock_value]
  exact mul_nonneg (by positivity) ((allowance_one_le p k).trans' (by norm_num))

theorem clock_le_budget (p : PrimeBase) (k : ℕ) :
    (clock k).epsilonAmount ≤ budget p k := by
  rw [budget_eq]
  have hc : 0 ≤ (clock k).epsilonAmount := by rw [clock_value]; positivity
  nlinarith [allowance_one_le p k]

/-- The already-proved short-cycle removal fits within four unit references. -/
theorem removal_error (p : PrimeBase) (k n : ℕ)
    (hn : (n : ℝ) ≤ (clock k).epsilonAmount) :
    |N.crossProjection n - (remainingAngularAmount (cutoff p k) n 1).epsilonAmount| ≤
      4 * budget p k := by
  have heq : (remainingAngularAmount (cutoff p k) n 1).epsilonAmount =
      N.largeCycleRemainder (cutoff p k) n :=
    (remainingAngularAmount_complete _ _).trans (remainingDistance_eq_remainder _ _)
  rw [heq, cutoff_eq]
  apply (N.abs_crossProjection_sub_square_remainder_le n _).trans
  rw [budget_eq]
  have ha := allowance_one_le p k
  have hf : (⌊(allowance p k).epsilonAmount⌋₊ : ℝ) ≤ (allowance p k).epsilonAmount :=
    Nat.floor_le (by linarith)
  calc
    4 * (n : ℝ) * (⌊(allowance p k).epsilonAmount⌋₊ : ℝ)
        ≤ 4 * (n : ℝ) * (allowance p k).epsilonAmount :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ 4 * (clock k).epsilonAmount * (allowance p k).epsilonAmount :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by linarith)
    _ = 4 * ((clock k).epsilonAmount * (allowance p k).epsilonAmount) := by ring

/-- At each prime reference, adding four initial turns covers the removed
short cycles. Adding five also covers the already-controlled diagonal. -/
theorem pair_bound_iff_remainder_bound (p : PrimeBase) :
    (∃ initial : Expression, 0 ≤ initial.epsilonAmount ∧
      ∀ k n : ℕ, 1 ≤ n → (n : ℝ) ≤ (clock k).epsilonAmount →
        N.pairProjection n ≤ (reference p initial k).epsilonAmount) ↔
    (∃ initial : Expression, 0 ≤ initial.epsilonAmount ∧
      ∀ k n : ℕ, 1 ≤ n → (n : ℝ) ≤ (clock k).epsilonAmount →
        (remainingAngularAmount (cutoff p k) n 1).epsilonAmount ≤
          (reference p initial k).epsilonAmount) := by
  constructor
  · rintro ⟨initial, hi, hb⟩
    refine ⟨ε^((initial.epsilonAmount + 4)·τ), ?_, ?_⟩
    · rw [epsilon_amount]; linarith
    · intro k n hn hclock
      have hmain := hb k n hn hclock
      have herr := (abs_le.mp (removal_error p k n hclock)).1
      have hcross := N.crossProjection_le_pairProjection n
      rw [reference_eq_budget] at hmain
      rw [reference_eq_budget, epsilon_amount]
      nlinarith
  · rintro ⟨initial, hi, hb⟩
    refine ⟨ε^((initial.epsilonAmount + 5)·τ), ?_, ?_⟩
    · rw [epsilon_amount]; linarith
    · intro k n hn hclock
      have hmain := hb k n hn hclock
      have herr := (abs_le.mp (removal_error p k n hclock)).2
      have hpair := N.pairProjection_le_cross n
      have hnB : (n : ℝ) ≤ budget p k := hclock.trans (clock_le_budget p k)
      rw [reference_eq_budget] at hmain
      rw [reference_eq_budget, epsilon_amount]
      nlinarith

/-- Full equivalence to the existing RH sufficient condition, preserving the
short-cycle and diagonal removals. The reference is constructed, not powered. -/
theorem pairProjectionLaw_iff_constructed_remainder : N.PairProjectionLaw ↔
    ∀ p : PrimeBase, ∃ initial : Expression, 0 ≤ initial.epsilonAmount ∧
      ∀ k n : ℕ, 1 ≤ n → (n : ℝ) ≤ (clock k).epsilonAmount →
        (remainingAngularAmount (cutoff p k) n 1).epsilonAmount ≤
          (reference p initial k).epsilonAmount := by
  have hg : N.PairProjectionLaw ↔
      ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → N.pairProjection n ≤ C * (n : ℝ)^(1+d) := by
    constructor
    · intro h d hd
      obtain ⟨C, hC⟩ := h d hd
      refine ⟨|C|, abs_nonneg C, ?_⟩
      intro n hn
      exact (hC n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · intro h d hd
      obtain ⟨C, _, hC⟩ := h d hd
      exact ⟨C, hC⟩
  rw [hg, growth_iff_reference]
  exact forall_congr' pair_bound_iff_remainder_bound

section WrittenComparison
open scoped FTNLeanComparison

/-- All comparisons use the permitted expression comparison. The construction
contains no real powers in its statement, and no unexplained scale constant. -/
theorem pairProjectionLaw_iff_expression_comparison : N.PairProjectionLaw ↔
    ∀ p : PrimeBase, ∃ initial : Expression, ε^(0·τ) ≤ initial ∧
      ∀ k t : ℕ, ε^(1·τ) ≤ ε^((t : ℝ)·τ) →
        ε^((t : ℝ)·τ) ≤ clock k →
        remainingAngularAmount (cutoff p k) t 1 ≤ reference p initial k := by
  rw [pairProjectionLaw_iff_constructed_remainder]
  simp only [FTNLeanComparison.le_iff, epsilon_amount]
  have hnat (t : ℕ) : (1 : ℝ) ≤ (t : ℝ) ↔ 1 ≤ t := by exact_mod_cast Iff.rfl
  simp only [hnat]

/-- Same gap with the accumulated expression explicitly parameterized 0..t. -/
theorem pairProjectionLaw_iff_accumulation_comparison : N.PairProjectionLaw ↔
    ∀ p : PrimeBase, ∃ initial : Expression, ε^(0·τ) ≤ initial ∧
      ∀ k t : ℕ, ε^(1·τ) ≤ ε^((t : ℝ)·τ) →
        ε^((t : ℝ)·τ) ≤ clock k →
        remainingAccumulation (cutoff p k) t ≤ reference p initial k := by
  rw [pairProjectionLaw_iff_expression_comparison]
  have hpos (t : ℕ) (h : ε^(1·τ) ≤ ε^((t : ℝ)·τ)) : 1 ≤ t := by
    rw [FTNLeanComparison.le_iff, epsilon_amount, epsilon_amount] at h
    exact_mod_cast h
  constructor
  · intro h p
    obtain ⟨initial, hi, hb⟩ := h p
    refine ⟨initial, hi, ?_⟩
    intro k t ht hc
    have hval := remainingAccumulation_eq (cutoff p k) t (hpos t ht)
    change (remainingAccumulation _ _).epsilonAmount = _ at hval
    rw [FTNLeanComparison.le_iff, hval]
    exact hb k t ht hc
  · intro h p
    obtain ⟨initial, hi, hb⟩ := h p
    refine ⟨initial, hi, ?_⟩
    intro k t ht hc
    have hval := remainingAccumulation_eq (cutoff p k) t (hpos t ht)
    change (remainingAccumulation _ _).epsilonAmount = _ at hval
    rw [FTNLeanComparison.le_iff, ← hval]
    exact hb k t ht hc

end WrittenComparison

/-- A literal example of the reference construction's first two steps. -/
theorem reference_two_examples :
    DistanceEq (reference ⟨2, Nat.prime_two⟩ (ε^(1·τ)) 1) (ε^(3·τ)) ∧
    DistanceEq (reference ⟨2, Nat.prime_two⟩ (ε^(1·τ)) 2) (ε^(9·τ)) := by
  simp only [DistanceEq, reference_value, epsilon_amount]
  norm_num

end FTNNative.ReferenceConstruction
#print axioms FTNNative.ReferenceConstruction.removal_error
#print axioms FTNNative.ReferenceConstruction.pairProjectionLaw_iff_constructed_remainder

#print axioms FTNNative.ReferenceConstruction.pairProjectionLaw_iff_expression_comparison
#print axioms FTNNative.ReferenceConstruction.reference_two_examples

#print axioms FTNNative.ReferenceConstruction.pairProjectionLaw_iff_accumulation_comparison
