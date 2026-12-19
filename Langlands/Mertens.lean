module

public import Langlands.Moebius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# The Mertens function as a count of unpaired signs

A different round trip is allowed for each initial interval. The best possible
number of exceptions is exactly the norm of the sum on that interval.
-/

open Finset Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace N.Mertens

/-- The cumulative Möbius sum in the scalar field used by the Mellin transform. -/
@[expose] public noncomputable def value (n : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 n, (μ k : ℂ)

/-- Casting to complex numbers preserves the exact count of leftover signs. -/
public theorem norm_value (n : ℕ) :
    ‖value n‖ = ((∑ k ∈ Icc 1 n, μ k).natAbs : ℝ) := by
  rw [value, ← Int.cast_sum, Complex.norm_intCast]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- A real budget bounds the sum precisely when a sign-reversing round trip
can cover the prefix after removing at most that many indices. -/
public theorem budget_iff (n : ℕ) (budget : ℝ) :
    ‖value n‖ ≤ budget ↔ ∃ left ⊆ Icc 1 n,
      Moebius.Paired (Icc 1 n \ left) ∧ (left.card : ℝ) ≤ budget := by
  rw [norm_value]
  constructor
  · intro bound
    obtain ⟨left, sub, pairs, count⟩ := Moebius.optimal_pairing (Icc 1 n)
    exact ⟨left, sub, pairs, by rw [count]; exact bound⟩
  · rintro ⟨left, sub, pairs, h⟩
    exact (Nat.cast_le.mpr (Moebius.lower_bound sub pairs)).trans h

/-- The same correspondence holds uniformly over all sufficiently long intervals.
The exponent is a parameter. This does not assume any cancellation estimate. -/
public theorem growth_iff (r : ℝ) :
    (value =O[atTop] fun n ↦ (n : ℝ) ^ r) ↔
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ left ⊆ Icc 1 n,
        Moebius.Paired (Icc 1 n \ left) ∧ (left.card : ℝ) ≤ C * (n : ℝ) ^ r := by
  constructor
  · intro growth
    obtain ⟨C, h⟩ := growth.bound
    refine ⟨C, ?_⟩
    filter_upwards [h] with n hn
    rw [← budget_iff]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] using hn
  · rintro ⟨C, h⟩
    apply IsBigO.of_bound C
    filter_upwards [h] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r), budget_iff]
    exact hn

/-- With no cancellation estimate, removing the whole interval gives linear growth. -/
public theorem linear : value =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
  rw [growth_iff]
  refine ⟨1, Eventually.of_forall fun n ↦ ⟨Icc 1 n, Subset.rfl, ?_, ?_⟩⟩
  · simp [Moebius.paired_iff_sum_zero]
  · simp [Nat.card_Icc]

end N.Mertens
