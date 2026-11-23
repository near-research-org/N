import FTNReferenceConstruction
import Mathlib.Data.Nat.Log

/-! Closed equivalence checking the candidate reference construction against
the original family of growth bounds. No new RH assumption is introduced. -/
namespace FTNNative.ReferenceConstruction
open FTNNative
open scoped FTNSurfaceSyntax

/-- Every positive integer endpoint lies below a doubling-clock stage that
is at most twice that endpoint. The logarithm is only a proof witness. -/
theorem clock_covers (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, (n : ℝ) ≤ (clock k).epsilonAmount ∧
      (clock k).epsilonAmount ≤ 2 * (n : ℝ) := by
  refine ⟨Nat.log 2 n + 1, ?_, ?_⟩
  · rw [clock_value]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  · rw [clock_value, pow_succ]
    have h : (2 : ℝ)^Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    linarith

/-- Quantifying over the finite prime-based reference constructions gives
exactly the same growth condition, not a stronger fixed-exponent assertion. -/
theorem growth_iff_reference (f : ℕ → ℝ) :
    (∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → f n ≤ C * (n : ℝ)^(1+d)) ↔
    (∀ p : PrimeBase, ∃ initial : Expression, 0 ≤ initial.epsilonAmount ∧
      ∀ k n : ℕ, 1 ≤ n → (n : ℝ) ≤ (clock k).epsilonAmount →
        f n ≤ (reference p initial k).epsilonAmount) := by
  constructor
  · intro h p
    obtain ⟨d, hd, hfactor⟩ := factor_has_allowance p
    obtain ⟨C, hC, hbound⟩ := h d hd
    refine ⟨ε^(C·τ), ?_, ?_⟩
    · simpa only [epsilon_amount] using hC
    · intro k n hn hclock
      rw [reference_value, epsilon_amount, ← hfactor,
        Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
      rw [clock_value] at hclock
      exact (hbound n hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg n) hclock (by linarith)) hC)
  · intro h d hd
    obtain ⟨p, hp⟩ := factor_below_allowance hd
    obtain ⟨initial, hi, hb⟩ := h p
    refine ⟨initial.epsilonAmount * (2 : ℝ)^(1+d), mul_nonneg hi (by positivity), ?_⟩
    intro n hn
    obtain ⟨k, hnk, hkn⟩ := clock_covers n hn
    have hpow : (2 * (1 + 1 / (p.val : ℝ)))^k ≤ ((2 : ℝ)^k)^(1+d) := by
      rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    have hbig : ((2 : ℝ)^k)^(1+d) ≤ (2 * (n : ℝ))^(1+d) := by
      rw [← clock_value] at *
      exact Real.rpow_le_rpow (by rw [clock_value]; positivity) hkn (by linarith)
    calc
      f n ≤ (reference p initial k).epsilonAmount := hb k n hn hnk
      _ = initial.epsilonAmount * (2 * (1 + 1 / (p.val : ℝ)))^k := reference_value p initial k
      _ ≤ initial.epsilonAmount * ((2 : ℝ)^k)^(1+d) := mul_le_mul_of_nonneg_left hpow hi
      _ ≤ initial.epsilonAmount * (2 * (n : ℝ))^(1+d) := mul_le_mul_of_nonneg_left hbig hi
      _ = (initial.epsilonAmount * (2 : ℝ)^(1+d)) * (n : ℝ)^(1+d) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)]
        ring

end FTNNative.ReferenceConstruction
#print axioms FTNNative.ReferenceConstruction.clock_covers
#print axioms FTNNative.ReferenceConstruction.growth_iff_reference
