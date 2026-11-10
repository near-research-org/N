import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import RHSerialization.EtaIdentity

/-!
Bounds for the paired arithmetic series used to translate zeta in the critical strip.
These are analytic supporting lemmas, not declarations of native syntax or proofs of RH.
-/
namespace RHSerialization
open Set Complex

theorem power_step_bound (s : ℂ) (x : ℝ) (hx : 0 < x) (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * x ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    simp [this] at hs
  have hd : ∀ t ∈ Icc x (x + 1),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x (x + 1)) t := by
    intro t ht
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (hx.trans_le ht.1)) hs0).hasDerivWithinAt
  have hb : ∀ t ∈ Ico x (x + 1),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hx.trans_le ht.1)]
    simp only [sub_re, neg_re, one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)) (norm_nonneg s)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb
    (x + 1) (show x + 1 ∈ Icc x (x + 1) from ⟨by linarith, le_rfl⟩)
  simpa only [add_sub_cancel_left, mul_one, norm_sub_rev] using h

#print axioms power_step_bound

theorem pairedEta_summable {s : ℂ} (hs : 0 < s.re) :
    Summable (pairTerm s) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re - 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hbase
  have hmajor := hshift.mul_left ‖s‖
  apply Summable.of_norm_bounded hmajor
  intro n
  have hstep : ‖pairTerm s n‖ ≤ ‖s‖ * (2 * (n : ℝ) + 1) ^ (-s.re - 1) := by
    simpa [pairTerm, add_assoc, one_add_one_eq_two] using
      power_step_bound s (2 * (n : ℝ) + 1) (by positivity) hs
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity)
      (show (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      (by linarith)) (norm_nonneg s))

#print axioms pairedEta_summable
end RHSerialization
