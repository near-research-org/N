import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! The eta multiplier is nonzero to the left of Re(z) = 1.

This is a zero-equivalence ingredient, not a proof of the eta/zeta identity.
-/
namespace RHSerialization

theorem one_sub_two_cpow_ne_zero {z : ℂ} (hz : z.re < 1) :
    1 - (2 : ℂ) ^ (1-z) ≠ 0 := by
  intro h
  have heq : (2 : ℂ) ^ (1-z) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : (2 : ℝ) ^ (1-z.re) = 1 := by
    have hn := congrArg norm heq
    simpa only [← Complex.ofReal_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
      Complex.sub_re, Complex.one_re, norm_one] using hn
  have hgt : (1 : ℝ) < 2 ^ (1-z.re) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr hz)
  exact (ne_of_gt hgt) hnorm

#print axioms one_sub_two_cpow_ne_zero

end RHSerialization
