import RHSerialization.NativeArithmetic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Two explicit domains for the same signed click/ring data.

The arithmetic context denotes count / product(rings). The phase context denotes
exp(2*pi*I*count/product(rings)). They are not interchangeable interpretations.
This file proves domain-specific rewrites; it does not change the fractional
meaning of Expr.click or assert a universal flat-string parser.
-/
namespace RHSerialization.Native
noncomputable section

structure RingClick where
  count : Int
  rings : List RingLabel

def RingClick.denominator (c : RingClick) : ℕ := (c.rings.map Subtype.val).prod

theorem RingClick.denominator_pos (c : RingClick) : 0 < c.denominator := by
  apply List.prod_pos
  intro n hn
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn
  rcases r.property with h | h
  · simp [h]
  · exact h.pos

def RingClick.fractional (c : RingClick) : ℂ :=
  (c.count : ℂ) / (c.denominator : ℂ)

def RingClick.phase (c : RingClick) : ℂ :=
  Complex.exp (((2 * Real.pi * (c.count : ℝ) / (c.denominator : ℝ) : ℝ) : ℂ) * Complex.I)

def quarterClick : RingClick := ⟨1, [twoLabel, twoLabel]⟩
def eighthClick : RingClick := ⟨1, [twoLabel, twoLabel, twoLabel]⟩

theorem quarter_denominator : quarterClick.denominator = 4 := by
  rfl

theorem eighth_denominator : eighthClick.denominator = 8 := by
  rfl

theorem quarter_fractional : quarterClick.fractional = 1/4 := by
  rw [RingClick.fractional, quarter_denominator]
  simp only [quarterClick, Int.cast_one,
    Nat.cast_ofNat]

theorem quarter_phase : quarterClick.phase = Complex.I := by
  rw [RingClick.phase, quarter_denominator]
  simp only [quarterClick, Int.cast_one,
    Nat.cast_ofNat]
  convert Complex.exp_pi_div_two_mul_I using 1
  push_cast
  congr 1
  ring

theorem eighth_phase :
    eighthClick.phase = (Real.sqrt 2 : ℂ)/2 + ((Real.sqrt 2 : ℂ)/2)*Complex.I := by
  have ha : (2 * Real.pi * (eighthClick.count : ℝ) /
      (eighthClick.denominator : ℝ)) = Real.pi/4 := by
    rw [eighth_denominator]
    simp only [eighthClick, Int.cast_one, Nat.cast_ofNat]
    ring
  rw [RingClick.phase, ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  rfl

theorem rootTwo_eighth_phase :
    (Real.sqrt 2 : ℂ) * eighthClick.phase = 1 + Complex.I := by
  rw [eighth_phase]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (1/2 + Complex.I/2) * hs

/-- The native degree-two root of positive two uses the same positive branch. -/
theorem native_rootTwo_value (z : ℂ) :
    (Expr.root (.ring twoLabel) (.ring twoLabel)).eval z = (Real.sqrt 2 : ℂ) := by
  simp only [Expr.eval, twoLabel]
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  simp only [one_div]

theorem native_rootTwo_eighth_phase (z : ℂ) :
    (Expr.root (.ring twoLabel) (.ring twoLabel)).eval z * eighthClick.phase =
      1 + Complex.I := by
  rw [native_rootTwo_value, rootTwo_eighth_phase]

#print axioms quarter_fractional
#print axioms quarter_phase
#print axioms native_rootTwo_eighth_phase

end
end RHSerialization.Native
