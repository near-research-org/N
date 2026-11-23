import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! A carry identity connecting a finite p-ring residue to the actual
Nyman--Beurling fractional-part functions. No L² integral is evaluated here. -/
namespace FractionalPartCarry

/-- The fractional-part dilation difference is exactly a finite-ring carry. -/
theorem fract_dilation_carry (t : ℝ) {p : ℕ} (hp : p ≠ 0) :
    Int.fract t - (p : ℝ) * Int.fract (t / p) = -(⌊t⌋ % (p : ℤ) : ℤ) := by
  rw [Int.fract, Int.fract, Int.floor_div_natCast, Int.emod_def]
  push_cast
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  field_simp
  ring

/-- For the two-ring, squared carry energy is the odd-cell indicator. -/
theorem two_ring_carry_square (t : ℝ) :
    (Int.fract t - 2 * Int.fract (t / 2)) ^ 2 = (⌊t⌋ % 2 : ℤ) := by
  have h := fract_dilation_carry t (p := 2) (by norm_num)
  norm_num at h
  rw [h]
  have hmod : ⌊t⌋ % 2 = 0 ∨ ⌊t⌋ % 2 = 1 := by omega
  rcases hmod with hmod | hmod <;> simp [hmod]

/-- The same carry is read at reciprocal position, exactly as in NB functions. -/
theorem inverse_two_ring_carry_square (x : ℝ) :
    (Int.fract (1 / x) - 2 * Int.fract (1 / (2 * x))) ^ 2 =
      (⌊1 / x⌋ % 2 : ℤ) := by
  rw [show 1 / (2 * x) = (1 / x) / 2 by rw [div_div, mul_comm]]
  exact two_ring_carry_square (1 / x)

end FractionalPartCarry

/-- info: 'FractionalPartCarry.fract_dilation_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.fract_dilation_carry

/-- info: 'FractionalPartCarry.two_ring_carry_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.two_ring_carry_square

/-- info: 'FractionalPartCarry.inverse_two_ring_carry_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FractionalPartCarry.inverse_two_ring_carry_square
