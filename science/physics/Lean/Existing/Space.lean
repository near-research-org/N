import FTN

/- Ported unchanged from physics/ToE/src/space/Space.lean except for FTN import, bridges and axiom audits. These mathematical implications do not by themselves identify physical measurements. -/
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The locked model of space (theories/physics/MODEL.md §2), the parts that are mathematics.
Space's directions are the turning parts of quaternions; a turn is a unit quaternion acting by
conjugation; turning forces use the cross product. -/
namespace N.Space
open Quaternion Matrix

/-- Lengths multiply: the quaternions are a clean number system. -/
theorem lengths_multiply (a b : ℍ[ℝ]) : normSq (a * b) = normSq a * normSq b :=
  map_mul normSq a b

/-- A direction in space: a quaternion with no real part. -/
def Direction (v : ℍ[ℝ]) : Prop := v.re = 0

/-- Turning a direction by a unit quaternion keeps it a direction. -/
theorem turn_keeps_direction (q v : ℍ[ℝ]) (hv : Direction v) : Direction (q * v * star q) := by
  unfold Direction at *
  simp [hv]
  ring

/-- Turning keeps lengths. -/
theorem turn_keeps_length (q v : ℍ[ℝ]) (hq : normSq q = 1) : normSq (q * v * star q) = normSq v := by
  rw [map_mul, map_mul, normSq_star, hq]; ring

/-- No origin: shifting every point by the same amount changes no distance. -/
theorem no_origin (a x y : EuclideanSpace ℝ (Fin 3)) : dist (x + a) (y + a) = dist x y := by
  simp [dist_eq_norm]

/-- The cross product is at right angles to both arrows. -/
theorem cross_right_angles (a b : Fin 3 → ℝ) : a ⬝ᵥ (crossProduct a b) = 0 ∧ b ⬝ᵥ (crossProduct a b) = 0 :=
  ⟨dot_self_cross a b, dot_cross_self a b⟩

/-- Its length is the area: |a × b|² = |a|²|b|² − (a·b)² (Lagrange). -/
theorem cross_length (a b : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ (crossProduct a b) = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

end N.Space

namespace N.Space

/-- The composition calculation in suite/compose.py is exact for any finite
list of unit quaternions, without relying on floating-point simulation. -/
theorem unit_product (qs : List (Quaternion ℝ))
    (h : ∀ q ∈ qs, Quaternion.normSq q = 1) :
    Quaternion.normSq qs.prod = 1 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons, map_mul, h q (by simp), ih (by
      intro a ha
      exact h a (by simp [ha]))]
    simp

/-- The suite's unit-turn operation cannot literally use FTN's raw tick spin
at every tick: tick four has zero spin. A physical turn must be another reading. -/
theorem raw_spin_zero_at_four : N.tickSpin 4 = 0 := by
  norm_num [N.tickSpin, N.tickBirths, N.classArrow, N.localArrow]

theorem raw_spin_not_unit_at_four :
    Quaternion.normSq ((N.tickSpin 4 : ℤ) : Quaternion ℝ) ≠ 1 := by
  rw [raw_spin_zero_at_four]
  norm_num

end N.Space

#print axioms N.Space.unit_product
#print axioms N.Space.raw_spin_zero_at_four
#print axioms N.Space.raw_spin_not_unit_at_four

#print axioms N.Space.lengths_multiply
#print axioms N.Space.turn_keeps_direction
#print axioms N.Space.turn_keeps_length
#print axioms N.Space.no_origin
#print axioms N.Space.cross_right_angles
#print axioms N.Space.cross_length
