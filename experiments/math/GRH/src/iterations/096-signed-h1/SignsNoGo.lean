import Mathlib.Tactic

/-! **Why spins cannot carry both subtraction and Frobenius on the coefficients (096).**

1. An idempotent semiring (x + x = x, the tropical rule) in which every element has a negative is
   trivial: subtraction and the tropical "max" cannot live on the same coefficients.
2. A commutative ring in which x ↦ x² and x ↦ x³ are both additive (Frobenius for 2 and 3 at once)
   is Boolean: x² = x, so every such power map is the identity. A ring has a nontrivial Frobenius
   for one characteristic at a time, never for every growth. -/

namespace N.Signs

theorem idempotent_with_negatives_trivial {R : Type*} [Semiring R]
    (hid : ∀ x : R, x + x = x) (hneg : ∀ x : R, ∃ y, x + y = 0) (x : R) : x = 0 := by
  obtain ⟨y, hy⟩ := hneg x
  calc x = x + 0 := (add_zero x).symm
    _ = x + (x + y) := by rw [hy]
    _ = (x + x) + y := (add_assoc _ _ _).symm
    _ = x + y := by rw [hid]
    _ = 0 := hy

theorem frobenius_two_three_boolean {R : Type*} [CommRing R]
    (h2 : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2)
    (h3 : ∀ x y : R, (x + y) ^ 3 = x ^ 3 + y ^ 3) (x : R) : x ^ 2 = x := by
  have two : (2 : R) = 0 := by
    have := h2 1 1
    linear_combination this
  have := h3 x 1
  linear_combination this - (x ^ 2 + 2 * x) * two

#print axioms idempotent_with_negatives_trivial
#print axioms frobenius_two_three_boolean

end N.Signs
