import CommutativeMonoids
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

namespace FTM.SpinCancellation

open scoped BigOperators

theorem sum_eq_zero {α K : Type*} [Fintype α] [Field K]
    (spin : FTM.Spin α) (weight : α → K) (phase : K)
    (nontrivial : phase ≠ 1)
    (rotates : ∀ x, weight (spin.forward x) = phase * weight x) :
    ∑ x, weight x = 0 := by
  let rotation : α ≃ α := {
    toFun := spin.forward
    invFun := spin.backward
    left_inv := spin.backward_forward
    right_inv := spin.forward_backward }
  have unchanged : ∑ x, weight (spin.forward x) = ∑ x, weight x :=
    Equiv.sum_comp rotation weight
  have fixed : phase * (∑ x, weight x) = ∑ x, weight x := by
    calc
      phase * (∑ x, weight x) = ∑ x, phase * weight x := Finset.mul_sum ..
      _ = ∑ x, weight (spin.forward x) :=
        Finset.sum_congr rfl (fun x _ => (rotates x).symm)
      _ = ∑ x, weight x := unchanged
  have annihilates : (phase - 1) * (∑ x, weight x) = 0 := by
    rw [sub_mul, one_mul, fixed, sub_self]
  exact (mul_eq_zero.mp annihilates).resolve_left (sub_ne_zero.mpr nontrivial)

open FTM.CommutativeMonoids

private instance : Fintype Three where
  elems := {.a, .b, .c}
  complete := by intro x; cases x <;> simp

private def weight {K : Type*} [Field K] (ω : K) : Three → K
  | .a => 1
  | .b => ω
  | .c => ω ^ 2

theorem three_cycle {K : Type*} [Field K] (ω : K)
    (closed : ω ^ 3 = 1) (nontrivial : ω ≠ 1) :
    1 + ω + ω ^ 2 = 0 := by
  have rotates : ∀ x : Three, weight ω (q.spin.forward x) = ω * weight ω x := by
    intro x
    cases x with
    | a => change ω = ω * 1; rw [mul_one]
    | b => change ω ^ 2 = ω * ω; rw [pow_two]
    | c =>
      change 1 = ω * ω ^ 2
      calc
        1 = ω ^ 3 := closed.symm
        _ = ω * ω ^ 2 := pow_succ' ω 2
  have result := sum_eq_zero (α := Three) q.spin (weight ω) ω nontrivial rotates
  have points : (Finset.univ : Finset Three) = {.a, .b, .c} := rfl
  simpa [points, weight, add_assoc] using result

example {K : Type*} [Field K] {ω : K} (h : IsPrimitiveRoot ω 3) :
    1 + ω + ω ^ 2 = 0 :=
  three_cycle ω h.pow_eq_one (h.ne_one (by decide))

example : (1 : ℚ) ^ 3 = 1 ∧ 1 + (1 : ℚ) + (1 : ℚ) ^ 2 ≠ 0 := by
  norm_num

#print axioms sum_eq_zero
#print axioms three_cycle

end FTM.SpinCancellation
