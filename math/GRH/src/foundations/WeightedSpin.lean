import NativeFrontier
import SpinCancellation

namespace FTM.WeightedSpin

open scoped BigOperators

theorem difference {α K : Type*} [Fintype α] [CommRing K]
    (spin : FTM.Spin α) (amplitude phase : α → K) (ω : K)
    (rotates : ∀ x, phase (spin.forward x) = ω * phase x) :
    (1 - ω) * (∑ x, amplitude x * phase x) =
      ∑ x, (amplitude x - amplitude (spin.backward x)) * phase x := by
  let rotation : α ≃ α := {
    toFun := spin.forward
    invFun := spin.backward
    left_inv := spin.backward_forward
    right_inv := spin.forward_backward }
  have shifted : (∑ x, amplitude (spin.backward x) * phase x) =
      ω * (∑ x, amplitude x * phase x) := by
    calc
      (∑ x, amplitude (spin.backward x) * phase x) =
          ∑ x, amplitude (spin.backward (spin.forward x)) * phase (spin.forward x) :=
        (Equiv.sum_comp rotation (fun x => amplitude (spin.backward x) * phase x)).symm
      _ = ∑ x, ω * (amplitude x * phase x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [spin.backward_forward, rotates]
        ring
      _ = ω * (∑ x, amplitude x * phase x) := (Finset.mul_sum ..).symm
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, shifted, one_mul]

open FTM.CommutativeMonoids

private instance : Fintype Three where
  elems := {.a, .b, .c}
  complete := by intro x; cases x <;> simp

theorem three_cycle {K : Type*} [Field K] (ω a b c : K) (closed : ω ^ 3 = 1) :
    (1 - ω) * (a + b * ω + c * ω ^ 2) =
      (a - c) + (b - a) * ω + (c - b) * ω ^ 2 := by
  let amplitude : Three → K := fun x => match x with
    | .a => a | .b => b | .c => c
  let phase : Three → K := fun x => match x with
    | .a => 1 | .b => ω | .c => ω ^ 2
  have rotates : ∀ x : Three, phase (q.spin.forward x) = ω * phase x := by
    intro x
    cases x with
    | a => change ω = ω * 1; rw [mul_one]
    | b => change ω ^ 2 = ω * ω; rw [pow_two]
    | c =>
      change 1 = ω * ω ^ 2
      exact closed.symm.trans (pow_succ' ω 2)
  have result := difference (α := Three) q.spin amplitude phase ω rotates
  have points : (Finset.univ : Finset Three) = {.a, .b, .c} := rfl
  have back_a : q.spin.backward Three.a = Three.c := rfl
  have back_b : q.spin.backward Three.b = Three.a := rfl
  have back_c : q.spin.backward Three.c = Three.b := rfl
  simpa [points, amplitude, phase, back_a, back_b, back_c, add_assoc] using result

example {K : Type*} [Field K] (ω a : K) (closed : ω ^ 3 = 1) (nontrivial : ω ≠ 1) :
    a + a * ω + a * ω ^ 2 = 0 := by
  have h := three_cycle ω a a a closed
  simp only [sub_self, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nontrivial.symm)

example (ω : ℂ) (closed : ω ^ 3 = 1) (nontrivial : ω ≠ 1) :
    (1 - ω) * (1 + 2 * ω + 3 * ω ^ 2) = -3 := by
  have weighted := three_cycle ω 1 2 3 closed
  have unweighted := FTM.SpinCancellation.three_cycle ω closed nontrivial
  linear_combination weighted + unweighted

#print axioms difference
#print axioms three_cycle

end FTM.WeightedSpin
