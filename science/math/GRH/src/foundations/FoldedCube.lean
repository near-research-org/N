import FoldedSpin
import CommutativeMonoids
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace FTM.FoldedCube

open FTM.CommutativeMonoids ArithmeticFunction
open scoped BigOperators

abbrev Lower := {d : ℕ // d ∣ 330 ∧ d ^ 2 < 330}

def native := p.together (p.together p)

theorem lower_cases (d : ℕ) (hd : d ∣ 330 ∧ d ^ 2 < 330) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 11 ∨ d = 15 := by
  have hb : d ≤ 18 := by nlinarith [hd.2]
  interval_cases d <;> norm_num at *

def label : native.Carrier → Lower
  | (.a, (.a, .a)) => ⟨1, by decide⟩
  | (.b, (.a, .a)) => ⟨2, by decide⟩
  | (.a, (.b, .a)) => ⟨6, by decide⟩
  | (.b, (.b, .a)) => ⟨3, by decide⟩
  | (.a, (.a, .b)) => ⟨15, by decide⟩
  | (.b, (.a, .b)) => ⟨11, by decide⟩
  | (.a, (.b, .b)) => ⟨10, by decide⟩
  | (.b, (.b, .b)) => ⟨5, by decide⟩

def unlabel (x : Lower) : native.Carrier :=
  match x.val with
  | 1 => (.a, (.a, .a))
  | 2 => (.b, (.a, .a))
  | 6 => (.a, (.b, .a))
  | 3 => (.b, (.b, .a))
  | 15 => (.a, (.a, .b))
  | 11 => (.b, (.a, .b))
  | 10 => (.a, (.b, .b))
  | _ => (.b, (.b, .b))

def labels : native.Carrier ≃ Lower where
  toFun := label
  invFun := unlabel
  left_inv := by
    intro (x, y, z)
    cases x <;> cases y <;> cases z <;> rfl
  right_inv := by
    rintro ⟨d, hd⟩
    apply Subtype.ext
    rcases lower_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def spin : FTM.Spin Lower where
  forward x := labels (native.spin.forward (labels.symm x))
  backward x := labels (native.spin.backward (labels.symm x))
  backward_forward := by intro x; simp [native.spin.backward_forward]
  forward_backward := by intro x; simp [native.spin.forward_backward]

def isomorphism : FTM.Isomorphism native.spin spin where
  forward := labels
  backward := labels.symm
  backward_forward := labels.symm_apply_apply
  forward_backward := labels.apply_symm_apply
  preserves_spin := by intro x; simp [spin]

theorem generated : FTM.Theorems spin :=
  FTM.Theorems.isomorphism isomorphism native.generated

def toggle (q d : ℕ) : ℕ := if q ∣ d then d / q else q * d

def fold (d : ℕ) : ℕ := if d ^ 2 < 330 then d else 330 / d

def edgePrime (x : Lower) : ℕ :=
  match unlabel x with
  | (.a, _) => 2
  | (.b, (.a, _)) => 3
  | (.b, (.b, _)) => 5

theorem forward_is_folded_toggle (x : Lower) :
    (spin.forward x).val = fold (toggle (edgePrime x) x.val) := by
  obtain ⟨⟨i, j, k⟩, rfl⟩ := labels.surjective x
  simp only [spin]
  cases i <;> cases j <;> cases k <;> rfl

private theorem moebius_six : moebius 6 = 1 := by
  change moebius (2 * 3) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 3),
    moebius_apply_prime (by decide : Nat.Prime 2),
    moebius_apply_prime (by decide : Nat.Prime 3)]
  norm_num

private theorem moebius_ten : moebius 10 = 1 := by
  change moebius (2 * 5) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 5),
    moebius_apply_prime (by decide : Nat.Prime 2),
    moebius_apply_prime (by decide : Nat.Prime 5)]
  norm_num

private theorem moebius_fifteen : moebius 15 = 1 := by
  change moebius (3 * 5) = 1
  rw [isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 3 5),
    moebius_apply_prime (by decide : Nat.Prime 3),
    moebius_apply_prime (by decide : Nat.Prime 5)]
  norm_num

theorem moebius_reverses (x : Lower) : moebius (spin.forward x).val = -moebius x.val := by
  obtain ⟨⟨i, j, k⟩, rfl⟩ := labels.surjective x
  simp only [spin]
  cases i <;> cases j <;> cases k
  all_goals first
    | change moebius 2 = -moebius 1
    | change moebius 11 = -moebius 15
    | change moebius 3 = -moebius 6
    | change moebius 5 = -moebius 10
    | change moebius 6 = -moebius 2
    | change moebius 10 = -moebius 11
    | change moebius 15 = -moebius 3
    | change moebius 1 = -moebius 5
  all_goals
    norm_num [moebius_apply_prime (by decide : Nat.Prime 2),
      moebius_apply_prime (by decide : Nat.Prime 3),
      moebius_apply_prime (by decide : Nat.Prime 5),
      moebius_apply_prime (by decide : Nat.Prime 11),
      moebius_six, moebius_ten, moebius_fifteen]

private noncomputable instance : Fintype Two := by
  classical
  exact ⟨{.a, .b}, by intro x; cases x <;> simp⟩

noncomputable instance : Fintype Lower := Fintype.ofEquiv (Two × (Two × Two)) labels

theorem sum_moebius_zero : ∑ x : Lower, moebius x.val = 0 := by
  have h : ∑ x : Lower, (moebius x.val : ℚ) = 0 := by
    apply FTM.SpinCancellation.sum_eq_zero spin (fun x => (moebius x.val : ℚ)) (-1) (by norm_num)
    intro x
    rw [moebius_reverses]
    simp
  exact_mod_cast h

#print axioms generated
#print axioms forward_is_folded_toggle
#print axioms moebius_reverses
#print axioms sum_moebius_zero

end FTM.FoldedCube
