import WeightedSpin
import Mathlib.Logic.Equiv.Fin.Rotate

namespace FTM.SpinComposition

open scoped BigOperators

def cycle (n : ℕ) : FTM.Spin (Fin n) where
  forward := finRotate n
  backward := (finRotate n).symm
  backward_forward := (finRotate n).symm_apply_apply
  forward_backward := (finRotate n).apply_symm_apply

def digits (m n : ℕ) : Fin (m + 1) × Fin (n + 1) ≃ Fin ((n + 1) * (m + 1)) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

@[simp] theorem digits_value (m n : ℕ) (x : Fin (m + 1) × Fin (n + 1)) :
    (digits m n x).val = x.2.val * (m + 1) + x.1.val := by
  simp [digits, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem rotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last n
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt]
      exact Nat.succ_lt_succ (Fin.val_lt_last h)

def carry_isomorphism (m n : ℕ) :
    FTM.Isomorphism ((cycle (m + 1)).together (cycle (n + 1)) 0)
      (cycle ((n + 1) * (m + 1))) where
  forward := digits m n
  backward := (digits m n).symm
  backward_forward := (digits m n).symm_apply_apply
  forward_backward := (digits m n).apply_symm_apply
  preserves_spin := by
    rintro ⟨i, j⟩
    apply Fin.ext
    change (digits m n (finRotate (m + 1) i,
      if finRotate (m + 1) i = 0 then finRotate (n + 1) j else j)).val =
        (finRotate ((n + 1) * (m + 1)) (digits m n (i, j))).val
    rw [rotate_value, digits_value]
    simp only [digits_value]
    by_cases hi : i = Fin.last m
    · subst i
      simp only [finRotate_last, ite_true, Fin.val_zero, Fin.val_last, add_zero]
      rw [rotate_value]
      by_cases hj : j = Fin.last n
      · subst j
        simp only [Fin.val_last, Nat.mod_self, Nat.zero_mul]
        have h : n * (m + 1) + m + 1 = (n + 1) * (m + 1) := by ring
        rw [h, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hj))]
        have h : j.val * (m + 1) + m + 1 = (j.val + 1) * (m + 1) := by ring
        rw [h, Nat.mod_eq_of_lt]
        exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ (Fin.val_lt_last hj)) (by omega)
    · have hn : finRotate (m + 1) i ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [coe_finRotate_of_ne_last hi] at hv
        simp only [Fin.val_zero] at hv
        omega
      rw [ite_eq_right hn, coe_finRotate_of_ne_last hi, Nat.mod_eq_of_lt]
      · omega
      · have hj := Nat.mul_le_mul_right (m + 1) (Nat.le_of_lt_succ j.isLt)
        have hx := Fin.val_lt_last hi
        have htotal : (n + 1) * (m + 1) = n * (m + 1) + (m + 1) := by ring
        omega

theorem power_rotates {K : Type*} [Monoid K] (n : ℕ) (ω : K)
    (closed : ω ^ n = 1) (i : Fin n) :
    ω ^ ((cycle n).forward i).val = ω * ω ^ i.val := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    change ω ^ (finRotate (n + 1) i).val = ω * ω ^ i.val
    by_cases h : i = Fin.last n
    · subst i
      simp only [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last]
      exact closed.symm.trans (pow_succ' ω n)
    · rw [coe_finRotate_of_ne_last h, pow_succ']

theorem cycle_sum_zero {K : Type*} [Field K] (n : ℕ) (ω : K)
    (closed : ω ^ n = 1) (nontrivial : ω ≠ 1) :
    ∑ i : Fin n, ω ^ i.val = 0 :=
  FTM.SpinCancellation.sum_eq_zero (cycle n) (fun i => ω ^ i.val) ω
    nontrivial (power_rotates n ω closed)

theorem carry_block_cancel {K : Type*} [Field K] (p q : ℕ) (ω : K)
    (amplitude : Fin p → K) (closed : ω ^ (p * q) = 1)
    (upper_moves : ω ^ p ≠ 1) :
    ∑ x : Fin p × Fin q, amplitude x.1 * ω ^ (x.1.val + p * x.2.val) = 0 := by
  have upper_closed : (ω ^ p) ^ q = 1 := by rwa [← pow_mul]
  have upper_sum := cycle_sum_zero q (ω ^ p) upper_closed upper_moves
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [pow_add, pow_mul, ← mul_assoc]
  rw [← Finset.mul_sum, upper_sum, mul_zero]

theorem primitive_digit {p k : ℕ} (hp : Nat.Prime p)
    (i : Fin p) (j : Fin (p ^ (k + 1))) :
    Nat.Coprime (i.val + p * j.val) (p ^ (k + 2)) ↔ i.val ≠ 0 := by
  rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_add_mul_left_left,
    Nat.coprime_comm, hp.coprime_iff_not_dvd,
    Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt i.isLt]

theorem prime_tower_cancel {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) (k : ℕ) (ω : K) (root : IsPrimitiveRoot ω (p ^ (k + 2))) :
    ∑ x : Fin p × Fin (p ^ (k + 1)),
      (if Nat.Coprime (x.1.val + p * x.2.val) (p ^ (k + 2)) then
        ω ^ (x.1.val + p * x.2.val) else 0) = 0 := by
  have size : p ^ (k + 2) = p * p ^ (k + 1) := by rw [pow_succ']
  have upper : IsPrimitiveRoot (ω ^ p) (p ^ (k + 1)) :=
    root.pow (pow_pos hp.pos _) size
  have upper_large : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (by omega)
  have result := carry_block_cancel p (p ^ (k + 1)) ω
    (fun i => if i.val ≠ 0 then (1 : K) else 0)
    (size ▸ root.pow_eq_one) (upper.ne_one upper_large)
  simpa only [ite_mul, one_mul, zero_mul, primitive_digit hp] using result

theorem prime_tower_pull {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) (k : ℕ) (ω : K) (root : IsPrimitiveRoot ω (p ^ (k + 2))) :
    ∑ i : Fin (p ^ (k + 2)),
      (if Nat.Coprime i.val (p ^ (k + 2)) then ω ^ i.val else 0) = 0 := by
  have size : p ^ (k + 1) * p = p ^ (k + 2) := (pow_succ p (k + 1)).symm
  let e : Fin p × Fin (p ^ (k + 1)) ≃ Fin (p ^ (k + 2)) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr size)
  have value (x : Fin p × Fin (p ^ (k + 1))) :
      (e x).val = x.1.val + p * x.2.val := rfl
  rw [← Equiv.sum_comp e]
  simpa only [value] using prime_tower_cancel hp k ω root

def modular_cycle (n : ℕ) : FTM.Spin (ZMod n) where
  forward := fun x => x + 1
  backward := fun x => x - 1
  backward_forward := by intro x; simp
  forward_backward := by intro x; simp

def simultaneous (m n : ℕ) : FTM.Spin (ZMod m × ZMod n) where
  forward := fun x => (x.1 + 1, x.2 + 1)
  backward := fun x => (x.1 - 1, x.2 - 1)
  backward_forward := by intro x; simp
  forward_backward := by intro x; simp

def coprime_isomorphism {m n : ℕ} (h : m.Coprime n) :
    FTM.Isomorphism (modular_cycle (m * n)) (simultaneous m n) where
  forward := ZMod.chineseRemainder h
  backward := (ZMod.chineseRemainder h).symm
  backward_forward := (ZMod.chineseRemainder h).symm_apply_apply
  forward_backward := (ZMod.chineseRemainder h).apply_symm_apply
  preserves_spin := by
    intro x
    change (ZMod.chineseRemainder h) (x + 1) =
      (((ZMod.chineseRemainder h) x).1 + 1, ((ZMod.chineseRemainder h) x).2 + 1)
    rw [map_add, map_one]
    rfl

#print axioms carry_isomorphism
#print axioms carry_block_cancel
#print axioms prime_tower_cancel
#print axioms prime_tower_pull
#print axioms coprime_isomorphism

end FTM.SpinComposition
