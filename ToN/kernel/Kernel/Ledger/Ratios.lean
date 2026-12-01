import Kernel.Tactic

/-! Cancellation rules for multiplicative quantities. Denominators vanish in a
field's total division operation, so each cancellation records the needed unit
hypothesis. Symbolic natural powers retain the sign of the exponent difference. -/

set_option autoImplicit false

namespace Kernel.Ledger
open Lean.Grind

universe u
variable {K : Type u} [Field K] {x y : K}

/-- Both factors of a nonzero transaction are nonzero. -/
@[ton_fold] theorem mul_ne_zero_iff : x * y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun e => h (by rw [e, Semiring.zero_mul]), fun e => h (by rw [e, Semiring.mul_zero])⟩
  · rintro ⟨hx, hy⟩ h
    exact (Field.of_mul_eq_zero h).elim hx hy

@[ton_fold] theorem inv_ne_zero_iff : x⁻¹ ≠ 0 ↔ x ≠ 0 :=
  not_congr Field.inv_eq_zero_iff

@[ton_fold] theorem div_ne_zero_iff : x / y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  rw [Field.div_eq_mul_inv, mul_ne_zero_iff, inv_ne_zero_iff]

@[ton_law] theorem pow_ne_zero (hx : x ≠ 0) (n : Nat) : x ^ n ≠ 0 :=
  fun h => hx (Field.of_pow_eq_zero x n h)

@[ton_fold] theorem pow_ne_zero_iff {n : Nat} (hn : 0 < n) : x ^ n ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h e
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n => exact h (by rw [Semiring.pow_succ, e, Semiring.mul_zero])
  · exact fun hx => pow_ne_zero hx n

@[ton_law] theorem zpow_ne_zero (hx : x ≠ 0) (n : Int) : x ^ n ≠ 0 := by
  match n with
  | (k : Nat) => simpa only [Field.zpow_natCast] using pow_ne_zero hx k
  | -(k + 1 : Nat) =>
    rw [Field.zpow_neg, inv_ne_zero_iff, Field.zpow_natCast]
    exact pow_ne_zero hx (k + 1)

@[ton_fold] theorem zpow_ne_zero_iff {n : Int} (hn : n ≠ 0) : x ^ n ≠ 0 ↔ x ≠ 0 := by
  match n with
  | (k : Nat) => rw [Field.zpow_natCast, pow_ne_zero_iff (by omega : 0 < k)]
  | -(k + 1 : Nat) =>
    rw [Field.zpow_neg, inv_ne_zero_iff, Field.zpow_natCast, pow_ne_zero_iff (Nat.succ_pos k)]

@[ton_fold] theorem ratio_self (hx : x ≠ 0) : x / x = 1 := by
  rw [Field.div_eq_mul_inv, Field.mul_inv_cancel hx]

@[ton_fold] theorem ratio_unit (x : K) : x / 1 = x := by
  rw [Field.div_eq_mul_inv, Field.inv_one, Semiring.mul_one]

/-- Flipping a fraction preserves total division, even when either side is zero. -/
@[ton_fold] theorem ratio_reciprocal (x y : K) : 1 / (x / y) = y / x := by
  rw [Field.div_div_right, Semiring.one_mul]

@[ton_fold] theorem product_div_cancel (x : K) (hy : y ≠ 0) : x * y / y = x := by
  rw [← Field.div_mul, Field.div_mul_cancel hy]

@[ton_fold] theorem div_pow (x y : K) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero => simp only [Semiring.pow_zero, ratio_unit]
  | succ n ih =>
    rw [Semiring.pow_succ, ih, Semiring.pow_succ, Semiring.pow_succ]
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind only

/-- The numerator covers the denominator's entire exponent. -/
@[ton_fold] theorem pow_div_pow_of_le (hx : x ≠ 0) {m n : Nat} (hle : n ≤ m) :
    x ^ m / x ^ n = x ^ (m - n) := by
  calc
    x ^ m / x ^ n = x ^ ((m - n) + n) / x ^ n := by rw [Nat.sub_add_cancel hle]
    _ = x ^ (m - n) := by rw [Semiring.pow_add, product_div_cancel _ (pow_ne_zero hx n)]

/-- A deficit in the numerator leaves a reciprocal power. -/
@[ton_fold] theorem pow_div_pow_of_lt (hx : x ≠ 0) {m n : Nat} (hlt : m < n) :
    x ^ m / x ^ n = 1 / x ^ (n - m) := by
  rw [← ratio_reciprocal (x ^ n) (x ^ m), pow_div_pow_of_le hx (Nat.le_of_lt hlt)]

/-- Signed exponents telescope without an order comparison. -/
@[ton_fold] theorem zpow_div_zpow (hx : x ≠ 0) (m n : Int) :
    x ^ m / x ^ n = x ^ (m - n) := by
  rw [Int.sub_eq_add_neg, Field.zpow_add hx, Field.zpow_neg, Field.div_eq_mul_inv]

@[ton_law] theorem pow_div_pow_eq_zpow_sub (hx : x ≠ 0) (m n : Nat) :
    x ^ m / x ^ n = x ^ ((m : Int) - (n : Int)) := by
  rw [← Field.zpow_natCast x m, ← Field.zpow_natCast x n, zpow_div_zpow hx]

attribute [ton_fold] Field.div_mul_cancel Field.div_div_left

end Kernel.Ledger
