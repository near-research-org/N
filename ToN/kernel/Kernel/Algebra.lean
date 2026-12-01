/-
  ToN/kernel/Kernel/Algebra.lean — Core Kernel Module 2:
                                   Unified Rational, Action, Quaternion (`ℍ`), Dual Quaternion (`SE(3)`),
                                   Split-Biquaternion (`ℍ[η]/(η² - 1)`), and Biquaternion (`ℂ ⊗ ℍ`, 3+1D Minkowski) Algebra

  Zero imports, zero proof placeholders, zero custom axioms, zero external libraries (Lean 4.34.1 core).
-/

set_option autoImplicit false

namespace Kernel

open Lean.Grind Std
universe u

/-- An ordered field of characteristic zero for scalar laws and certificates. -/
class Scalar (F : Type u) extends Field F, LE F, LT F, IsLinearOrder F, LawfulOrderLT F,
    OrderedRing F, IsCharP F 0 where
  [decideLE : DecidableLE F]

/-- Keep rational arithmetic as the default when a scalar expression supplies no carrier. -/
@[default_instance 110] instance : Scalar Rat where
  toField := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  toIsLinearOrder := inferInstance
  toLawfulOrderLT := inferInstance
  toOrderedRing := inferInstance
  toIsCharP := inferInstance

instance {F : Type u} [s : Scalar F] (a b : F) : Decidable (a ≤ b) := s.decideLE a b

end Kernel

namespace Kernel.Algebra

universe u

-- =====================================================================
-- 1. CORE RATIONAL ORDER, ABSOLUTE VALUE, DYADIC SHRINKING & POWERS
-- =====================================================================

/-- Rational absolute value. -/
def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem ratAbs_le_iff (x r : Rat) :
    ratAbs x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold ratAbs
  split <;> grind

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs
  split <;> grind

/-- Exact powers `1 / 2^n` over `Rat`. -/
def pow2Inv (n : Nat) : Rat :=
  Rat.mk' 1 (2 ^ n) (Nat.ne_of_gt Nat.one_le_two_pow) (Nat.coprime_one_left _)

theorem pow2Inv_zero : pow2Inv 0 = 1 := rfl

theorem pow2Inv_succ (n : Nat) : pow2Inv (n + 1) = pow2Inv n / 2 := by
  have h2mul : (2 : Rat) * Rat.mk' 1 2 (by decide) (by decide) = 1 := by
    apply Rat.ext <;> simp [Rat.mul_def, Rat.normalize]
  have hhalf : (2 : Rat)⁻¹ = Rat.mk' 1 2 (by decide) (by decide) := by
    grind
  rw [Rat.div_def, hhalf]
  apply Rat.ext
  · simp [pow2Inv, Rat.mul_def, Rat.normalize]
  · simp [pow2Inv, Rat.mul_def, Rat.normalize, Nat.pow_succ]

theorem pow2Inv_pos (n : Nat) : (0 : Rat) < pow2Inv n := by
  induction n with
  | zero => rw [pow2Inv_zero]; grind
  | succ n ih => rw [pow2Inv_succ]; grind

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      omega

/-- Archimedean shrinking of dyadic intervals: for every `ε > 0`, `1 / 2^n ≤ ε`
    for some `n` (specifically `n = ε.den`). -/
theorem exists_pow2Inv_le (ε : Rat) (hε : 0 < ε) :
    ∃ n : Nat, pow2Inv n ≤ ε := by
  refine ⟨ε.den, ?_⟩
  have h0 := (Rat.lt_iff 0 ε).mp hε
  change (0 : Int) * (ε.den : Int) < ε.num * (1 : Int) at h0
  have hden_lt : ε.den < 2 ^ ε.den := nat_lt_two_pow ε.den
  rw [Rat.le_iff]
  change (1 : Int) * (ε.den : Int) ≤ ε.num * ((2 ^ ε.den : Nat) : Int)
  have hnum1 : (1 : Int) ≤ ε.num := by omega
  have hpow_nonneg : (0 : Int) ≤ ((2 ^ ε.den : Nat) : Int) := by omega
  have hmul : (1 : Int) * ((2 ^ ε.den : Nat) : Int) ≤ ε.num * ((2 ^ ε.den : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hnum1 hpow_nonneg
  omega

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have hcinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  constructor
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c)
    rw [Rat.div_def] at hmul
    have hne : c ≠ 0 := by grind
    have hcancel : a * c⁻¹ * c = a := by grind
    rwa [hcancel] at hmul
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c⁻¹)
    rw [Rat.div_def]
    have hne : c ≠ 0 := by grind
    have hcancel : b * c * c⁻¹ = b := by grind
    rwa [hcancel] at hmul

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hcinv : (0 : Rat) < c⁻¹ := Rat.inv_pos.mpr hc
  constructor
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c)
    rw [Rat.div_def] at hmul
    have hne : c ≠ 0 := by grind
    have hcancel : b * c⁻¹ * c = b := by grind
    rwa [hcancel] at hmul
  · intro h
    have hmul := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c⁻¹)
    rw [Rat.div_def]
    have hne : c ≠ 0 := by grind
    have hcancel : a * c * c⁻¹ = a := by grind
    rwa [hcancel] at hmul

theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) :
    a / c < b ↔ a < b * c := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hle
    have h1 : b * c ≤ a := by grind
    have h2 : b ≤ a / c := (rat_le_div_iff hc).mpr h1
    grind
  · intro h
    apply Decidable.byContradiction
    intro hle
    have h1 : b ≤ a / c := by grind
    have h2 : b * c ≤ a := (rat_le_div_iff hc).mp h1
    grind

theorem rat_sq_nonneg (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hneg hneg
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (by have := Rat.inv_pos.mpr hb; grind)

theorem rat_div_le_div_of_le_left {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right hab (by have := Rat.inv_pos.mpr hc; grind)

theorem rat_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  rw [Rat.div_def, Rat.div_def]
  have hba : (0 : Rat) < a * b := Rat.mul_pos ha hb
  have hmul' := Rat.mul_le_mul_of_nonneg_right hab (by have := Rat.inv_pos.mpr hba; grind : 0 ≤ (a * b)⁻¹)
  have ha0 : a ≠ 0 := by grind
  have hb0 : b ≠ 0 := by grind
  have hl : a * (a * b)⁻¹ = 1 * b⁻¹ := by grind
  have hr : b * (a * b)⁻¹ = 1 * a⁻¹ := by grind
  grind

theorem rat_eq_num_div_den (r : Rat) : r = (r.num : Rat) / (r.den : Rat) := by
  have h : r = Rat.divInt r.num r.den := by
    cases r with
    | mk' num den den_nz reduced =>
        simp [Rat.divInt, mkRat, Rat.normalize, den_nz, reduced]
  conv => lhs; rw [h, Rat.divInt_eq_div]
  rfl

theorem rat_one_div_mul_one_div {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((1 : Rat) / a) * ((1 : Rat) / b) = 1 / (a * b) := by
  have hab : a * b ≠ 0 := by grind
  have hprod : (((1 : Rat) / a) * ((1 : Rat) / b)) * (a * b) = 1 := by grind
  have hprod2 : ((1 : Rat) / (a * b)) * (a * b) = 1 := by grind
  have hdiff : (((1 : Rat) / a) * ((1 : Rat) / b) - 1 / (a * b)) * (a * b) = 0 := by grind
  grind

theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

theorem ratAbs_mul (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  unfold ratAbs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp only [hx, hy, hxy, ite_true]
  · have hny : 0 ≤ -y := by grind
    have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg hx hny; grind
    by_cases h0 : 0 ≤ x * y
    · simp only [hx, hy, h0, ite_true, ite_false]; grind
    · simp only [hx, hy, h0, ite_true, ite_false]; grind
  · have hnx : 0 ≤ -x := by grind
    have hxy : x * y ≤ 0 := by have := Rat.mul_nonneg hnx hy; grind
    by_cases h0 : 0 ≤ x * y
    · simp only [hx, hy, h0, ite_true, ite_false]; grind
    · simp only [hx, hy, h0, ite_true, ite_false]; grind
  · have hnx : 0 ≤ -x := by grind
    have hny : 0 ≤ -y := by grind
    have hxy : 0 ≤ x * y := by have := Rat.mul_nonneg hnx hny; grind
    simp only [hx, hy, hxy, ite_true, ite_false]
    grind

theorem ratAbs_tri (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs
  split <;> split <;> split <;> grind

theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  unfold ratAbs
  split <;> split <;> grind

theorem ratAbs_sub_comm (x y : Rat) : ratAbs (x - y) = ratAbs (y - x) := by
  have h : x - y = -(y - x) := by grind
  rw [h, ratAbs_neg]

theorem ratAbs_div_pos {a b : Rat} (hb : 0 < b) :
    ratAbs (a / b) = ratAbs a / b := by
  have hb_abs : ratAbs b = b := by unfold ratAbs; split <;> grind
  have hne : b ≠ 0 := by grind
  have hmul : ratAbs (a / b) * b = ratAbs a := by
    have h1 : ratAbs (a / b) * b = ratAbs (a / b) * ratAbs b := by rw [hb_abs]
    rw [h1, ← ratAbs_mul]
    have h2 : a / b * b = a := by grind
    rw [h2]
  grind

theorem ratAbs_le_of_sq_le {x B : Rat} (hB : 0 ≤ B) (hsq : x * x ≤ B * B) :
    ratAbs x ≤ B := by
  apply Decidable.byContradiction
  intro hgt
  have hlt : B < ratAbs x := by grind
  have h1 : B * B ≤ B * ratAbs x := Rat.mul_le_mul_of_nonneg_left (by grind) hB
  have h2 : B * ratAbs x < ratAbs x * ratAbs x :=
    Rat.mul_lt_mul_of_pos_right hlt (by grind)
  have h3 : ratAbs x * ratAbs x = x * x := by unfold ratAbs; split <;> grind
  grind

theorem pow2Inv_mul_two_pow (m : Nat) :
    pow2Inv m * ((2 ^ m : Nat) : Rat) = 1 := by
  induction m with
  | zero => rw [pow2Inv_zero]; simp
  | succ k ih =>
      rw [pow2Inv_succ, Nat.pow_succ, Rat.natCast_mul]
      grind

/-- Archimedean ceiling for `Rat`: for every `C ≥ 0` and `ε > 0`, `∃ N₀ ≥ 1` with `C / N₀ ≤ ε`. -/
theorem exists_nat_div_le (C ε : Rat) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : Nat, 1 ≤ N₀ ∧ ∀ N : Nat, N₀ ≤ N → C / (N : Rat) ≤ ε := by
  have hC1 : (0 : Rat) < C + 1 := by grind
  have hratio : (0 : Rat) < ε / (C + 1) := rat_div_pos hε hC1
  rcases exists_pow2Inv_le (ε / (C + 1)) hratio with ⟨m, hm⟩
  refine ⟨2 ^ m, Nat.one_le_two_pow, fun N hN => ?_⟩
  have h2m_nat_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (Nat.ne_of_gt Nat.one_le_two_pow)
  have h2m_pos : (0 : Rat) < ((2 ^ m : Nat) : Rat) := Rat.natCast_pos.mpr h2m_nat_pos
  have hN_ge : ((2 ^ m : Nat) : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr hN
  have hN_pos : (0 : Rat) < (N : Rat) := by grind
  rw [rat_div_le_iff hN_pos]
  have hmul1 : (C + 1) * pow2Inv m ≤ (C + 1) * (ε / (C + 1)) :=
    Rat.mul_le_mul_of_nonneg_left hm (by grind)
  have hcancel : (C + 1) * (ε / (C + 1)) = ε := by
    rw [Rat.div_def]; grind
  rw [hcancel] at hmul1
  have hmul2 : ((C + 1) * pow2Inv m) * ((2 ^ m : Nat) : Rat) ≤ ε * ((2 ^ m : Nat) : Rat) :=
    Rat.mul_le_mul_of_nonneg_right hmul1 (by grind)
  have hsimp : ((C + 1) * pow2Inv m) * ((2 ^ m : Nat) : Rat) = C + 1 := by
    have hp := pow2Inv_mul_two_pow m
    grind
  rw [hsimp] at hmul2
  have hmul3 : ε * ((2 ^ m : Nat) : Rat) ≤ ε * (N : Rat) :=
    Rat.mul_le_mul_of_nonneg_left hN_ge (by grind)
  grind

theorem exists_nat_ge_rat (r : Rat) : ∃ B : Nat, r ≤ (B : Rat) := by
  by_cases hr : r ≤ 0
  · exact ⟨0, by grind⟩
  · refine ⟨r.num.natAbs, ?_⟩
    have hpos : 0 < r := by grind
    have hnum_pos : 0 < r.num := by
      have heq := rat_eq_num_div_den r
      have hd : (0 : Rat) < (r.den : Rat) := Rat.natCast_pos.mpr (Nat.pos_of_ne_zero r.den_nz)
      have h1 : (0 : Rat) < (r.num : Rat) / (r.den : Rat) := by rw [← heq]; exact hpos
      have h2 : (0 : Rat) < (r.num : Rat) := by
        apply Decidable.byContradiction
        intro hle
        have := rat_div_le_div_of_le_left (by grind : (r.num : Rat) ≤ 0) hd
        grind
      apply Decidable.byContradiction
      intro hle
      have h0 : r.num ≤ 0 := by omega
      have := Rat.intCast_le_intCast.mpr h0
      grind
    have hcast : ((r.num.natAbs : Nat) : Rat) = (r.num : Rat) := by
      have hna : (r.num.natAbs : Int) = r.num := Int.natAbs_of_nonneg (by omega)
      exact congrArg (fun z : Int => (z : Rat)) hna
    rw [hcast]
    conv => lhs; rw [rat_eq_num_div_den r]
    have hd_ge1 : (1 : Rat) ≤ (r.den : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero r.den_nz)
    have hd_pos : (0 : Rat) < (r.den : Rat) := by grind
    have hrn_nn : (0 : Rat) ≤ (r.num : Rat) := by
      have : ((0 : Int) : Rat) ≤ (r.num : Rat) := Rat.intCast_le_intCast.mpr (by omega)
      grind
    exact (rat_div_le_iff hd_pos).mpr (by
      have := Rat.mul_le_mul_of_nonneg_left hd_ge1 hrn_nn; grind)


/-- Exact integer powers `x^n` over `Rat`. -/
def ratPow (x : Rat) : Nat → Rat
  | 0     => 1
  | n + 1 => ratPow x n * x

theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl
theorem ratPow_succ (x : Rat) (n : Nat) : ratPow x (n + 1) = ratPow x n * x := rfl

theorem ratPow_one (x : Rat) : ratPow x 1 = x := by
  simp only [ratPow]; grind

theorem ratPow_one_left (n : Nat) : ratPow (1 : Rat) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ratPow_succ, ih]; grind

theorem ratPow_zero_left {n : Nat} (hn : 0 < n) : ratPow (0 : Rat) n = 0 := by
  cases n with
  | zero => omega
  | succ k => rw [ratPow_succ]; grind

theorem ratPow_add (x : Rat) (m n : Nat) :
    ratPow x (m + n) = ratPow x m * ratPow x n := by
  induction n with
  | zero => simp only [Nat.add_zero, ratPow]; grind
  | succ n ih =>
      rw [← Nat.add_assoc, ratPow_succ, ih, ratPow_succ]
      grind

theorem ratPow_mul_exp (x : Rat) (m n : Nat) :
    ratPow x (m * n) = ratPow (ratPow x m) n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih =>
      rw [Nat.mul_succ, ratPow_add, ih, ratPow_succ]

theorem ratPow_mul_base (x y : Rat) (n : Nat) :
    ratPow (x * y) n = ratPow x n * ratPow y n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih => simp only [ratPow, ih]; grind

theorem ratPow_neg (x : Rat) (n : Nat) :
    ratPow (-x) n = (if n % 2 = 0 then (1 : Rat) else -1) * ratPow x n := by
  induction n with
  | zero => simp [ratPow]
  | succ n ih =>
      rw [ratPow_succ, ih, ratPow_succ]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [h, h1, ite_true, ite_false]; grind
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp only [h, h1, ite_true, ite_false]; grind

theorem ratPow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ ratPow x n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih => exact Rat.mul_nonneg ih hx

theorem ratPow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < ratPow x n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih => exact Rat.mul_pos ih hx

theorem ratPow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    ratPow x n ≤ ratPow y n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih =>
      exact rat_mul_le_mul (ratPow_nonneg hx n) hx ih hxy

theorem ratPow_natCast (a n : Nat) : ratPow (a : Rat) n = ((a ^ n : Nat) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [ratPow_succ, ih, Nat.pow_succ, Rat.natCast_mul]

theorem ratPow_inv_one {x : Rat} (hx : x ≠ 0) (n : Nat) :
    ratPow ((1 : Rat) / x) n = 1 / ratPow x n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih =>
      have hxn : ratPow x n ≠ 0 := by
        clear ih
        induction n with
        | zero => simp [ratPow]
        | succ k ihk => rw [ratPow_succ]; grind
      rw [ratPow_succ, ih, ratPow_succ]
      exact rat_one_div_mul_one_div hxn hx

theorem ratAbs_pow (x : Rat) (n : Nat) : ratAbs (ratPow x n) = ratPow (ratAbs x) n := by
  induction n with
  | zero => unfold ratPow ratAbs; split <;> grind
  | succ n ih => rw [ratPow_succ, ratAbs_mul, ih, ratPow_succ]

theorem ratAbs_pow_sub_pow_le {x y B : Rat}
    (hx : ratAbs x ≤ B) (hy : ratAbs y ≤ B) (k : Nat) :
    ratAbs (ratPow x (k + 1) - ratPow y (k + 1)) ≤
      ratAbs (x - y) * (((k + 1 : Nat) : Rat) * ratPow B k) := by
  induction k with
  | zero =>
      simp only [ratPow]
      grind
  | succ k ih =>
      have hdecomp :
          ratPow x (k + 2) - ratPow y (k + 2) =
          (ratPow x (k + 1) - ratPow y (k + 1)) * x + ratPow y (k + 1) * (x - y) := by
        have hx2 : ratPow x (k + 2) = ratPow x (k + 1) * x := rfl
        have hy2 : ratPow y (k + 2) = ratPow y (k + 1) * y := rfl
        rw [hx2, hy2]; grind
      rw [hdecomp]
      have htri := ratAbs_tri ((ratPow x (k + 1) - ratPow y (k + 1)) * x) (ratPow y (k + 1) * (x - y))
      rw [ratAbs_mul, ratAbs_mul, ratAbs_pow] at htri
      have h1 : ratAbs (ratPow x (k + 1) - ratPow y (k + 1)) * ratAbs x ≤
          (ratAbs (x - y) * (((k + 1 : Nat) : Rat) * ratPow B k)) * B :=
        rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg x) ih hx
      have h2 : ratPow (ratAbs y) (k + 1) * ratAbs (x - y) ≤ ratPow B (k + 1) * ratAbs (x - y) :=
        Rat.mul_le_mul_of_nonneg_right (ratPow_mono (ratAbs_nonneg y) hy (k + 1)) (ratAbs_nonneg _)
      have hcast : ((k + 1 + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      have hpowB : ratPow B (k + 1) = ratPow B k * B := rfl
      rw [hpowB] at h2 ⊢
      rw [hcast]
      grind

theorem bernoulli_ineq {y : Rat} (hy : -1 ≤ y) (n : Nat) :
    1 + (n : Rat) * y ≤ ratPow (1 + y) n := by
  induction n with
  | zero => simp only [ratPow]; grind
  | succ n ih =>
      rw [ratPow_succ]
      have h1y : 0 ≤ 1 + y := by grind
      have hmul := Rat.mul_le_mul_of_nonneg_right ih h1y
      have hsq : 0 ≤ (n : Rat) * (y * y) := Rat.mul_nonneg Rat.natCast_nonneg (rat_sq_nonneg y)
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      rw [hcast]
      grind


theorem archimedean_nat : ∀ r : Rat, ∃ n : Nat, r < (n : Rat) := by
  intro r
  rcases exists_nat_ge_rat r with ⟨B, hB⟩
  refine ⟨B + 1, ?_⟩
  have hcast : ((B + 1 : Nat) : Rat) = (B : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  rw [hcast]
  grind

/-- **Archimedean Inward Reach:**
    For every positive tolerance `ε > 0`, some unit fraction `1 / (n + 1)` falls strictly below `ε`. -/
theorem archimedean_inv :
    ∀ ε : Rat, 0 < ε → ∃ n : Nat, (1 : Rat) / ((n + 1 : Nat) : Rat) < ε := by
  intro ε hε
  rcases archimedean_nat (1 / ε) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hn1_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos n)
  have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
    rw [Rat.natCast_add]; rfl
  have hlt1 : 1 / ε < ((n + 1 : Nat) : Rat) := by rw [hcast]; grind
  have hmul : (1 : Rat) < ((n + 1 : Nat) : Rat) * ε := (rat_div_lt_iff hε).mp hlt1
  exact (rat_div_lt_iff hn1_pos).mpr (by grind)

/-- **Reciprocal Flips Outward `[1, ∞)` Into Inward `(0, 1]`:** -/
theorem recip_outward_to_inward {x : Rat} (hx : 1 ≤ x) :
    (0 : Rat) < (1 : Rat) / x ∧ (1 : Rat) / x ≤ 1 := by
  have hx_pos : (0 : Rat) < x := by grind
  exact ⟨rat_div_pos (by grind) hx_pos, (rat_div_le_iff hx_pos).mpr (by grind)⟩

/-- Dual direction: reciprocal flips inward `(0, 1]` right back into outward `[1, ∞)`. -/
theorem recip_inward_to_outward {x : Rat} (hpos : 0 < x) (hle : x ≤ 1) :
    (1 : Rat) ≤ (1 : Rat) / x :=
  (rat_le_div_iff hpos).mpr (by grind)

/-- **Reciprocal Strictly Reverses Order:**
    Stepping further outward (`x < y`) is strictly zooming further inward (`1/y < 1/x`). -/
theorem recip_strict_anti {x y : Rat} (hx : 0 < x) (hxy : x < y) :
    (1 : Rat) / y < (1 : Rat) / x := by
  have hy : (0 : Rat) < y := by grind
  have hx0 : x ≠ 0 := by grind
  have h1 : (0 : Rat) < (1 : Rat) / x := rat_div_pos (by grind) hx
  have hmul : ((1 : Rat) / x) * x < ((1 : Rat) / x) * y := Rat.mul_lt_mul_of_pos_left hxy h1
  have hcancel : ((1 : Rat) / x) * x = 1 := by grind
  rw [hcancel] at hmul
  exact (rat_div_lt_iff hy).mpr (by grind)

/-- **Exact Reciprocal Involution:** -/
theorem recip_involution {x : Rat} (hx : x ≠ 0) :
    (1 : Rat) / ((1 : Rat) / x) = x := by
  have _ := hx
  grind


-- =====================================================================
-- 2. COMPOSABLE ACTIONS & ITERATION
-- =====================================================================

/-- An action (transformation / endomorphism) on state space `α`. -/
abbrev Action (α : Type u) : Type u := α → α

/-- The neutral (do-nothing) action. -/
def actId {α : Type u} : Action α := fun x => x

/-- Action composition: apply `g`, then apply `f` (`(f ∘ g)(x) = f(g(x))`). -/
def actComp {α : Type u} (f g : Action α) : Action α := fun x => f (g x)

/-- Action composition is ALWAYS associative (zero axioms, definitional `rfl`). -/
theorem actComp_assoc {α : Type u} (f g h : Action α) :
    actComp (actComp f g) h = actComp f (actComp g h) := rfl

theorem actComp_id_left {α : Type u} (f : Action α) :
    actComp actId f = f := rfl

theorem actComp_id_right {α : Type u} (f : Action α) :
    actComp f actId = f := rfl

/-- Discrete counting natively inside actions: repeat action `f` exactly `n` times. -/
def iterAction {α : Type u} : Nat → Action α → Action α
  | 0,     _ => actId
  | n + 1, f => actComp f (iterAction n f)

theorem iterAction_zero {α : Type u} (f : Action α) :
    iterAction 0 f = actId := rfl

theorem iterAction_one {α : Type u} (f : Action α) :
    iterAction 1 f = f := rfl

theorem iterAction_succ_right {α : Type u} (n : Nat) (f : Action α) :
    iterAction (n + 1) f = actComp (iterAction n f) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change actComp f (iterAction (n + 1) f) = actComp (actComp f (iterAction n f)) f
      rw [ih, actComp_assoc]

/-- **Counting Addition = Action Composition:**
    Repeating `f` `(m + n)` times is identically composing `f^m` after `f^n`. -/
theorem iterAction_add {α : Type u} (m n : Nat) (f : Action α) :
    iterAction (m + n) f = actComp (iterAction m f) (iterAction n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change iterAction ((m + n) + 1) f = actComp (iterAction m f) (iterAction (n + 1) f)
      rw [iterAction_succ_right (m + n) f, iterAction_succ_right n f, ih, actComp_assoc]

/-- **Counting Multiplication = Nested Action Iteration:**
    Repeating `f` `(m * n)` times is identically repeating `(f^n)` exactly `m` times. -/
theorem iterAction_mul {α : Type u} (m n : Nat) (f : Action α) :
    iterAction (m * n) f = iterAction m (iterAction n f) := by
  induction m with
  | zero =>
      rw [Nat.zero_mul]
      rfl
  | succ m ih =>
      rw [Nat.succ_mul, iterAction_add, ih, iterAction_succ_right]


-- =====================================================================
-- 3. QUATERNIONS (`QuatQ`), 3D CROSS PRODUCT, LAGRANGE IDENTITY & `S³ → SO(3)`
-- =====================================================================

/-- A quaternion over `Rat` (exact rational coordinates). -/
@[ext]
structure QuatQ where
  w : Rat
  x : Rat
  y : Rat
  z : Rat

def qZero : QuatQ := ⟨0, 0, 0, 0⟩
def qOne  : QuatQ := ⟨1, 0, 0, 0⟩
def qNegOne : QuatQ := ⟨-1, 0, 0, 0⟩
def qI    : QuatQ := ⟨0, 1, 0, 0⟩

def qAdd (a b : QuatQ) : QuatQ :=
  ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

def qNeg (a : QuatQ) : QuatQ :=
  ⟨-a.w, -a.x, -a.y, -a.z⟩

def qConj (a : QuatQ) : QuatQ :=
  ⟨a.w, -a.x, -a.y, -a.z⟩

/-- Pure imaginary (3D turning / torque / cross) part of a quaternion. -/
def qIm (a : QuatQ) : QuatQ :=
  ⟨0, a.x, a.y, a.z⟩

/-- Full Hamilton quaternion product: carries BOTH projection (real part)
    and turning/cross torque (imaginary part) in a single operation. -/
def qMul (a b : QuatQ) : QuatQ :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

/-- Relational quaternion product `a · b̄`:
    its real part `(qRel a b).w` is the projection `⟨a, b⟩ = cos θ`,
    and its imaginary part `qIm (qRel a b)` is the 3D rotation/torque axis (`sin θ`). -/
def qRel (a b : QuatQ) : QuatQ := qMul a (qConj b)

def qDot (a b : QuatQ) : Rat :=
  a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z

def qNorm2 (a : QuatQ) : Rat := qDot a a

/-- Unit spin on the 3-sphere `S³` (`‖q‖² = 1`). -/
abbrev UnitSpinQ := { q : QuatQ // qNorm2 q = 1 }

/-- Antipodal negation `q ↦ -q` on the unit 3-sphere `S³`. -/
def unitSpinNeg (u : UnitSpinQ) : UnitSpinQ :=
  ⟨qNeg u.val, by
    have hu := u.property
    simp only [qNorm2, qDot, qNeg] at hu ⊢
    grind⟩

/-- Unit quaternion multiplication preserves the unit 3-sphere `S³`. -/
theorem qNorm2_mul (a b : QuatQ) : qNorm2 (qMul a b) = qNorm2 a * qNorm2 b := by
  simp only [qNorm2, qDot, qMul]
  grind

/-- The real part of the relational quaternion product `a · b̄` IS the dot projection `⟨a, b⟩`. -/
theorem qRel_w_eq_dot (a b : QuatQ) : (qRel a b).w = qDot a b := by
  simp only [qRel, qMul, qConj, qDot]
  grind

/-- **Pythagorean Projection-Torque Split (`cos²θ + sin²θ = 1`):**
    For any two unit spins `a, b ∈ S³`, `(projection)² + ‖torque‖² = 1`. -/
theorem qRel_unit_pythagoras (a b : UnitSpinQ) :
    (qRel a.val b.val).w * (qRel a.val b.val).w + qNorm2 (qIm (qRel a.val b.val)) = 1 := by
  have ha := a.property
  have hb := b.property
  have hnorm : qNorm2 (qRel a.val b.val) = 1 := by
    simp only [qRel, qNorm2_mul]
    have hcb : qNorm2 (qConj b.val) = 1 := by
      simp only [qNorm2, qDot, qConj] at hb ⊢
      grind
    rw [ha, hcb]
    grind
  simp only [qNorm2, qDot, qIm] at hnorm ⊢
  grind

/-- **Exact 4D Right-Relativity of the Full Relational Quaternion Product:**
    Rotating both spins by any unit `u ∈ S³` (`a ↦ a·u`, `b ↦ b·u`) leaves
    `qRel a b = a · b̄` (BOTH real projection AND imaginary torque) 100% invariant! -/
theorem qRel_right_relativity (a b : QuatQ) (u : UnitSpinQ) :
    qRel (qMul a u.val) (qMul b u.val) = qRel a b := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj] <;> grind

/-- Poles of the quaternion product:
    `a = b` gives pure real `+1` (`0°`), `a = -b` gives pure real `-1` (`180°`). -/
theorem qRel_self (u : UnitSpinQ) : qRel u.val u.val = qOne := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj, qOne] <;> grind

theorem qRel_neg_self (u : UnitSpinQ) : qRel u.val (qNeg u.val) = qNegOne := by
  have hu := u.property
  simp only [qNorm2, qDot] at hu
  ext <;> simp only [qRel, qMul, qConj, qNeg, qNegOne] <;> grind


/-- Continuous agreement derived from the quaternion product `a · b̄`:
    `P(a ≅ b) = (1 + (a · b̄).w) / 2` (geometrically `cos²(θ/2)`). -/
def qAgree (a b : QuatQ) : Rat := (1 + (qRel a b).w) / 2

theorem qRel_neg_right (a b : QuatQ) : qRel a (qNeg b) = qNeg (qRel a b) := by
  ext <;> simp only [qRel, qMul, qConj, qNeg] <;> grind

theorem qDot_neg_right (a b : QuatQ) : qDot a (qNeg b) = -qDot a b := by
  simp only [qDot, qNeg]
  grind

theorem qAgree_neg_right (a b : QuatQ) : qAgree a (qNeg b) = 1 - qAgree a b := by
  simp only [qAgree]
  rw [qRel_neg_right]
  simp only [qNeg]
  grind


def qJ : QuatQ := ⟨0, 0, 1, 0⟩
def qK : QuatQ := ⟨0, 0, 0, 1⟩

def qSub (a b : QuatQ) : QuatQ :=
  ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩

def qScale (s : Rat) (a : QuatQ) : QuatQ :=
  ⟨s * a.w, s * a.x, s * a.y, s * a.z⟩

/-- Quaternion commutator `[a, b] = a·b - b·a` (measures 3D non-commutativity / curvature). -/
def qComm (a b : QuatQ) : QuatQ :=
  qSub (qMul a b) (qMul b a)

/-- Pure imaginary unit quaternion: `ω.w = 0` and `‖ω‖² = 1` (equivalently `ω² = -1`). -/
def IsPureUnitIm (ω : QuatQ) : Prop := ω.w = 0 ∧ qNorm2 ω = 1

theorem qI_pureUnitIm : IsPureUnitIm qI := by simp [IsPureUnitIm, qI, qNorm2, qDot]; grind
theorem qJ_pureUnitIm : IsPureUnitIm qJ := by simp [IsPureUnitIm, qJ, qNorm2, qDot]; grind
theorem qK_pureUnitIm : IsPureUnitIm qK := by simp [IsPureUnitIm, qK, qNorm2, qDot]; grind

theorem qAdd_assoc (a b c : QuatQ) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  ext <;> simp [qAdd] <;> grind
theorem qAdd_comm (a b : QuatQ) : qAdd a b = qAdd b a := by
  ext <;> simp [qAdd] <;> grind
theorem qAdd_zero_left (a : QuatQ) : qAdd qZero a = a := by
  ext <;> simp [qAdd, qZero] <;> grind
theorem qAdd_zero_right (a : QuatQ) : qAdd a qZero = a := by
  ext <;> simp [qAdd, qZero] <;> grind
theorem qSub_self (a : QuatQ) : qSub a a = qZero := by
  ext <;> simp [qSub, qZero] <;> grind
theorem qScale_one (a : QuatQ) : qScale 1 a = a := by
  ext <;> simp [qScale]
theorem qScale_zero (a : QuatQ) : qScale 0 a = qZero := by
  ext <;> simp [qScale, qZero]
theorem qScale_qZero (s : Rat) : qScale s qZero = qZero := by
  ext <;> simp [qScale, qZero]
theorem qScale_add (s t : Rat) (a : QuatQ) : qScale (s + t) a = qAdd (qScale s a) (qScale t a) := by
  ext <;> simp [qScale, qAdd] <;> grind
theorem qScale_qAdd (s : Rat) (a b : QuatQ) : qScale s (qAdd a b) = qAdd (qScale s a) (qScale s b) := by
  ext <;> simp [qScale, qAdd] <;> grind
theorem qScale_mul (s t : Rat) (a : QuatQ) : qScale (s * t) a = qScale s (qScale t a) := by
  ext <;> simp [qScale] <;> grind

theorem qMul_assoc (a b c : QuatQ) : qMul (qMul a b) c = qMul a (qMul b c) := by
  ext <;> simp [qMul] <;> grind
theorem qMul_one_left (a : QuatQ) : qMul qOne a = a := by
  ext <;> simp [qMul, qOne] <;> grind
theorem qMul_one_right (a : QuatQ) : qMul a qOne = a := by
  ext <;> simp [qMul, qOne] <;> grind
theorem qMul_zero_left (a : QuatQ) : qMul qZero a = qZero := by
  ext <;> simp [qMul, qZero] <;> grind
theorem qMul_zero_right (a : QuatQ) : qMul a qZero = qZero := by
  ext <;> simp [qMul, qZero] <;> grind
theorem qMul_add_left (a b c : QuatQ) : qMul (qAdd a b) c = qAdd (qMul a c) (qMul b c) := by
  ext <;> simp [qMul, qAdd] <;> grind
theorem qMul_add_right (a b c : QuatQ) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  ext <;> simp [qMul, qAdd] <;> grind
theorem qMul_scale_left (s : Rat) (a b : QuatQ) : qMul (qScale s a) b = qScale s (qMul a b) := by
  ext <;> simp [qMul, qScale] <;> grind
theorem qMul_scale_right (s : Rat) (a b : QuatQ) : qMul a (qScale s b) = qScale s (qMul a b) := by
  ext <;> simp [qMul, qScale] <;> grind
theorem qMul_real_comm (s : Rat) (a : QuatQ) : qMul (qScale s qOne) a = qMul a (qScale s qOne) := by
  ext <;> simp [qMul, qScale, qOne] <;> grind
theorem qMul_neg_right (a b : QuatQ) : qMul a (qNeg b) = qNeg (qMul a b) := by
  ext <;> simp [qMul, qNeg] <;> grind
theorem qMul_neg_left (a b : QuatQ) : qMul (qNeg a) b = qNeg (qMul a b) := by
  ext <;> simp [qMul, qNeg] <;> grind

theorem qConj_qOne : qConj qOne = qOne := by ext <;> simp [qConj, qOne]
theorem qConj_qZero : qConj qZero = qZero := by ext <;> simp [qConj, qZero]
theorem qConj_add (a b : QuatQ) : qConj (qAdd a b) = qAdd (qConj a) (qConj b) := by
  ext <;> simp [qConj, qAdd] <;> grind
theorem qConj_scale (s : Rat) (a : QuatQ) : qConj (qScale s a) = qScale s (qConj a) := by
  ext <;> simp [qConj, qScale] <;> grind
theorem qConj_mul (a b : QuatQ) : qConj (qMul a b) = qMul (qConj b) (qConj a) := by
  ext <;> simp [qConj, qMul] <;> grind
theorem qConj_pureIm {ω : QuatQ} (h : ω.w = 0) : qConj ω = qNeg ω := by
  ext <;> simp [qConj, qNeg, h]
theorem qMul_qConj_eq_norm2 (a : QuatQ) : qMul a (qConj a) = qScale (qNorm2 a) qOne := by
  ext <;> simp [qMul, qConj, qScale, qOne, qNorm2, qDot] <;> grind

theorem qNorm2_nonneg (a : QuatQ) : 0 ≤ qNorm2 a := by
  simp only [qNorm2, qDot]
  have h1 := rat_sq_nonneg a.w
  have h2 := rat_sq_nonneg a.x
  have h3 := rat_sq_nonneg a.y
  have h4 := rat_sq_nonneg a.z
  grind

theorem qNorm2_scale (s : Rat) (a : QuatQ) : qNorm2 (qScale s a) = (s * s) * qNorm2 a := by
  simp only [qNorm2, qDot, qScale]; grind

theorem qCoords_le_of_norm2_le {a : QuatQ} {B : Rat} (hB : 0 ≤ B) (h : qNorm2 a ≤ B * B) :
    ratAbs a.w ≤ B ∧ ratAbs a.x ≤ B ∧ ratAbs a.y ≤ B ∧ ratAbs a.z ≤ B := by
  simp only [qNorm2, qDot] at h
  have hw := rat_sq_nonneg a.w
  have hx := rat_sq_nonneg a.x
  have hy := rat_sq_nonneg a.y
  have hz := rat_sq_nonneg a.z
  exact ⟨ratAbs_le_of_sq_le hB (by grind), ratAbs_le_of_sq_le hB (by grind),
         ratAbs_le_of_sq_le hB (by grind), ratAbs_le_of_sq_le hB (by grind)⟩

theorem qMul_pureUnitIm_sq {ω : QuatQ} (hω : IsPureUnitIm ω) : qMul ω ω = qNegOne := by
  have hw := hω.1
  have hn := hω.2
  simp only [qNorm2, qDot] at hn
  ext <;> simp [qMul, qNegOne, hw] <;> grind

/-- Exact integer powers `Ω^k` in the quaternion algebra `ℍ`. -/
def qPow (Ω : QuatQ) : Nat → QuatQ
  | 0     => qOne
  | k + 1 => qMul (qPow Ω k) Ω

theorem qPow_zero (Ω : QuatQ) : qPow Ω 0 = qOne := rfl
theorem qPow_succ (Ω : QuatQ) (k : Nat) : qPow Ω (k + 1) = qMul (qPow Ω k) Ω := rfl
theorem qPow_one (Ω : QuatQ) : qPow Ω 1 = Ω := qMul_one_left Ω

theorem qPow_add (Ω : QuatQ) (m n : Nat) :
    qPow Ω (m + n) = qMul (qPow Ω m) (qPow Ω n) := by
  induction n with
  | zero => rw [Nat.add_zero, qPow_zero, qMul_one_right]
  | succ n ih => rw [← Nat.add_assoc, qPow_succ, ih, qMul_assoc, ← qPow_succ]

theorem qPow_succ_left (Ω : QuatQ) (k : Nat) :
    qPow Ω (k + 1) = qMul Ω (qPow Ω k) := by
  have h : k + 1 = 1 + k := by omega
  rw [h, qPow_add, qPow_one]

theorem qPow_scale (s : Rat) (Ω : QuatQ) (k : Nat) :
    qPow (qScale s Ω) k = qScale (ratPow s k) (qPow Ω k) := by
  induction k with
  | zero => rw [qPow_zero, qPow_zero, ratPow_zero, qScale_one]
  | succ k ih =>
      rw [qPow_succ, ih, qMul_scale_left, qMul_scale_right, ← qScale_mul, ratPow_succ, ← qPow_succ]

theorem qPow_real (x : Rat) (k : Nat) :
    qPow (qScale x qOne) k = qScale (ratPow x k) qOne := by
  induction k with
  | zero => rw [qPow_zero, ratPow_zero, qScale_one]
  | succ k ih =>
      rw [qPow_succ, ih, qMul_scale_left, qMul_scale_right, qMul_one_left, ← qScale_mul, ratPow_succ]

theorem qNorm2_qPow (Ω : QuatQ) (k : Nat) :
    qNorm2 (qPow Ω k) = ratPow (qNorm2 Ω) k := by
  induction k with
  | zero => simp [qPow, qNorm2, qDot, qOne, ratPow]; grind
  | succ k ih => rw [qPow_succ, qNorm2_mul, ih, ratPow_succ]

theorem qConj_qPow (Ω : QuatQ) (k : Nat) :
    qConj (qPow Ω k) = qPow (qConj Ω) k := by
  induction k with
  | zero => exact qConj_qOne
  | succ k ih => rw [qPow_succ, qConj_mul, ih, ← qPow_succ_left]

theorem qPow_comm_right {A B : QuatQ} (h : qMul A B = qMul B A) (k : Nat) :
    qMul (qPow A k) B = qMul B (qPow A k) := by
  induction k with
  | zero => rw [qPow_zero, qMul_one_left, qMul_one_right]
  | succ k ih => rw [qPow_succ, qMul_assoc, h, ← qMul_assoc, ih, qMul_assoc]

theorem qPow_comm {A B : QuatQ} (h : qMul A B = qMul B A) (m n : Nat) :
    qMul (qPow A m) (qPow B n) = qMul (qPow B n) (qPow A m) := by
  induction n with
  | zero => rw [qPow_zero, qMul_one_left, qMul_one_right]
  | succ n ih =>
      rw [qPow_succ, ← qMul_assoc, ih, qMul_assoc, qPow_comm_right h m, ← qMul_assoc]

theorem qPow_pureUnitIm_even {ω : QuatQ} (hω : IsPureUnitIm ω) (m : Nat) :
    qPow ω (2 * m) = qScale (if m % 2 = 0 then (1 : Rat) else -1) qOne := by
  induction m with
  | zero => simp [qPow, qScale_one]
  | succ m ih =>
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx, qPow_succ, qPow_succ, qMul_assoc, qMul_pureUnitIm_sq hω, ih]
      by_cases hm : m % 2 = 0
      · have hm1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ite_true, ite_false]
        ext <;> simp [qMul, qScale, qOne, qNegOne] <;> grind
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ite_true, ite_false]
        ext <;> simp [qMul, qScale, qOne, qNegOne] <;> grind

theorem qPow_pureUnitIm_odd {ω : QuatQ} (hω : IsPureUnitIm ω) (m : Nat) :
    qPow ω (2 * m + 1) = qScale (if m % 2 = 0 then (1 : Rat) else -1) ω := by
  rw [qPow_succ, qPow_pureUnitIm_even hω m, qMul_scale_left, qMul_one_left]


theorem qNorm2_eq_zero_iff (q : QuatQ) : qNorm2 q = 0 ↔ q = qZero := by
  constructor
  · intro h
    simp only [qNorm2, qDot] at h
    have hw := rat_sq_nonneg q.w
    have hx := rat_sq_nonneg q.x
    have hy := rat_sq_nonneg q.y
    have hz := rat_sq_nonneg q.z
    have hw0 : q.w * q.w = 0 := by grind
    have hx0 : q.x * q.x = 0 := by grind
    have hy0 : q.y * q.y = 0 := by grind
    have hz0 : q.z * q.z = 0 := by grind
    ext <;> simp only [qZero] <;> grind
  · rintro rfl
    simp only [qNorm2, qDot, qZero]
    grind

theorem qScale_eq_zero_iff (s : Rat) (q : QuatQ) :
    qScale s q = qZero ↔ s = 0 ∨ q = qZero := by
  constructor
  · intro h
    by_cases hs : s = 0
    · exact Or.inl hs
    · right
      have hw : s * q.w = 0 := congrArg QuatQ.w h
      have hx : s * q.x = 0 := congrArg QuatQ.x h
      have hy : s * q.y = 0 := congrArg QuatQ.y h
      have hz : s * q.z = 0 := congrArg QuatQ.z h
      ext <;> simp only [qZero] <;> grind
  · rintro (rfl | rfl)
    · exact qScale_zero q
    · exact qScale_qZero s

theorem qDot_add_left (a b c : QuatQ) : qDot (qAdd a b) c = qDot a c + qDot b c := by
  simp only [qDot, qAdd]; grind

theorem qDot_scale_left (s : Rat) (a b : QuatQ) : qDot (qScale s a) b = s * qDot a b := by
  simp only [qDot, qScale]; grind

theorem qComm_self (a : QuatQ) : qComm a a = qZero := qSub_self (qMul a a)

theorem qComm_zero_left (a : QuatQ) : qComm qZero a = qZero := by
  simp only [qComm, qMul_zero_left, qMul_zero_right, qSub_self]

theorem qComm_zero_right (a : QuatQ) : qComm a qZero = qZero := by
  simp only [qComm, qMul_zero_left, qMul_zero_right, qSub_self]

theorem qComm_add_left (a b c : QuatQ) : qComm (qAdd a b) c = qAdd (qComm a c) (qComm b c) := by
  ext <;> simp only [qComm, qSub, qAdd, qMul] <;> grind


def qSpinConj (u : QuatQ) : Action QuatQ :=
  fun v => qMul (qMul u v) (qConj u)

theorem qSpinConj_one : qSpinConj qOne = actId := by
  funext v
  simp only [qSpinConj, actId, qConj_qOne, qMul_one_left, qMul_one_right]

theorem qSpinConj_neg_one : qSpinConj (qNeg qOne) = actId := by
  funext v
  ext <;> simp only [qSpinConj, actId, qMul, qConj, qNeg, qOne] <;> grind

/-- **Sandwich Rotation Is a Group Homomorphism `S³ → SO(3)`:** -/
theorem qSpinConj_comp (u₁ u₂ : QuatQ) :
    qSpinConj (qMul u₁ u₂) = actComp (qSpinConj u₁) (qSpinConj u₂) := by
  funext v
  simp only [qSpinConj, actComp, qConj_mul, qMul_assoc]

/-- **Sandwich Rotation Preserves Pure 3D Space `v.w = 0`:** -/
theorem qSpinConj_preserves_im (u v : QuatQ) (hv : v.w = 0) :
    (qSpinConj u v).w = 0 := by
  simp only [qSpinConj, qMul, qConj]; grind

theorem qNorm2_conj_eq (u : QuatQ) : qNorm2 (qConj u) = qNorm2 u := by
  simp only [qNorm2, qDot, qConj]; grind

/-- **Unit Sandwich Rotation Is an Exact 3D Isometry:** -/
theorem qSpinConj_preserves_norm {u : QuatQ} (hu : qNorm2 u = 1) (v : QuatQ) :
    qNorm2 (qSpinConj u v) = qNorm2 v := by
  simp only [qSpinConj, qNorm2_mul, qNorm2_conj_eq, hu]; grind

theorem qConj_mul_self_eq_norm2 (u : QuatQ) :
    qMul (qConj u) u = qScale (qNorm2 u) qOne := by
  ext <;> simp only [qMul, qConj, qScale, qNorm2, qDot, qOne] <;> grind


theorem qComm_pureIm_eq_two_cross {ω v : QuatQ} (hω : ω.w = 0) (hv : v.w = 0) :
    qComm ω v = ⟨0, 2 * (ω.y * v.z - ω.z * v.y),
                    2 * (ω.z * v.x - ω.x * v.z),
                    2 * (ω.x * v.y - ω.y * v.x)⟩ := by
  ext <;> simp only [qComm, qSub, qMul, hω, hv] <;> grind

theorem qComm_antisymm (a b : QuatQ) : qComm a b = qNeg (qComm b a) := by
  ext <;> simp only [qComm, qSub, qNeg] <;> grind

/-- **SPIN TORQUE OBEYS THE EXACT SAME LEIBNIZ DERIVATION RULE AS `D`!:**
    `[ω, a · b] = [ω, a] · b + a · [ω, b]` — proving 3D spin torque is literally the
    spatial twin of time-differentiation `D`! -/
theorem qComm_leibniz (ω a b : QuatQ) :
    qComm ω (qMul a b) = qAdd (qMul (qComm ω a) b) (qMul a (qComm ω b)) := by
  ext <;> simp only [qComm, qSub, qAdd, qMul] <;> grind

/-- **JACOBI IDENTITY FOR 3D SPIN TORQUE:**
    `[a, [b, c]] + [b, [c, a]] + [c, [a, b]] = 0`. -/
theorem qComm_jacobi (a b c : QuatQ) :
    qAdd (qAdd (qComm a (qComm b c)) (qComm b (qComm c a))) (qComm c (qComm a b)) = qZero := by
  ext <;> simp only [qComm, qSub, qAdd, qMul, qZero] <;> grind


/-- Pure 3D imaginary quaternion (`q.w = 0`), i.e., `q ∈ Im(ℍ) ≅ ℝ³`. -/
abbrev PureIm (q : QuatQ) : Prop := q.w = 0

/-- 2D complex plane slice inside `ℍ` (`q.y = 0 ∧ q.z = 0`). -/
def InComplexPlane (q : QuatQ) : Prop := q.y = 0 ∧ q.z = 0

/-- 3D vector cross product embedded in `Im(ℍ)`: `(0, a_y b_z - a_z b_y, ...)`. -/
def qCross (a b : QuatQ) : QuatQ :=
  ⟨0,
   a.y * b.z - a.z * b.y,
   a.z * b.x - a.x * b.z,
   a.x * b.y - a.y * b.x⟩

theorem qCross_pureIm (a b : QuatQ) : PureIm (qCross a b) := rfl

theorem qDot_comm (a b : QuatQ) : qDot a b = qDot b a := by
  simp only [qDot]; grind

theorem qDot_add_right (a b c : QuatQ) : qDot a (qAdd b c) = qDot a b + qDot a c := by
  simp only [qDot, qAdd]; grind

theorem qDot_scale_right (s : Rat) (a b : QuatQ) : qDot a (qScale s b) = s * qDot a b := by
  simp only [qDot, qScale]; grind

theorem qDot_zero_left (a : QuatQ) : qDot qZero a = 0 := by
  simp only [qDot, qZero]; grind

theorem qDot_zero_right (a : QuatQ) : qDot a qZero = 0 := by
  simp only [qDot, qZero]; grind

theorem qNeg_qNeg (a : QuatQ) : qNeg (qNeg a) = a := by
  ext <;> simp only [qNeg] <;> grind

theorem qEq_zero_of_eq_neg {a : QuatQ} (h : a = qNeg a) : a = qZero := by
  have hw := congrArg QuatQ.w h
  have hx := congrArg QuatQ.x h
  have hy := congrArg QuatQ.y h
  have hz := congrArg QuatQ.z h
  simp only [qNeg] at hw hx hy hz
  ext <;> simp only [qZero] <;> grind

/-- On pure 3D vectors (`PureIm`), quaternion commutator equals `2 · (a × b)`. -/
theorem qComm_eq_two_qCross {a b : QuatQ} (ha : PureIm a) (hb : PureIm b) :
    qComm a b = qScale 2 (qCross a b) := by
  rw [qComm_pureIm_eq_two_cross ha hb]
  ext <;> simp only [qScale, qCross] <;> grind

theorem qCross_eq_half_qComm {a b : QuatQ} (ha : PureIm a) (hb : PureIm b) :
    qCross a b = qScale (1 / 2) (qComm a b) := by
  rw [qComm_eq_two_qCross ha hb, ← qScale_mul]
  have h1 : (1 / 2 : Rat) * 2 = 1 := by grind
  rw [h1, qScale_one]

theorem qComm_ne_zero_iff_qCross_ne_zero {a b : QuatQ} (ha : PureIm a) (hb : PureIm b) :
    qComm a b ≠ qZero ↔ qCross a b ≠ qZero := by
  rw [qComm_eq_two_qCross ha hb]
  constructor
  · intro h h0
    apply h
    rw [h0, qScale_qZero]
  · intro h h0
    apply h
    rcases (qScale_eq_zero_iff 2 (qCross a b)).mp h0 with h2 | hcr
    · exfalso; grind
    · exact hcr

theorem qCross_antisymm (a b : QuatQ) : qCross a b = qNeg (qCross b a) := by
  ext <;> simp only [qCross, qNeg] <;> grind

theorem qCross_self (a : QuatQ) : qCross a a = qZero := by
  ext <;> simp only [qCross, qZero] <;> grind

theorem qCross_zero_left (a : QuatQ) : qCross qZero a = qZero := by
  ext <;> simp only [qCross, qZero] <;> grind

theorem qCross_zero_right (a : QuatQ) : qCross a qZero = qZero := by
  ext <;> simp only [qCross, qZero] <;> grind

theorem qCross_add_left (a b c : QuatQ) :
    qCross (qAdd a b) c = qAdd (qCross a c) (qCross b c) := by
  ext <;> simp only [qCross, qAdd] <;> grind

theorem qCross_add_right (a b c : QuatQ) :
    qCross a (qAdd b c) = qAdd (qCross a b) (qCross a c) := by
  ext <;> simp only [qCross, qAdd] <;> grind

theorem qCross_scale_left (s : Rat) (a b : QuatQ) :
    qCross (qScale s a) b = qScale s (qCross a b) := by
  ext <;> simp only [qCross, qScale] <;> grind

theorem qCross_scale_right (s : Rat) (a b : QuatQ) :
    qCross a (qScale s b) = qScale s (qCross a b) := by
  ext <;> simp only [qCross, qScale] <;> grind

theorem qDot_qCross_left (a b : QuatQ) : qDot (qCross a b) a = 0 := by
  simp only [qDot, qCross]; grind

theorem qDot_qCross_right (a b : QuatQ) : qDot (qCross a b) b = 0 := by
  simp only [qDot, qCross]; grind

theorem qDot_left_qCross_left (a b : QuatQ) : qDot a (qCross a b) = 0 := by
  rw [qDot_comm]; exact qDot_qCross_left a b

theorem qDot_left_qCross_right (a b : QuatQ) : qDot a (qCross b a) = 0 := by
  rw [qDot_comm]; exact qDot_qCross_right b a

/-- Cyclic symmetry of the 3D scalar triple product: `a · (b × c) = b · (c × a)`. -/
theorem qDot_qCross_cyclic (a b c : QuatQ) :
    qDot a (qCross b c) = qDot b (qCross c a) := by
  simp only [qDot, qCross]; grind

/-- Exact BAC-CAB vector triple product in 3D `Im(ℍ)`:
    `a × (b × c) = (a · c) b - (a · b) c`. -/
theorem qCross_triple {a b c : QuatQ} (ha : PureIm a) (hb : PureIm b) (hc : PureIm c) :
    qCross a (qCross b c) = qSub (qScale (qDot a c) b) (qScale (qDot a b) c) := by
  ext <;> simp only [qCross, qSub, qScale, qDot, ha, hb, hc] <;> grind

/-- Exact Lagrange identity in 3D `Im(ℍ)`: `‖a × b‖² = ‖a‖² ‖b‖² - (a · b)²`. -/
theorem qNorm2_qCross {a b : QuatQ} (ha : PureIm a) (hb : PureIm b) :
    qNorm2 (qCross a b) = qNorm2 a * qNorm2 b - qDot a b * qDot a b := by
  simp only [qNorm2, qDot, qCross, ha, hb]; grind


-- =====================================================================
-- 4. DUAL QUATERNIONS (`DualQ`), AFFINE `AffQ` & `SE(3)` RIGID FRAMES
-- =====================================================================

/-- Dual numbers over `ℚ`: `re + eps · ε` with `ε² = 0` (pure algebraic microscope!). -/
@[ext]
structure DualRat where
  re  : Rat
  eps : Rat

def drZero : DualRat := ⟨0, 0⟩
def drOne  : DualRat := ⟨1, 0⟩
def drEps  : DualRat := ⟨0, 1⟩

def drAdd (a b : DualRat) : DualRat := ⟨a.re + b.re, a.eps + b.eps⟩
def drNeg (a : DualRat) : DualRat := ⟨-a.re, -a.eps⟩
def drSub (a b : DualRat) : DualRat := ⟨a.re - b.re, a.eps - b.eps⟩
def drMul (a b : DualRat) : DualRat := ⟨a.re * b.re, a.re * b.eps + a.eps * b.re⟩

theorem drEps_sq_zero : drMul drEps drEps = drZero := by
  ext <;> simp only [drMul, drEps, drZero] <;> grind

/-- Dual Quaternions `ℍ[ε]/(ε²)`: carries state `real` and tangent velocity `eps`
    simultaneously in one associative algebra! -/
@[ext]
structure DualQ where
  real : QuatQ
  eps  : QuatQ

def dZero : DualQ := ⟨qZero, qZero⟩
def dOne  : DualQ := ⟨qOne, qZero⟩
def dEps  : DualQ := ⟨qZero, qOne⟩

def dAdd (a b : DualQ) : DualQ := ⟨qAdd a.real b.real, qAdd a.eps b.eps⟩
def dNeg (a : DualQ) : DualQ := ⟨qNeg a.real, qNeg a.eps⟩
def dSub (a b : DualQ) : DualQ := ⟨qSub a.real b.real, qSub a.eps b.eps⟩

def dMul (a b : DualQ) : DualQ :=
  ⟨qMul a.real b.real, qAdd (qMul a.real b.eps) (qMul a.eps b.real)⟩

def dScale (s : Rat) (a : DualQ) : DualQ :=
  ⟨qScale s a.real, qScale s a.eps⟩

def dConj (a : DualQ) : DualQ := ⟨qConj a.real, qConj a.eps⟩

def dNorm2 (a : DualQ) : DualQ := dMul a (dConj a)

/-- **Dual Infinitesimal Kills Curvature — `ε² = 0`:** -/
theorem dEps_sq_zero : dMul dEps dEps = dZero := by
  simp only [dMul, dEps, dZero, qMul_zero_left, qMul_zero_right, qAdd_zero_left]

/-- **Dual Quaternions Are Associative:** -/
theorem dMul_assoc (a b c : DualQ) : dMul (dMul a b) c = dMul a (dMul b c) := by
  ext1
  · exact qMul_assoc a.real b.real c.real
  · simp only [dMul, qMul_add_left, qMul_add_right, qMul_assoc, qAdd_assoc]

/-- **Exact Algebraic Leibniz Product Rule:** -/
theorem dMul_leibniz (a b : DualQ) :
    (dMul a b).eps = qAdd (qMul a.real b.eps) (qMul a.eps b.real) := rfl

/-- **Unit Dual Norm = Unit Spin + Orthogonal Tangent Velocity!:**
    `dNorm2 ⟨a, b⟩ = dOne` IF AND ONLY IF `a ∈ S³` (`‖a‖² = 1`) AND `b ⊥ a` (`⟨a, b⟩ = 0`)! -/
theorem dualQ_unit_norm_iff_tangent (a b : QuatQ) :
    dNorm2 ⟨a, b⟩ = dOne ↔ qNorm2 a = 1 ∧ qDot a b = 0 := by
  have hre : qMul a (qConj a) = qScale (qNorm2 a) qOne := qMul_qConj_eq_norm2 a
  have hep : qAdd (qMul a (qConj b)) (qMul b (qConj a)) = qScale (2 * qDot a b) qOne := by
    ext <;> simp only [qAdd, qMul, qConj, qScale, qDot, qOne] <;> grind
  constructor
  · intro h
    have h1 : (dNorm2 ⟨a, b⟩).real = qOne := congrArg DualQ.real h
    have h2 : (dNorm2 ⟨a, b⟩).eps = qZero := congrArg DualQ.eps h
    simp only [dNorm2, dMul, dConj] at h1 h2
    rw [hre] at h1
    rw [hep] at h2
    have hw1 := congrArg QuatQ.w h1
    have hw2 := congrArg QuatQ.w h2
    simp only [qScale, qOne, qZero] at hw1 hw2
    exact ⟨by grind, by grind⟩
  · rintro ⟨hn, hd⟩
    ext1
    · change qMul a (qConj a) = qOne
      rw [hre, hn, qScale_one]
    · change qAdd (qMul a (qConj b)) (qMul b (qConj a)) = qZero
      rw [hep]
      have h0 : 2 * qDot a b = 0 := by grind
      rw [h0, qScale_zero]

/-- Specialization at the identity spin `qOne`: unit dual tangent velocity is pure 3D
    imaginary angular velocity (`b.w = 0`). -/
theorem dualQ_unit_at_one_pure_im (b : QuatQ) :
    dNorm2 ⟨qOne, b⟩ = dOne ↔ b.w = 0 := by
  rw [dualQ_unit_norm_iff_tangent]
  have h1 : qNorm2 qOne = 1 := by simp only [qNorm2, qDot, qOne]; grind
  have hdot : qDot qOne b = b.w := by simp only [qDot, qOne]; grind
  rw [h1, hdot]
  exact ⟨fun h => h.2, fun hw => ⟨rfl, hw⟩⟩


/-- Exact integer powers in `DualQ`. -/
def dPow (q : DualQ) : Nat → DualQ
  | 0     => dOne
  | k + 1 => dMul (dPow q k) q


/-- Embed a quaternion `u` into the real (multiplicative / spin) slot of `DualQ`. -/
def dReal (u : QuatQ) : DualQ := ⟨u, qZero⟩

/-- Embed a quaternion `a` into the dual (additive / translation) slot `1 + ε·a` of `DualQ`. -/
def dTrans (a : QuatQ) : DualQ := ⟨qOne, a⟩


/-- Affine semidirect product `AffQ` representing `[[lin, trans], [0, 1]]` (`x ↦ lin·x + trans`). -/
@[ext]
structure AffQ where
  lin   : QuatQ
  trans : QuatQ

def affOne : AffQ := ⟨qOne, qZero⟩
def affScale (u : QuatQ) : AffQ := ⟨u, qZero⟩
def affTrans (a : QuatQ) : AffQ := ⟨qOne, a⟩

/-- Single associative affine composition `[[u, a], [0, 1]] · [[v, b], [0, 1]] = [[uv, a + ub], [0, 1]]`. -/
def affMul (x y : AffQ) : AffQ :=
  ⟨qMul x.lin y.lin, qAdd x.trans (qMul x.lin y.trans)⟩

theorem affMul_assoc (x y z : AffQ) : affMul (affMul x y) z = affMul x (affMul y z) := by
  ext1
  · exact qMul_assoc x.lin y.lin z.lin
  · simp only [affMul, qMul_add_right, qMul_assoc, qAdd_assoc]

theorem affMul_scale_slot (u v : QuatQ) :
    affMul (affScale u) (affScale v) = affScale (qMul u v) := by
  ext1
  · rfl
  · simp only [affMul, affScale, qMul_zero_right, qAdd_zero_left]

theorem affMul_trans_slot_is_add (a b : QuatQ) :
    affMul (affTrans a) (affTrans b) = affTrans (qAdd a b) := by
  ext1
  · simp only [affMul, affTrans, qMul_one_left]
  · simp only [affMul, affTrans, qMul_one_left]

theorem affMul_trans_slot_inv (a : QuatQ) :
    affMul (affTrans a) (affTrans (qNeg a)) = affOne := by
  rw [affMul_trans_slot_is_add]
  ext1
  · rfl
  · ext <;> simp only [affTrans, affOne, qAdd, qNeg, qZero] <;> grind


/-- 3D rigid-body frame (orientation `u` + 3D translation `t`) encoded as a single dual
    quaternion `(1 + ε · t/2) · u`. -/
def rigidFrame (u t : QuatQ) : DualQ :=
  dMul (dTrans (qScale (1 / 2) t)) (dReal u)

/-- **Every 3D Rigid Frame Is an Exact Unit Dual Quaternion!:**
    For any unit spin `u ∈ S³` (`‖u‖² = 1`) and pure 3D displacement `t` (`t.w = 0`),
    `dNorm2 (rigidFrame u t) = dOne`. -/
theorem rigidFrame_unit_norm {u t : QuatQ} (hu : qNorm2 u = 1) (ht : t.w = 0) :
    dNorm2 (rigidFrame u t) = dOne := by
  have hrf : rigidFrame u t = ⟨u, qScale (1 / 2) (qMul t u)⟩ := by
    ext1
    · simp only [rigidFrame, dMul, dTrans, dReal, qMul_one_left]
    · simp only [rigidFrame, dMul, dTrans, dReal, qMul_zero_right, qAdd_zero_left, qMul_scale_left]
  rw [hrf, dualQ_unit_norm_iff_tangent]
  refine ⟨hu, ?_⟩
  simp only [qDot, qScale, qMul, ht]
  grind

/-- **EXACT `SE(3)` RIGID-FRAME COMPOSITION BY ONE `dMul`!:**
    Multiplying two rigid frames `(u₁, t₁)` and `(u₂, t₂)` with unit `u₁` composes
    rotations (`u₁ · u₂`) AND rotates the second translation into the first frame
    (`t₁ + qSpinConj u₁ t₂`) — all inside ONE associative product `dMul`! -/
theorem rigidFrame_comp {u₁ : QuatQ} (hu₁ : qNorm2 u₁ = 1) (t₁ u₂ t₂ : QuatQ) :
    dMul (rigidFrame u₁ t₁) (rigidFrame u₂ t₂) =
      rigidFrame (qMul u₁ u₂) (qAdd t₁ (qSpinConj u₁ t₂)) := by
  have hinv : qMul (qConj u₁) u₁ = qOne := by
    rw [qConj_mul_self_eq_norm2, hu₁, qScale_one]
  ext1
  · simp only [rigidFrame, dMul, dTrans, dReal, qMul_one_left]
  · simp only [rigidFrame, dMul, dTrans, dReal, qSpinConj,
               qMul_one_left, qMul_zero_right, qAdd_zero_left,
               qMul_scale_left, qMul_scale_right, qScale_qAdd, qMul_add_left]
    rw [qMul_assoc t₁ u₁ u₂,
        ← qMul_assoc (qMul (qMul u₁ t₂) (qConj u₁)) u₁ u₂,
        qMul_assoc (qMul u₁ t₂) (qConj u₁) u₁,
        hinv, qMul_one_right, qMul_assoc u₁ t₂ u₂]
    exact qAdd_comm (qScale (1 / 2) (qMul u₁ (qMul t₂ u₂)))
      (qScale (1 / 2) (qMul t₁ (qMul u₁ u₂)))

/-- **`dConj` IS the Exact `SE(3)` Inverse Rigid Frame:** -/
theorem rigidFrame_conj_eq_inv {u t : QuatQ} (hu : qNorm2 u = 1) (ht : t.w = 0) :
    dConj (rigidFrame u t) = rigidFrame (qConj u) (qNeg (qSpinConj (qConj u) t)) := by
  have hinv : qMul u (qConj u) = qOne := by
    rw [qMul_qConj_eq_norm2, hu, qScale_one]
  have hcc : qConj (qConj u) = u := by
    ext <;> simp only [qConj] <;> grind
  ext1
  · simp only [dConj, rigidFrame, dMul, dTrans, dReal, qMul_one_left]
  · simp only [dConj, rigidFrame, dMul, dTrans, dReal, qSpinConj,
               qMul_zero_right, qAdd_zero_left, qMul_scale_left,
               qConj_scale, qConj_mul, qConj_pureIm ht, hcc,
               qMul_neg_left, qMul_neg_right, qMul_assoc, hinv, qMul_one_right]

theorem rigidFrame_mul_inv {u t : QuatQ} (hu : qNorm2 u = 1) (ht : t.w = 0) :
    dMul (rigidFrame u t) (rigidFrame (qConj u) (qNeg (qSpinConj (qConj u) t))) = dOne := by
  rw [← rigidFrame_conj_eq_inv hu ht]
  exact rigidFrame_unit_norm hu ht


-- =====================================================================
-- 5. SPLIT-BIQUATERNIONS (`SplitBiQuatQ`) & BIQUATERNIONS (`BiQuatQ` — 3+1D MINKOWSKI)
-- =====================================================================

/-- Split-biquaternions / hyperbolic dual quaternions `ℍ[η]/(η² - 1)` (`η² = +1`, central, 8D over `ℚ`). -/
@[ext]
structure SplitBiQuatQ where
  lo : QuatQ
  hi : QuatQ

def sbqZero : SplitBiQuatQ := ⟨qZero, qZero⟩
def sbqOne  : SplitBiQuatQ := ⟨qOne, qZero⟩
def sbqEta  : SplitBiQuatQ := ⟨qZero, qOne⟩

def sbqAdd (x y : SplitBiQuatQ) : SplitBiQuatQ :=
  ⟨qAdd x.lo y.lo, qAdd x.hi y.hi⟩

def sbqMul (x y : SplitBiQuatQ) : SplitBiQuatQ :=
  ⟨qAdd (qMul x.lo y.lo) (qMul x.hi y.hi),
   qAdd (qMul x.lo y.hi) (qMul x.hi y.lo)⟩

theorem sbqEta_sq_one : sbqMul sbqEta sbqEta = sbqOne := by
  ext1
  · simp only [sbqMul, sbqEta, sbqOne, qMul_zero_left, qMul_one_left, qAdd_zero_left]
  · simp only [sbqMul, sbqEta, sbqOne, qMul_zero_left, qMul_zero_right, qAdd_zero_left]

theorem sbqEta_central (q : QuatQ) :
    sbqMul sbqEta ⟨q, qZero⟩ = sbqMul ⟨q, qZero⟩ sbqEta := by
  ext1
  · simp only [sbqMul, sbqEta, qMul_zero_left, qMul_zero_right, qAdd_zero_left]
  · simp only [sbqMul, sbqEta, qMul_zero_left, qMul_zero_right, qMul_one_left, qMul_one_right,
               qAdd_zero_left, qAdd_zero_right]

theorem sbqMul_assoc (x y z : SplitBiQuatQ) :
    sbqMul (sbqMul x y) z = sbqMul x (sbqMul y z) := by
  ext1 <;>
  · simp only [sbqMul, qMul_add_left, qMul_add_right, qMul_assoc]
    ext <;> simp only [qAdd] <;> grind


/-- Biquaternions / complexified quaternions `BiQuatQ = ℂ ⊗ ℍ` (`I² = -1`, central —
    3+1D Minkowski spacetime & `SL(2, ℂ)` spinors). -/
@[ext]
structure BiQuatQ where
  re : QuatQ
  im : QuatQ

def bqZero : BiQuatQ := ⟨qZero, qZero⟩
def bqOne  : BiQuatQ := ⟨qOne, qZero⟩
def bqI    : BiQuatQ := ⟨qZero, qOne⟩

def bqQConj (x : BiQuatQ) : BiQuatQ := ⟨qConj x.re, qConj x.im⟩

def bqMul (x y : BiQuatQ) : BiQuatQ :=
  ⟨qSub (qMul x.re y.re) (qMul x.im y.im),
   qAdd (qMul x.re y.im) (qMul x.im y.re)⟩

theorem bqI_sq_neg_one : bqMul bqI bqI = ⟨qNeg qOne, qZero⟩ := by
  ext1 <;> ext <;> simp only [bqMul, bqI, qSub, qAdd, qMul, qNeg, qOne, qZero] <;> grind

theorem bqI_central (q : QuatQ) :
    bqMul bqI ⟨q, qZero⟩ = bqMul ⟨q, qZero⟩ bqI := by
  ext1 <;> ext <;> simp only [bqMul, bqI, qSub, qAdd, qMul, qOne, qZero] <;> grind

theorem bqMul_assoc (x y z : BiQuatQ) :
    bqMul (bqMul x y) z = bqMul x (bqMul y z) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  ext1
  · simp only [bqMul]
    have h1 : ∀ p q r : QuatQ, qMul (qSub p q) r = qSub (qMul p r) (qMul q r) := fun p q r => by
      ext <;> simp only [qMul, qSub] <;> grind
    have h2 : ∀ p q r : QuatQ, qMul p (qSub q r) = qSub (qMul p q) (qMul p r) := fun p q r => by
      ext <;> simp only [qMul, qSub] <;> grind
    rw [h1, qMul_add_left, h2, qMul_add_right,
        qMul_assoc, qMul_assoc, qMul_assoc, qMul_assoc]
    ext <;> simp only [qAdd, qSub] <;> grind
  · simp only [bqMul]
    have h1 : ∀ p q r : QuatQ, qMul (qSub p q) r = qSub (qMul p r) (qMul q r) := fun p q r => by
      ext <;> simp only [qMul, qSub] <;> grind
    have h2 : ∀ p q r : QuatQ, qMul p (qSub q r) = qSub (qMul p q) (qMul p r) := fun p q r => by
      ext <;> simp only [qMul, qSub] <;> grind
    rw [h1, qMul_add_left, qMul_add_right, h2,
        qMul_assoc, qMul_assoc, qMul_assoc, qMul_assoc]
    ext <;> simp only [qAdd, qSub] <;> grind

/-- **Exact 3+1D Minkowski Metric Interval Inside `BiQuatQ`:**
    Encoding a 3+1D spacetime event `(t, v)` (`v.w = 0`) as `X = t + I·v ∈ BiQuatQ` gives
    `X · qConj(X) = t² - ‖v‖² = t² - (x² + y² + z²)` — exact Lorentzian signature `(+, -, -, -)`! -/
theorem biQuat_minkowski_interval (t : Rat) {v : QuatQ} (hv : v.w = 0) :
    bqMul ⟨qScale t qOne, v⟩ (bqQConj ⟨qScale t qOne, v⟩) =
      ⟨qScale (t * t - qNorm2 v) qOne, qZero⟩ := by
  ext1 <;> ext <;>
    simp only [bqMul, bqQConj, qSub, qAdd, qMul, qConj, qScale, qNorm2, qDot, qOne, qZero, hv] <;>
    grind



-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms archimedean_nat
#print axioms archimedean_inv
#print axioms recip_outward_to_inward
#print axioms recip_strict_anti
#print axioms recip_involution
#print axioms actComp_assoc
#print axioms iterAction_add
#print axioms iterAction_mul
#print axioms qRel_w_eq_dot
#print axioms qRel_unit_pythagoras
#print axioms qRel_right_relativity
#print axioms qRel_self
#print axioms qRel_neg_self
#print axioms qSpinConj_one
#print axioms qSpinConj_neg_one
#print axioms qSpinConj_comp
#print axioms qSpinConj_preserves_im
#print axioms qSpinConj_preserves_norm
#print axioms qComm_pureIm_eq_two_cross
#print axioms qComm_antisymm
#print axioms qComm_leibniz
#print axioms qComm_jacobi
#print axioms qComm_eq_two_qCross
#print axioms qCross_eq_half_qComm
#print axioms qComm_ne_zero_iff_qCross_ne_zero
#print axioms qCross_antisymm
#print axioms qDot_qCross_cyclic
#print axioms qCross_triple
#print axioms qNorm2_qCross
#print axioms dEps_sq_zero
#print axioms dMul_assoc
#print axioms dMul_leibniz
#print axioms dualQ_unit_norm_iff_tangent
#print axioms dualQ_unit_at_one_pure_im
#print axioms affMul_assoc
#print axioms affMul_scale_slot
#print axioms affMul_trans_slot_is_add
#print axioms affMul_trans_slot_inv
#print axioms rigidFrame_unit_norm
#print axioms rigidFrame_comp
#print axioms rigidFrame_conj_eq_inv
#print axioms rigidFrame_mul_inv
#print axioms sbqEta_sq_one
#print axioms sbqEta_central
#print axioms sbqMul_assoc
#print axioms bqI_sq_neg_one
#print axioms bqI_central
#print axioms bqMul_assoc
#print axioms biQuat_minkowski_interval

end Kernel.Algebra
