/-
  kernel/E.lean — Pillar 4 of the Foundation:
                 What `e` Fundamentally Is — Unit `1` in Logarithmic Coordinates
                 (Universal Unit-Rate Continuous Motion on `ℍ`)

  Builds directly on `Kernel.Axioms` and `Kernel.Halting`.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis (one idea, proved cleanly from first principles):
    Calling `e` "unit growth" is a 1D real-axis lens distortion. Fundamentally,
      `qExp Ω = ∑_{k=0}^∞ Ω^k / k!`
    is the UNIQUE unit-rate continuous motion operator on the full quaternion algebra `ℍ`:
      1. Logarithmic Coordinates (`qExp_mul_comm`, `expSeries_mul_add`, `qExp_scale_turn_split`):
         In generator (log) coordinates, `0 ↦ 1`, commuting addition `A + B` maps to
         multiplication `exp(A) · exp(B)`, and real scaling separates cleanly from
         imaginary turning (`exp(α + ω⃗) = e^α · exp(ω⃗)`).
      2. Why `e` Literally IS `1` Logarithmically (`qExp_unit_velocity`,
         `expSeries_rescaled_velocity`, `qExp_log_deriv_recovers_generator`,
         `expSeries_strict_mono`, `expLaw_pinches_e`, `no_rat_valued_natural_exp`):
         - Instantaneous velocity of `t ↦ exp(t · Ω)` at `t = 0` IS `Ω` itself (zero
           conversion factor). Any other base `b = e^c` rescales the log ruler by `c`,
           so `e` (`c = 1`) is the unique base with logarithmic unit `1`.
         - Dynamic self-ratio: dividing velocity by state (`(d/dt exp(tΩ)) · exp(-tΩ)`)
           recovers `Ω` itself — for `e^t` (`Ω = 1`), the self-ratio is literally `1`
           (the continuous analogue of `1 / 1 = 1`), and iterating unit motion `n` times
           recovers every number `n`.
         - Along `ℝ`, `exp` is strictly positive and strictly increasing (single-valued
           `ln : ℝ_{>0} → ℝ` with `ln e = 1`), pinched inside `(2, 3)` and irrational.
      3. Zero Explosion on Imaginary Axes (`qExp_pureUnitIm`, `qExp_pureIm_unit_norm`,
         `cos_sq_add_sin_sq_eq_one`, `cos_sin_add`):
         Along ANY pure imaginary unit axis `ω̂ ∈ S² ⊂ Im(ℍ)` (`ω̂² = -1`), the EXACT SAME
         unit-motion operator `qExp (t · ω̂)` reduces to `cos(t)·1 + sin(t)·ω̂` with
         CONSTANT NORM `1` (`‖exp(ω)‖² = 1`) — pure circular motion, zero explosion.
      4. Immediate Structural Edge Cases of `qExp`:
         - Zero Horizon (`qExp_mul_neg_eq_one`, `qExp_never_zero`): every finite motion is
           invertible, so `0` is strictly unreachable in finite logarithmic time.
         - 3D Non-Commutativity (`qExp_bch_quadratic_defect`, `qComm_i_j_nonzero`):
           additive log composition (`exp(A)exp(B) = exp(A+B)`) holds on commuting slices
           and breaks at order `t²` by `(1/2)·[A, B]` across distinct 3D axes like `i, j`.
      5. Unified with `Kernel.Axioms` (`eRuleSystem`, `eRuleSystem_sound`,
         `eRuleSystem_qExp_cauchy`, `eRuleSystem_cauchy_independent`).
-/

import Kernel.Axioms
import Kernel.Halting

set_option autoImplicit false

namespace Kernel.E

open Kernel.Halting

-- =====================================================================
-- 1. CORE RATIONAL, FINITE-SUM, POWER, FACTORIAL & QUATERNION HELPERS
-- =====================================================================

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

/-- Exact finite sum `∑_{t = 0}^{n - 1} f(t)` over `Rat`. -/
def sumFirst (f : Nat → Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => sumFirst f n + f n

theorem sumFirst_add (f : Nat → Rat) (a b : Nat) :
    sumFirst f (a + b) = sumFirst f a + sumFirst (fun t => f (a + t)) b := by
  induction b with
  | zero => simp only [Nat.add_zero, sumFirst]; grind
  | succ b ih =>
      rw [← Nat.add_assoc]
      simp only [sumFirst, ih]
      grind

theorem sumFirst_const (c : Rat) (n : Nat) :
    sumFirst (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst, ih]
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      rw [hcast]
      grind

theorem sumFirst_add_fn (f g : Nat → Rat) (n : Nat) :
    sumFirst (fun t => f t + g t) n = sumFirst f n + sumFirst g n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_sub_fn (f g : Nat → Rat) (n : Nat) :
    sumFirst (fun t => f t - g t) n = sumFirst f n - sumFirst g n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_neg (f : Nat → Rat) (n : Nat) :
    sumFirst (fun t => -f t) n = -sumFirst f n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumFirst (fun t => c * f t) n = c * sumFirst f n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_mul_right (f : Nat → Rat) (c : Rat) (n : Nat) :
    sumFirst (fun t => f t * c) n = sumFirst f n * c := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih => simp only [sumFirst, ih]; grind

theorem sumFirst_congr {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t = g t) :
    sumFirst f n = sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumFirst]
      rw [ih (fun t ht => h t (by omega)), h n (by omega)]

theorem sumFirst_le_sumFirst {f g : Nat → Rat} {n : Nat} (h : ∀ t, t < n → f t ≤ g t) :
    sumFirst f n ≤ sumFirst g n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      grind

theorem sumFirst_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ t, t < n → 0 ≤ f t) :
    0 ≤ sumFirst f n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      grind

theorem sumFirst_abs_le_sumFirst {f bound : Nat → Rat} {n : Nat}
    (h : ∀ t, t < n → ratAbs (f t) ≤ bound t) :
    ratAbs (sumFirst f n) ≤ sumFirst bound n := by
  induction n with
  | zero => simp only [sumFirst]; rw [ratAbs_le_iff]; grind
  | succ n ih =>
      simp only [sumFirst]
      have h1 := ih (fun t ht => h t (by omega))
      have h2 := h n (by omega)
      have h3 := ratAbs_tri (sumFirst f n) (f n)
      grind

theorem sumFirst_abs_le {f : Nat → Rat} {B : Rat}
    (hb : ∀ t, ratAbs (f t) ≤ B) (n : Nat) :
    ratAbs (sumFirst f n) ≤ (n : Rat) * B := by
  have h := sumFirst_abs_le_sumFirst (f := f) (bound := fun _ => B) (n := n) (fun t _ => hb t)
  rwa [sumFirst_const] at h

theorem sumFirst_shift (f : Nat → Rat) (n : Nat) :
    sumFirst f (n + 1) = f 0 + sumFirst (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp only [sumFirst]; grind
  | succ m ihm =>
      change sumFirst f (m + 1) + f (m + 1) =
        f 0 + (sumFirst (fun k => f (k + 1)) m + f (m + 1))
      rw [ihm]; grind

theorem sumFirst_swap (f : Nat → Nat → Rat) (m n : Nat) :
    sumFirst (fun i => sumFirst (fun j => f i j) n) m =
    sumFirst (fun j => sumFirst (fun i => f i j) m) n := by
  induction m with
  | zero =>
      simp only [sumFirst]
      have hz : sumFirst (fun _ => (0 : Rat)) n = 0 := by rw [sumFirst_const]; grind
      exact hz.symm
  | succ m ih =>
      simp only [sumFirst, ih, sumFirst_add_fn]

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

/-- Exact factorial over `Nat`. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_dvd_fact {k n : Nat} (h : k ≤ n) : fact k ∣ fact n := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega
      subst hk; exact Nat.dvd_refl _
  | succ n ih =>
      by_cases hkn : k ≤ n
      · exact Nat.dvd_trans (ih hkn) (Nat.dvd_mul_left (fact n) (n + 1))
      · have hk : k = n + 1 := by omega
        subst hk; exact Nat.dvd_refl _

theorem rat_cast_dvd_int {a b : Nat} (hb : 0 < b) (hdvd : b ∣ a) :
    ∃ m : Nat, (a : Rat) / (b : Rat) = (m : Rat) := by
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hb_pos : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  have hb0 : (b : Rat) ≠ 0 := by grind
  have hcast : (a : Rat) = (b : Rat) * (m : Rat) := by rw [hm, Rat.natCast_mul]
  rw [hcast]; grind

/-- Exact binomial coefficients over `Nat`. -/
def natChoose : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Falling factorial `n * (n-1) * ... * (n-k+1)`. -/
def fallFact (n : Nat) : Nat → Nat
  | 0     => 1
  | k + 1 => fallFact n k * (n - k)

theorem natChoose_gt_zero {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          simp only [natChoose]
          rw [ih (by omega), ih (by omega)]

theorem fallFact_mul_fact {n k : Nat} (hkn : k ≤ n) :
    fallFact n k * fact (n - k) = fact n := by
  induction k with
  | zero => simp [fallFact]
  | succ k ih =>
      simp only [fallFact]
      have hprev := ih (by omega)
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfact_step : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        conv => lhs; rw [hsub]
        simp only [fact]
        rw [← hsub]
      rw [Nat.mul_assoc, ← hfact_step, hprev]

theorem natChoose_mul_fact :
    ∀ n k : Nat, natChoose n k * fact k = fallFact n k := by
  intro n
  induction n with
  | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k => simp only [natChoose, fallFact, Nat.zero_sub, Nat.zero_mul, Nat.mul_zero]
  | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
          by_cases hkn : k ≤ n
          · have h1 := ih k
            have h2 := ih (k + 1)
            have hfall : fallFact (n + 1) (k + 1) = (k + 1) * fallFact n k + fallFact n (k + 1) := by
              clear h1 h2
              induction k with
              | zero => simp [fallFact]; omega
              | succ k ihk =>
                  have hprev := ihk (by omega)
                  simp only [fallFact] at hprev ⊢
                  have hsub1 : n + 1 - (k + 1) = n - k := by omega
                  rw [hsub1, hprev, Nat.add_mul]
                  have hsplit : n - k = 1 + (n - (k + 1)) := by omega
                  let B := fallFact n k * (n - k)
                  have hstep1 : fallFact n k * (n - k) * (n - k) = B + B * (n - (k + 1)) := by
                    change B * (n - k) = B + B * (n - (k + 1))
                    conv => lhs; rw [hsplit]
                    rw [Nat.mul_add, Nat.mul_one]
                  have hstep2 : (k + 1) * fallFact n k * (n - k) = (k + 1) * B :=
                    Nat.mul_assoc (k + 1) (fallFact n k) (n - k)
                  have hstep3 : (k + 1) * B + B = (k + 2) * B := by
                    have h2' : k + 2 = (k + 1) + 1 := by omega
                    conv => rhs; rw [h2', Nat.succ_mul]
                  rw [hstep1, hstep2]
                  change (k + 1) * B + (B + B * (n - (k + 1))) = (k + 2) * B + B * (n - (k + 1))
                  rw [← Nat.add_assoc, hstep3]
            simp only [natChoose, fact]
            rw [Nat.add_mul, hfall, ← h2]
            have hstep : natChoose n k * ((k + 1) * fact k) = (k + 1) * (natChoose n k * fact k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (natChoose n k) (k + 1), Nat.mul_assoc]
            rw [hstep, h1]
            simp only [fact]
          · have hfall0 : ∀ a b : Nat, a < b → fallFact a b = 0 := by
              intro a b
              induction b with
              | zero => intro h; omega
              | succ b ihb =>
                  intro h
                  by_cases hab : a < b
                  · simp only [fallFact, ihb hab, Nat.zero_mul]
                  · have heq : a = b := by omega
                    subst heq; simp only [fallFact, Nat.sub_self, Nat.mul_zero]
            rw [natChoose_gt_zero (by omega), hfall0 (n + 1) (k + 1) (by omega)]
            simp

theorem natChoose_mul_facts {n k : Nat} (hkn : k ≤ n) :
    natChoose n k * fact k * fact (n - k) = fact n := by
  rw [natChoose_mul_fact, fallFact_mul_fact hkn]

theorem natChoose_div_fact_eq {n j : Nat} (hjn : j ≤ n) :
    ((natChoose n j : Nat) : Rat) / (fact n : Rat) =
      ((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact (n - j) : Rat)) := by
  have hmul := natChoose_mul_facts hjn
  have hcast : ((natChoose n j : Nat) : Rat) * (fact j : Rat) * (fact (n - j) : Rat) = (fact n : Rat) := by
    have := congrArg (fun a : Nat => (a : Rat)) hmul
    simpa only [Rat.natCast_mul] using this
  have hfn : (fact n : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos n); grind
  have hfj : (fact j : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos j); grind
  have hfnj : (fact (n - j) : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos (n - j)); grind
  grind

-- =====================================================================
-- 2. FULL QUATERNION ALGEBRA OVER `ℚ` & UNIFIED UNIT-MOTION MAP `qExp`
-- =====================================================================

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

/-- Exact finite quaternion sum `∑_{k = 0}^{n - 1} f(k)`. -/
def qSumFirst (f : Nat → QuatQ) : Nat → QuatQ
  | 0     => qZero
  | n + 1 => qAdd (qSumFirst f n) (f n)

theorem qSumFirst_w (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).w = sumFirst (fun k => (f k).w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_x (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).x = sumFirst (fun k => (f k).x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_y (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).y = sumFirst (fun k => (f k).y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_z (f : Nat → QuatQ) (n : Nat) :
    (qSumFirst f n).z = sumFirst (fun k => (f k).z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qSumFirst, qAdd, sumFirst, ih]

theorem qSumFirst_add (f : Nat → QuatQ) (a b : Nat) :
    qSumFirst f (a + b) = qAdd (qSumFirst f a) (qSumFirst (fun t => f (a + t)) b) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_add]

theorem qSumFirst_add_fn (f g : Nat → QuatQ) (n : Nat) :
    qSumFirst (fun k => qAdd (f k) (g k)) n = qAdd (qSumFirst f n) (qSumFirst g n) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_add_fn]

theorem qSumFirst_congr {f g : Nat → QuatQ} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    qSumFirst f n = qSumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [qSumFirst]
      rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem qSumFirst_shift (f : Nat → QuatQ) (n : Nat) :
    qSumFirst f (n + 1) = qAdd (f 0) (qSumFirst (fun k => f (k + 1)) n) := by
  ext <;> simp [qAdd, qSumFirst_w, qSumFirst_x, qSumFirst_y, qSumFirst_z, sumFirst_shift]

theorem qSumFirst_mul_left (a : QuatQ) (f : Nat → QuatQ) (n : Nat) :
    qMul a (qSumFirst f n) = qSumFirst (fun k => qMul a (f k)) n := by
  induction n with
  | zero => simp [qSumFirst, qMul_zero_right]
  | succ n ih => simp only [qSumFirst, qMul_add_right, ih]

theorem qSumFirst_mul_right (f : Nat → QuatQ) (a : QuatQ) (n : Nat) :
    qMul (qSumFirst f n) a = qSumFirst (fun k => qMul (f k) a) n := by
  induction n with
  | zero => simp [qSumFirst, qMul_zero_left]
  | succ n ih => simp only [qSumFirst, qMul_add_left, ih]

theorem qSumFirst_conj (f : Nat → QuatQ) (n : Nat) :
    qConj (qSumFirst f n) = qSumFirst (fun k => qConj (f k)) n := by
  induction n with
  | zero => exact qConj_qZero
  | succ n ih => simp only [qSumFirst, qConj_add, ih]

/-- **Commuting Quaternion Binomial Theorem:**
    Whenever `A` and `B` commute (`A·B = B·A`), `(A + B)^n = ∑_{j=0}^n C(n, j) A^j B^{n-j}`. -/
theorem qPow_add_comm {A B : QuatQ} (hcomm : qMul A B = qMul B A) (n : Nat) :
    qPow (qAdd A B) n =
      qSumFirst (fun j => qScale ((natChoose n j : Nat) : Rat)
        (qMul (qPow A j) (qPow B (n - j)))) (n + 1) := by
  induction n with
  | zero =>
      simp [qPow, qSumFirst, natChoose, qAdd_zero_left, qScale_one, qMul_one_left]
  | succ n ih =>
      rw [qPow_succ, ih, qMul_add_right, qSumFirst_mul_right, qSumFirst_mul_right]
      have htermA :
          qSumFirst (fun j => qMul (qScale ((natChoose n j : Nat) : Rat)
            (qMul (qPow A j) (qPow B (n - j)))) A) (n + 1) =
          qSumFirst (fun j => qScale ((natChoose n j : Nat) : Rat)
            (qMul (qPow A (j + 1)) (qPow B (n - j)))) (n + 1) := by
        apply qSumFirst_congr
        intro j _
        rw [qMul_scale_left, qMul_assoc, qPow_comm_right hcomm.symm (n - j), ← qMul_assoc, ← qPow_succ]
      have htermB :
          qSumFirst (fun j => qMul (qScale ((natChoose n j : Nat) : Rat)
            (qMul (qPow A j) (qPow B (n - j)))) B) (n + 1) =
          qSumFirst (fun j => qScale ((natChoose n j : Nat) : Rat)
            (qMul (qPow A j) (qPow B (n + 1 - j)))) (n + 1) := by
        apply qSumFirst_congr
        intro j hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [qMul_scale_left, qMul_assoc, ← qPow_succ, ← hsub]
      rw [htermA, htermB]
      conv => rhs; rw [qSumFirst_shift _ (n + 1)]
      conv => lhs; rhs; rw [qSumFirst_shift _ n]
      have hpad :
          qSumFirst (fun j => qScale ((natChoose n (j + 1) : Nat) : Rat)
            (qMul (qPow A (j + 1)) (qPow B (n + 1 - (j + 1))))) n =
          qSumFirst (fun j => qScale ((natChoose n (j + 1) : Nat) : Rat)
            (qMul (qPow A (j + 1)) (qPow B (n + 1 - (j + 1))))) (n + 1) := by
        change qSumFirst _ n = qAdd (qSumFirst _ n)
          (qScale ((natChoose n (n + 1) : Nat) : Rat) (qMul (qPow A (n + 1)) (qPow B (n + 1 - (n + 1)))))
        rw [natChoose_gt_zero (n := n) (k := n + 1) (by omega)]
        have hz : ((0 : Nat) : Rat) = 0 := rfl
        rw [hz, qScale_zero, qAdd_zero_right]
      have hmid :
          qAdd (qSumFirst (fun j => qScale ((natChoose n j : Nat) : Rat)
            (qMul (qPow A (j + 1)) (qPow B (n - j)))) (n + 1))
            (qSumFirst (fun j => qScale ((natChoose n (j + 1) : Nat) : Rat)
              (qMul (qPow A (j + 1)) (qPow B (n + 1 - (j + 1))))) n) =
          qSumFirst (fun j => qScale ((natChoose (n + 1) (j + 1) : Nat) : Rat)
            (qMul (qPow A (j + 1)) (qPow B (n + 1 - (j + 1))))) (n + 1) := by
        rw [hpad, ← qSumFirst_add_fn]
        apply qSumFirst_congr
        intro j _
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hsub]
        simp only [natChoose, Rat.natCast_add, qScale_add]
      have h0 :
          qScale ((natChoose n 0 : Nat) : Rat) (qMul (qPow A 0) (qPow B (n + 1 - 0))) =
          qScale ((natChoose (n + 1) 0 : Nat) : Rat) (qMul (qPow A 0) (qPow B (n + 1 - 0))) := by
        simp [natChoose]
      rw [h0]
      -- Rearrange `X + (Y + Z) = Y + (X + Z)`:
      rw [← qAdd_assoc, qAdd_comm (qSumFirst _ (n + 1)), qAdd_assoc, hmid]

/-- Exact real exponential partial sum `∑_{k=0}^N x^k / k!`. -/
def expSeries (x : Rat) (N : Nat) : Rat :=
  sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)

/-- Exact rational cosine Taylor partial sum `∑_{m=0}^N (-1)^m t^{2m} / (2m)!`. -/
def cosSeries (t : Rat) (N : Nat) : Rat :=
  sumFirst (fun m => (if m % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * m) / (fact (2 * m) : Rat)) (N + 1)

/-- Exact rational sine Taylor partial sum `∑_{m=0}^N (-1)^m t^{2m+1} / (2m+1)!`. -/
def sinSeries (t : Rat) (N : Nat) : Rat :=
  sumFirst (fun m => (if m % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * m + 1) / (fact (2 * m + 1) : Rat)) (N + 1)

/-- Axis-aligned spin exponential approximation `cos_N(t)·1 + sin_N(t)·ω`. -/
def qExpSeries (ω : QuatQ) (t : Rat) (N : Nat) : QuatQ :=
  qAdd (qScale (cosSeries t N) qOne) (qScale (sinSeries t N) ω)

/-- **THE ONE UNIFIED UNIT-MOTION OPERATOR ON ALL OF `ℍ`:**
    `qExp Ω N = ∑_{k=0}^N Ω^k / k!`.
    - Along the real axis `Ω = x·1`: gives real scaling `expSeries x N`.
    - Along ANY pure imaginary axis `Ω = t·ω̂` (`ω̂² = -1`): gives pure unit-circle
      rotation `cos_N(t)·1 + sin_N(t)·ω̂` with ZERO explosion (`‖exp(t ω̂)‖² = 1`)! -/
def qExp (Ω : QuatQ) (N : Nat) : QuatQ :=
  qSumFirst (fun k => qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)) (N + 1)

theorem qExp_zero_gen (N : Nat) : qExp qZero N = qOne := by
  induction N with
  | zero =>
      ext <;> simp [qExp, qSumFirst, qPow, fact, qAdd, qScale, qOne, qZero] <;> grind
  | succ N ih =>
      change qAdd (qExp qZero N) (qScale ((1 : Rat) / (fact (N + 1) : Rat)) (qPow qZero (N + 1))) = qOne
      rw [ih]
      have hpow0 : qPow qZero (N + 1) = qZero := by rw [qPow_succ, qMul_zero_right]
      rw [hpow0, qScale_qZero, qAdd_zero_right]

theorem qExp_conj (Ω : QuatQ) (N : Nat) :
    qConj (qExp Ω N) = qExp (qConj Ω) N := by
  unfold qExp
  rw [qSumFirst_conj]
  apply qSumFirst_congr
  intro k _
  rw [qConj_scale, qConj_qPow]

/-- **Theorem 2a (Real-Axis Lens):** Restricting unit motion `qExp` to the 1D real axis
    `Ω = x · 1` recovers `expSeries x N` identically. -/
theorem qExp_real (x : Rat) (N : Nat) :
    qExp (qScale x qOne) N = qScale (expSeries x N) qOne := by
  unfold qExp expSeries
  ext
  · rw [qSumFirst_w]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).w =
        sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1) := by simp [qScale, qOne]
    rw [hrhs]
    apply sumFirst_congr
    intro k _
    rw [qPow_real]
    simp only [qScale, qOne]; grind
  · rw [qSumFirst_x]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).x = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).x) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind
  · rw [qSumFirst_y]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).y = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).y) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind
  · rw [qSumFirst_z]
    have hrhs : (qScale (sumFirst (fun k => ratPow x k / (fact k : Rat)) (N + 1)) qOne).z = 0 := by
      simp [qScale, qOne]
    rw [hrhs]
    have hz : sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale x qOne) k)).z) (N + 1) =
        sumFirst (fun _ => (0 : Rat)) (N + 1) := by
      apply sumFirst_congr; intro k _; rw [qPow_real]; simp [qScale, qOne]
    rw [hz, sumFirst_const]; grind

/-- **Theorem 2b (Exact Euler Formula on ALL of `S² ⊂ Im(ℍ)`):**
    Along ANY pure imaginary unit axis `ω̂` (`ω̂.w = 0, ‖ω̂‖² = 1`), the EXACT SAME
    operator `qExp` reduces identically to `cos_N(t)·1 + sin_N(t)·ω̂`! -/
theorem qExp_pureUnitIm {ω : QuatQ} (hω : IsPureUnitIm ω) (t : Rat) (N : Nat) :
    qExp (qScale t ω) (2 * N + 1) = qExpSeries ω t N := by
  induction N with
  | zero =>
      unfold qExp qExpSeries cosSeries sinSeries
      simp only [qSumFirst, sumFirst, qPow, ratPow, fact, qMul_one_left, qAdd_zero_left]
      ext <;> simp [qAdd, qScale, qOne, hω.1] <;> grind
  | succ N ih =>
      have hstep : qExp (qScale t ω) (2 * (N + 1) + 1) =
          qAdd (qAdd (qExp (qScale t ω) (2 * N + 1))
            (qScale ((1 : Rat) / (fact (2 * (N + 1)) : Rat)) (qPow (qScale t ω) (2 * (N + 1)))))
            (qScale ((1 : Rat) / (fact (2 * (N + 1) + 1) : Rat)) (qPow (qScale t ω) (2 * (N + 1) + 1))) := by
        unfold qExp
        have hidx : 2 * (N + 1) + 1 + 1 = ((2 * N + 1 + 1) + 1) + 1 := by omega
        rw [hidx]
        change qAdd (qAdd (qSumFirst _ (2 * N + 1 + 1)) _) _ = _
        have h1 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
        have h2 : 2 * N + 1 + 1 + 1 = 2 * (N + 1) + 1 := by omega
        rw [h1, h2]
      rw [hstep, ih, qPow_scale, qPow_scale, qPow_pureUnitIm_even hω (N + 1), qPow_pureUnitIm_odd hω (N + 1)]
      have hcos : cosSeries t (N + 1) = cosSeries t N +
          (if (N + 1) % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * (N + 1)) / (fact (2 * (N + 1)) : Rat) := rfl
      have hsin : sinSeries t (N + 1) = sinSeries t N +
          (if (N + 1) % 2 = 0 then (1 : Rat) else -1) * ratPow t (2 * (N + 1) + 1) / (fact (2 * (N + 1) + 1) : Rat) := rfl
      unfold qExpSeries
      rw [hcos, hsin]
      ext <;> simp [qAdd, qScale, qOne, hω.1] <;> grind

theorem cosSeries_zero (N : Nat) : cosSeries 0 N = 1 := by
  induction N with
  | zero => simp [cosSeries, sumFirst, ratPow, fact]; grind
  | succ N ih =>
      change cosSeries 0 N +
        (if (N + 1) % 2 = 0 then (1 : Rat) else -1) * ratPow 0 (2 * (N + 1)) / (fact (2 * (N + 1)) : Rat) = 1
      rw [ih, ratPow_zero_left (by omega)]
      grind

theorem sinSeries_zero (N : Nat) : sinSeries 0 N = 0 := by
  induction N with
  | zero => simp [sinSeries, sumFirst, ratPow, fact]; grind
  | succ N ih =>
      change sinSeries 0 N +
        (if (N + 1) % 2 = 0 then (1 : Rat) else -1) * ratPow 0 (2 * (N + 1) + 1) / (fact (2 * (N + 1) + 1) : Rat) = 0
      rw [ih, ratPow_zero_left (by omega)]
      grind

theorem cosSeries_neg (t : Rat) (N : Nat) : cosSeries (-t) N = cosSeries t N := by
  unfold cosSeries
  apply sumFirst_congr
  intro m _
  rw [ratPow_neg]
  have hev : (2 * m) % 2 = 0 := by omega
  simp only [hev, ite_true]
  grind

theorem sinSeries_neg (t : Rat) (N : Nat) : sinSeries (-t) N = -sinSeries t N := by
  unfold sinSeries
  rw [← sumFirst_neg]
  apply sumFirst_congr
  intro m _
  rw [ratPow_neg]
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ite_false]
  grind

-- =====================================================================
-- 3. CAUCHY CONTINUUM, CONVERGENCE OF `qExp`, & COMMUTING MOTION LAW
-- =====================================================================

/-- Cauchy sequence predicate over `Rat` (zero axioms, zero Mathlib). -/
def IsCauchy (seq : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ratAbs (seq m - seq n) ≤ ε

/-- Exact Cauchy real equality `lim (a_n - b_n) = 0`. -/
def CauchyEq (a b : Nat → Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (a n - b n) ≤ ε

/-- Quaternion Cauchy convergence (all 4 components Cauchy). -/
def QCauchy (seq : Nat → QuatQ) : Prop :=
  IsCauchy (fun n => (seq n).w) ∧ IsCauchy (fun n => (seq n).x) ∧
  IsCauchy (fun n => (seq n).y) ∧ IsCauchy (fun n => (seq n).z)

/-- Quaternion Cauchy equality (all 4 components equivalent). -/
def QCauchyEq (a b : Nat → QuatQ) : Prop :=
  CauchyEq (fun n => (a n).w) (fun n => (b n).w) ∧
  CauchyEq (fun n => (a n).x) (fun n => (b n).x) ∧
  CauchyEq (fun n => (a n).y) (fun n => (b n).y) ∧
  CauchyEq (fun n => (a n).z) (fun n => (b n).z)

theorem isCauchy_const (c : Rat) : IsCauchy (fun _ => c) := by
  intro ε hε; refine ⟨0, fun _ _ _ _ => ?_⟩; rw [ratAbs_le_iff]; grind

theorem cauchyEq_refl (a : Nat → Rat) : CauchyEq a a := by
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩; rw [ratAbs_le_iff]; grind

theorem cauchyEq_symm {a b : Nat → Rat} (h : CauchyEq a b) : CauchyEq b a := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [ratAbs_sub_comm]
  exact hN n hn

theorem cauchyEq_trans {a b c : Nat → Rat} (hab : CauchyEq a b) (hbc : CauchyEq b c) :
    CauchyEq a c := by
  intro ε hε
  rcases hab (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hbc (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a n - c n = (a n - b n) + (b n - c n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a n - b n) (b n - c n)
  grind

theorem cauchyEq_const_eq {c₁ c₂ : Rat} (h : CauchyEq (fun _ => c₁) (fun _ => c₂)) :
    c₁ = c₂ := by
  apply Decidable.byContradiction
  intro hne
  have hpos : 0 < ratAbs (c₁ - c₂) := by unfold ratAbs; split <;> grind
  rcases h (ratAbs (c₁ - c₂) / 2) (by grind) with ⟨N, hN⟩
  have hb := hN N (Nat.le_refl N)
  grind

theorem cauchyEq_of_cauchy_eq {a b : Nat → Rat} (ha : IsCauchy a) (heq : CauchyEq a b) :
    IsCauchy b := by
  intro ε hε
  rcases ha (ε / 3) (by grind) with ⟨N₁, hN₁⟩
  rcases heq (ε / 3) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have h1 := hN₂ m (Nat.le_trans (Nat.le_max_right _ _) hm)
  have h2 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h3 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : b m - b n = (-(a m - b m)) + ((a m - a n) + (a n - b n)) := by grind
  rw [hsp]
  have t1 := ratAbs_tri (-(a m - b m)) ((a m - a n) + (a n - b n))
  have t2 := ratAbs_tri (a m - a n) (a n - b n)
  rw [ratAbs_neg] at t1
  grind

theorem isCauchy_bounded {a : Nat → Rat} (ha : IsCauchy a) :
    ∃ M : Rat, 0 < M ∧ ∀ n : Nat, ratAbs (a n) ≤ M := by
  rcases ha 1 (by grind) with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ B : Rat, 0 < B ∧ ∀ j : Nat, j ≤ k → ratAbs (a j) ≤ B := by
    intro k
    induction k with
    | zero =>
        refine ⟨ratAbs (a 0) + 1, by have := ratAbs_nonneg (a 0); grind, fun j hj => ?_⟩
        have : j = 0 := by omega
        subst this; grind
    | succ k ih =>
        rcases ih with ⟨B, hB, hBk⟩
        refine ⟨B + ratAbs (a (k + 1)), by have := ratAbs_nonneg (a (k + 1)); grind, fun j hj => ?_⟩
        by_cases hjk : j ≤ k
        · have := hBk j hjk; have := ratAbs_nonneg (a (k + 1)); grind
        · have : j = k + 1 := by omega
          subst this; grind
  rcases hfin N with ⟨B, hB, hBN⟩
  refine ⟨B + 1, by grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := hBN n hn; grind
  · have h1 := hN n N (by omega) (Nat.le_refl N)
    have h2 := hBN N (Nat.le_refl N)
    have hsp : a n = (a n - a N) + a N := by grind
    rw [hsp]
    have htri := ratAbs_tri (a n - a N) (a N)
    grind

theorem cauchyEq_add {a₁ b₁ a₂ b₂ : Nat → Rat}
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n + a₂ n) (fun n => b₁ n + b₂ n) := by
  intro ε hε
  rcases h1 (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a₁ n + a₂ n - (b₁ n + b₂ n) = (a₁ n - b₁ n) + (a₂ n - b₂ n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n - b₁ n) (a₂ n - b₂ n)
  grind

theorem cauchyEq_sub {a₁ b₁ a₂ b₂ : Nat → Rat}
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n - a₂ n) (fun n => b₁ n - b₂ n) := by
  intro ε hε
  rcases h1 (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases h2 (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have d1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a₁ n - a₂ n - (b₁ n - b₂ n) = (a₁ n - b₁ n) + (-(a₂ n - b₂ n)) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n - b₁ n) (-(a₂ n - b₂ n))
  rw [ratAbs_neg] at htri
  grind

theorem cauchyEq_neg {a b : Nat → Rat} (h : CauchyEq a b) :
    CauchyEq (fun n => -a n) (fun n => -b n) := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : -a n - -b n = -(a n - b n) := by grind
  rw [hsp, ratAbs_neg]
  exact hN n hn

theorem cauchyEq_mul_const_left (c : Rat) {a b : Nat → Rat} (h : CauchyEq a b) :
    CauchyEq (fun n => c * a n) (fun n => c * b n) := by
  intro ε hε
  let M : Rat := ratAbs c + 1
  have hM : 0 < M := by have := ratAbs_nonneg c; simp only [M]; grind
  rcases h (ε / M) (rat_div_pos hε hM) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hsp : c * a n - c * b n = c * (a n - b n) := by grind
  rw [hsp, ratAbs_mul]
  have h1 := hN n hn
  have h2 := rat_mul_le_mul (ratAbs_nonneg c) (ratAbs_nonneg _) (by simp only [M]; grind : ratAbs c ≤ M) h1
  have hne : M ≠ 0 := by grind
  have h3 : M * (ε / M) = ε := by grind
  grind

theorem cauchyEq_mul {a₁ b₁ a₂ b₂ : Nat → Rat}
    (ha₁ : IsCauchy a₁) (hb₂ : IsCauchy b₂)
    (h1 : CauchyEq a₁ b₁) (h2 : CauchyEq a₂ b₂) :
    CauchyEq (fun n => a₁ n * a₂ n) (fun n => b₁ n * b₂ n) := by
  rcases isCauchy_bounded ha₁ with ⟨M₁, hM₁, hbd₁⟩
  rcases isCauchy_bounded hb₂ with ⟨M₂, hM₂, hbd₂⟩
  intro ε hε
  rcases h2 (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases h1 (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have hsp : a₁ n * a₂ n - b₁ n * b₂ n = a₁ n * (a₂ n - b₂ n) + (a₁ n - b₁ n) * b₂ n := by grind
  rw [hsp]
  have htri := ratAbs_tri (a₁ n * (a₂ n - b₂ n)) ((a₁ n - b₁ n) * b₂ n)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have d2 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d1 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have p1 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (hbd₁ n) d2
  have p2 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) d1 (hbd₂ n)
  have hne1 : M₁ ≠ 0 := by grind
  have hne2 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind

theorem isCauchy_add {a b : Nat → Rat} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (fun n => a n + b n) := by
  intro ε hε
  rcases ha (ε / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hb (ε / 2) (by grind) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have hsp : (a m + b m) - (a n + b n) = (a m - a n) + (b m - b n) := by grind
  rw [hsp]
  have htri := ratAbs_tri (a m - a n) (b m - b n)
  have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  grind

theorem isCauchy_mul_const (c : Rat) {a : Nat → Rat} (ha : IsCauchy a) :
    IsCauchy (fun n => c * a n) := by
  intro ε hε
  let M : Rat := ratAbs c + 1
  have hM : 0 < M := by have := ratAbs_nonneg c; simp only [M]; grind
  rcases ha (ε / M) (rat_div_pos hε hM) with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hsp : c * a m - c * a n = c * (a m - a n) := by grind
  rw [hsp, ratAbs_mul]
  have h1 := hN m n hm hn
  have h2 := rat_mul_le_mul (ratAbs_nonneg c) (ratAbs_nonneg _) (by simp only [M]; grind : ratAbs c ≤ M) h1
  have hne : M ≠ 0 := by grind
  have h3 : M * (ε / M) = ε := by grind
  grind

theorem isCauchy_mul {a b : Nat → Rat} (ha : IsCauchy a) (hb : IsCauchy b) :
    IsCauchy (fun n => a n * b n) := by
  rcases isCauchy_bounded ha with ⟨M₁, hM₁, hbd₁⟩
  rcases isCauchy_bounded hb with ⟨M₂, hM₂, hbd₂⟩
  intro ε hε
  rcases hb (ε / (2 * M₁)) (rat_div_pos hε (by grind)) with ⟨N₁, hN₁⟩
  rcases ha (ε / (2 * M₂)) (rat_div_pos hε (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨Nat.max N₁ N₂, fun m n hm hn => ?_⟩
  have hsp : a m * b m - a n * b n = a m * (b m - b n) + (a m - a n) * b n := by grind
  rw [hsp]
  have htri := ratAbs_tri (a m * (b m - b n)) ((a m - a n) * b n)
  rw [ratAbs_mul, ratAbs_mul] at htri
  have d2 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have d1 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have p1 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (hbd₁ m) d2
  have p2 := rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) d1 (hbd₂ n)
  have hne1 : M₁ ≠ 0 := by grind
  have hne2 : M₂ ≠ 0 := by grind
  have c1 : M₁ * (ε / (2 * M₁)) = ε / 2 := by grind
  have c2 : (ε / (2 * M₂)) * M₂ = ε / 2 := by grind
  grind

theorem qcauchy_const (q : QuatQ) : QCauchy (fun _ => q) :=
  ⟨isCauchy_const q.w, isCauchy_const q.x, isCauchy_const q.y, isCauchy_const q.z⟩

theorem qcauchyEq_refl (a : Nat → QuatQ) : QCauchyEq a a :=
  ⟨cauchyEq_refl _, cauchyEq_refl _, cauchyEq_refl _, cauchyEq_refl _⟩

theorem qcauchyEq_symm {a b : Nat → QuatQ} (h : QCauchyEq a b) : QCauchyEq b a :=
  ⟨cauchyEq_symm h.1, cauchyEq_symm h.2.1, cauchyEq_symm h.2.2.1, cauchyEq_symm h.2.2.2⟩

theorem qcauchyEq_trans {a b c : Nat → QuatQ} (h1 : QCauchyEq a b) (h2 : QCauchyEq b c) :
    QCauchyEq a c :=
  ⟨cauchyEq_trans h1.1 h2.1, cauchyEq_trans h1.2.1 h2.2.1,
   cauchyEq_trans h1.2.2.1 h2.2.2.1, cauchyEq_trans h1.2.2.2 h2.2.2.2⟩

theorem qcauchyEq_conj {a b : Nat → QuatQ} (h : QCauchyEq a b) :
    QCauchyEq (fun n => qConj (a n)) (fun n => qConj (b n)) :=
  ⟨h.1, cauchyEq_neg h.2.1, cauchyEq_neg h.2.2.1, cauchyEq_neg h.2.2.2⟩

theorem qcauchyEq_mul {a₁ b₁ a₂ b₂ : Nat → QuatQ}
    (ha₁ : QCauchy a₁) (hb₂ : QCauchy b₂)
    (h1 : QCauchyEq a₁ b₁) (h2 : QCauchyEq a₂ b₂) :
    QCauchyEq (fun n => qMul (a₁ n) (a₂ n)) (fun n => qMul (b₁ n) (b₂ n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qMul]
    exact cauchyEq_sub (cauchyEq_sub (cauchyEq_sub
      (cauchyEq_mul ha₁.1 hb₂.1 h1.1 h2.1) (cauchyEq_mul ha₁.2.1 hb₂.2.1 h1.2.1 h2.2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.2.1 h1.2.2.1 h2.2.2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.2.2 h1.2.2.2 h2.2.2.2)
  · simp only [qMul]
    exact cauchyEq_sub (cauchyEq_add (cauchyEq_add
      (cauchyEq_mul ha₁.1 hb₂.2.1 h1.1 h2.2.1) (cauchyEq_mul ha₁.2.1 hb₂.1 h1.2.1 h2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.2.2 h1.2.2.1 h2.2.2.2))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.2.1 h1.2.2.2 h2.2.2.1)
  · simp only [qMul]
    exact cauchyEq_add (cauchyEq_add (cauchyEq_sub
      (cauchyEq_mul ha₁.1 hb₂.2.2.1 h1.1 h2.2.2.1) (cauchyEq_mul ha₁.2.1 hb₂.2.2.2 h1.2.1 h2.2.2.2))
      (cauchyEq_mul ha₁.2.2.1 hb₂.1 h1.2.2.1 h2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.2.1 h1.2.2.2 h2.2.1)
  · simp only [qMul]
    exact cauchyEq_add (cauchyEq_sub (cauchyEq_add
      (cauchyEq_mul ha₁.1 hb₂.2.2.2 h1.1 h2.2.2.2) (cauchyEq_mul ha₁.2.1 hb₂.2.2.1 h1.2.1 h2.2.2.1))
      (cauchyEq_mul ha₁.2.2.1 hb₂.2.1 h1.2.2.1 h2.2.1))
      (cauchyEq_mul ha₁.2.2.2 hb₂.1 h1.2.2.2 h2.1)

/-- Tail decay `B^(2B + k) / (2B + k)! ≤ (B^(2B)/(2B)!) * (1/2)^k`. -/
theorem abs_pow_div_fact_decay (B : Nat) :
    ∀ k : Nat, ratPow (B : Rat) (2 * B + k) / (fact (2 * B + k) : Rat) ≤
      (ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat)) * pow2Inv k := by
  intro k
  induction k with
  | zero => simp only [Nat.add_zero, pow2Inv_zero]; grind
  | succ k ih =>
      rw [pow2Inv_succ]
      have hidx : 2 * B + (k + 1) = (2 * B + k) + 1 := by omega
      rw [hidx, ratPow_succ, fact, Rat.natCast_mul]
      have hstep :
          ratPow (B : Rat) (2 * B + k) * (B : Rat) / (((2 * B + k + 1 : Nat) : Rat) * (fact (2 * B + k) : Rat)) =
          (ratPow (B : Rat) (2 * B + k) / (fact (2 * B + k) : Rat)) *
            ((B : Rat) / ((2 * B + k + 1 : Nat) : Rat)) := by
        have hne1 : ((2 * B + k + 1 : Nat) : Rat) ≠ 0 := by
          have := Rat.natCast_pos.mpr (Nat.succ_pos (2 * B + k)); grind
        have hne2 : (fact (2 * B + k) : Rat) ≠ 0 := by
          have := Rat.natCast_pos.mpr (fact_pos (2 * B + k)); grind
        grind
      rw [hstep]
      have hhalf : (B : Rat) / ((2 * B + k + 1 : Nat) : Rat) ≤ 1 / 2 := by
        have hpos : (0 : Rat) < ((2 * B + k + 1 : Nat) : Rat) :=
          Rat.natCast_pos.mpr (Nat.succ_pos _)
        have hnat : 2 * B ≤ 2 * B + k + 1 := by omega
        have hrat : (2 : Rat) * (B : Rat) ≤ ((2 * B + k + 1 : Nat) : Rat) := by
          have h := Rat.natCast_le_natCast.mpr hnat
          rw [Rat.natCast_mul] at h; exact h
        exact (rat_div_le_iff hpos).mpr (by grind)
      have hnn1 : 0 ≤ ratPow (B : Rat) (2 * B + k) / (fact (2 * B + k) : Rat) :=
        rat_div_nonneg (ratPow_nonneg Rat.natCast_nonneg _) (Rat.natCast_pos.mpr (fact_pos _))
      have hnn2 : 0 ≤ (B : Rat) / ((2 * B + k + 1 : Nat) : Rat) :=
        rat_div_nonneg Rat.natCast_nonneg (Rat.natCast_pos.mpr (Nat.succ_pos _))
      have hmul := rat_mul_le_mul hnn1 hnn2 ih hhalf
      grind

theorem sum_pow2Inv_tail (k d : Nat) :
    sumFirst (fun j => pow2Inv (k + j)) d ≤ 2 * pow2Inv k := by
  have hclosed : ∀ n : Nat,
      sumFirst (fun j => pow2Inv (k + j)) n = 2 * pow2Inv k - 2 * pow2Inv (k + n) := by
    intro n
    induction n with
    | zero => simp [sumFirst]; grind
    | succ n ih =>
        simp only [sumFirst, ih]
        have h1 : pow2Inv (k + (n + 1)) = pow2Inv (k + n) / 2 := by
          have heq : k + (n + 1) = (k + n) + 1 := by omega
          rw [heq, pow2Inv_succ]
        rw [h1]; grind
  rw [hclosed]
  have hp := pow2Inv_pos (k + d)
  grind

/-- Any sequence of partial sums `∑_{k=0}^N a_k` dominated by `B^k / k!` is Cauchy! -/
theorem cauchy_of_exp_dominated {a : Nat → Rat} {B : Nat}
    (hdom : ∀ k : Nat, ratAbs (a k) ≤ ratPow (B : Rat) k / (fact k : Rat)) :
    IsCauchy (fun N => sumFirst a (N + 1)) := by
  intro ε hε
  let C : Rat := 2 * (ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat)) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat) :=
      rat_div_nonneg (ratPow_nonneg (Rat.natCast_nonneg (a := B)) (2 * B))
        (Rat.natCast_pos.mpr (fact_pos (2 * B)))
    simp only [C]; grind
  rcases exists_pow2Inv_le (ε / C) (rat_div_pos hε hC_pos) with ⟨K, hK⟩
  refine ⟨2 * B + K, fun m n hm hn => ?_⟩
  have hdiff : ∀ p q : Nat, 2 * B + K ≤ p → p ≤ q →
      ratAbs (sumFirst a (q + 1) - sumFirst a (p + 1)) ≤ ε := by
    intro p q hp hpq
    have hsp : q + 1 = (p + 1) + (q - p) := by omega
    rw [hsp, sumFirst_add]
    have hsub : sumFirst a (p + 1) + sumFirst (fun j => a (p + 1 + j)) (q - p) - sumFirst a (p + 1) =
        sumFirst (fun j => a (p + 1 + j)) (q - p) := by grind
    rw [hsub]
    have hterm : ∀ j, j < q - p →
        ratAbs (a (p + 1 + j)) ≤
        (ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat)) * pow2Inv (K + j) := by
      intro j _
      have hd := hdom (p + 1 + j)
      have hshift : p + 1 + j = 2 * B + ((p + 1 - 2 * B) + j) := by omega
      rw [hshift] at hd
      have hdec := abs_pow_div_fact_decay B ((p + 1 - 2 * B) + j)
      have hpow_mono : pow2Inv ((p + 1 - 2 * B) + j) ≤ pow2Inv (K + j) := by
        have hanti : ∀ u v : Nat, u ≤ v → pow2Inv v ≤ pow2Inv u := by
          intro u v huv
          have hsp' : v = u + (v - u) := by omega
          rw [hsp']
          induction (v - u) with
          | zero => simp
          | succ d ihd =>
              have : u + (d + 1) = (u + d) + 1 := by omega
              rw [this, pow2Inv_succ]; have := pow2Inv_pos (u + d); grind
        exact hanti _ _ (by omega)
      have hcoef_nn := rat_div_nonneg (ratPow_nonneg (Rat.natCast_nonneg (a := B)) (2 * B))
        (Rat.natCast_pos.mpr (fact_pos (2 * B)))
      have hmul := Rat.mul_le_mul_of_nonneg_left hpow_mono hcoef_nn
      grind
    have hsum1 := sumFirst_abs_le_sumFirst hterm
    rw [sumFirst_mul_left] at hsum1
    have hcoef_nn := rat_div_nonneg (ratPow_nonneg (Rat.natCast_nonneg (a := B)) (2 * B))
      (Rat.natCast_pos.mpr (fact_pos (2 * B)))
    have hsum2 := Rat.mul_le_mul_of_nonneg_left (sum_pow2Inv_tail K (q - p)) hcoef_nn
    have hC_le : (ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat)) * (2 * pow2Inv K) ≤ C * pow2Inv K := by
      have hp' := pow2Inv_pos K
      have hle : 2 * (ratPow (B : Rat) (2 * B) / (fact (2 * B) : Rat)) ≤ C := by simp only [C]; grind
      have hm' := Rat.mul_le_mul_of_nonneg_right hle (by grind : 0 ≤ pow2Inv K)
      grind
    have hK_mul : C * pow2Inv K ≤ ε := by
      have hm' := Rat.mul_le_mul_of_nonneg_left hK (by grind : 0 ≤ C)
      have hne : C ≠ 0 := by grind
      have heq : C * (ε / C) = ε := by grind
      grind
    grind
  by_cases hmn : m ≤ n
  · rw [ratAbs_sub_comm]; exact hdiff m n hm hmn
  · exact hdiff n m hn (by omega)

theorem expSeries_cauchy (x : Rat) : IsCauchy (expSeries x) := by
  rcases exists_nat_ge_rat (ratAbs x) with ⟨B, hB⟩
  apply cauchy_of_exp_dominated (B := B)
  intro k
  have hfk : (0 : Rat) < (fact k : Rat) := Rat.natCast_pos.mpr (fact_pos k)
  rw [ratAbs_div_pos hfk, ratAbs_pow]
  exact rat_div_le_div_of_le_left (ratPow_mono (ratAbs_nonneg x) hB k) hfk

/-- **Theorem 3a (Universal Cauchy Convergence of `qExp` on ALL of `ℍ`):**
    For EVERY quaternion generator `Ω ∈ ℍ` (real, imaginary, or mixed), every coordinate
    of `qExp Ω N = ∑_{k=0}^N Ω^k / k!` is Cauchy! -/
theorem qExp_cauchy (Ω : QuatQ) : QCauchy (qExp Ω) := by
  rcases exists_nat_ge_rat (qNorm2 Ω + 1) with ⟨B0, hB0⟩
  let B : Nat := B0 + 1
  have hB_sq : qNorm2 Ω ≤ (B : Rat) * (B : Rat) := by
    have hge1 : ((1 : Nat) : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hge_B0 : (B0 : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ (B : Rat)) (by grind : (0 : Rat) ≤ (B : Rat))
    grind
  have hcoord : ∀ k : Nat,
      ratAbs ((qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).w) ≤ ratPow (B : Rat) k / (fact k : Rat) ∧
      ratAbs ((qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).x) ≤ ratPow (B : Rat) k / (fact k : Rat) ∧
      ratAbs ((qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).y) ≤ ratPow (B : Rat) k / (fact k : Rat) ∧
      ratAbs ((qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).z) ≤ ratPow (B : Rat) k / (fact k : Rat) := by
    intro k
    have hpow_norm : qNorm2 (qPow Ω k) ≤ ratPow (B : Rat) k * ratPow (B : Rat) k := by
      rw [qNorm2_qPow, ← ratPow_mul_base]
      exact ratPow_mono (qNorm2_nonneg Ω) hB_sq k
    have hcs := qCoords_le_of_norm2_le (ratPow_nonneg (Rat.natCast_nonneg (a := B)) k) hpow_norm
    have hfk : (0 : Rat) < (fact k : Rat) := Rat.natCast_pos.mpr (fact_pos k)
    have hinv_nn : (0 : Rat) ≤ (1 : Rat) / (fact k : Rat) := rat_div_nonneg (by grind) hfk
    have hinv_abs : ratAbs ((1 : Rat) / (fact k : Rat)) = 1 / (fact k : Rat) := by
      unfold ratAbs; split <;> grind
    have hscale_le : ∀ v : Rat, ratAbs v ≤ ratPow (B : Rat) k →
        ratAbs (((1 : Rat) / (fact k : Rat)) * v) ≤ ratPow (B : Rat) k / (fact k : Rat) := by
      intro v hv
      rw [ratAbs_mul, hinv_abs]
      have hm := Rat.mul_le_mul_of_nonneg_left hv hinv_nn
      grind
    simp only [qScale]
    exact ⟨hscale_le _ hcs.1, hscale_le _ hcs.2.1, hscale_le _ hcs.2.2.1, hscale_le _ hcs.2.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun N => (qExp Ω N).w) =
        fun N => sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).w) (N + 1) := by
      funext N; exact qSumFirst_w _ (N + 1)
    rw [heq]; exact cauchy_of_exp_dominated (B := B) (fun k => (hcoord k).1)
  · have heq : (fun N => (qExp Ω N).x) =
        fun N => sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).x) (N + 1) := by
      funext N; exact qSumFirst_x _ (N + 1)
    rw [heq]; exact cauchy_of_exp_dominated (B := B) (fun k => (hcoord k).2.1)
  · have heq : (fun N => (qExp Ω N).y) =
        fun N => sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).y) (N + 1) := by
      funext N; exact qSumFirst_y _ (N + 1)
    rw [heq]; exact cauchy_of_exp_dominated (B := B) (fun k => (hcoord k).2.2.1)
  · have heq : (fun N => (qExp Ω N).z) =
        fun N => sumFirst (fun k => (qScale ((1 : Rat) / (fact k : Rat)) (qPow Ω k)).z) (N + 1) := by
      funext N; exact qSumFirst_z _ (N + 1)
    rw [heq]; exact cauchy_of_exp_dominated (B := B) (fun k => (hcoord k).2.2.2)

theorem cosSeries_cauchy (t : Rat) : IsCauchy (cosSeries t) := by
  have h := (qExp_cauchy (qScale t qI)).1
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hm' := hN (2 * m + 1) (2 * n + 1) (by omega) (by omega)
  dsimp only at hm'
  rw [qExp_pureUnitIm qI_pureUnitIm t m, qExp_pureUnitIm qI_pureUnitIm t n] at hm'
  simp only [qExpSeries, qAdd, qScale, qOne, qI] at hm'
  grind

theorem sinSeries_cauchy (t : Rat) : IsCauchy (sinSeries t) := by
  have h := (qExp_cauchy (qScale t qI)).2.1
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun m n hm hn => ?_⟩
  have hm' := hN (2 * m + 1) (2 * n + 1) (by omega) (by omega)
  dsimp only at hm'
  rw [qExp_pureUnitIm qI_pureUnitIm t m, qExp_pureUnitIm qI_pureUnitIm t n] at hm'
  simp only [qExpSeries, qAdd, qScale, qOne, qI] at hm'
  grind

theorem qExpSeries_cauchy (ω : QuatQ) (t : Rat) :
    IsCauchy (cosSeries t) ∧ IsCauchy (sinSeries t) ∧
    (IsPureUnitIm ω → ∀ N : Nat, (qExpSeries ω t N).w = cosSeries t N) := by
  refine ⟨cosSeries_cauchy t, sinSeries_cauchy t, fun hω N => ?_⟩
  simp only [qExpSeries, qAdd, qScale, qOne, hω.1]
  grind

/-- Triangle-sum reindexing: `∑_{n=0}^N ∑_{j=0}^n f j (n - j) = ∑_{j=0}^N ∑_{k=0}^{N-j} f j k`. -/
theorem sumFirst_triangle_swap (f : Nat → Nat → Rat) (N : Nat) :
    sumFirst (fun n => sumFirst (fun j => f j (n - j)) (n + 1)) (N + 1) =
    sumFirst (fun j => sumFirst (fun k => f j k) (N + 1 - j)) (N + 1) := by
  induction N with
  | zero => simp [sumFirst]
  | succ N ih =>
      change sumFirst (fun n => sumFirst (fun j => f j (n - j)) (n + 1)) (N + 1) +
        sumFirst (fun j => f j (N + 1 - j)) (N + 2) =
        sumFirst (fun j => sumFirst (fun k => f j k) (N + 2 - j)) (N + 2)
      rw [ih]
      have hrhs :
          sumFirst (fun j => sumFirst (fun k => f j k) (N + 2 - j)) (N + 2) =
          sumFirst (fun j => sumFirst (fun k => f j k) (N + 2 - j)) (N + 1) + f (N + 1) 0 := by
        change sumFirst (fun j => sumFirst (fun k => f j k) (N + 2 - j)) (N + 1) +
          sumFirst (fun k => f (N + 1) k) (N + 2 - (N + 1)) = _
        have h1 : N + 2 - (N + 1) = 1 := by omega
        rw [h1]; simp [sumFirst]; grind
      rw [hrhs]
      have hdiag :
          sumFirst (fun j => f j (N + 1 - j)) (N + 2) =
          sumFirst (fun j => f j (N + 1 - j)) (N + 1) + f (N + 1) 0 := by
        change sumFirst (fun j => f j (N + 1 - j)) (N + 1) + f (N + 1) (N + 1 - (N + 1)) = _
        have h0 : N + 1 - (N + 1) = 0 := by omega
        rw [h0]
      rw [hdiag]
      have hsplit :
          sumFirst (fun j => sumFirst (fun k => f j k) (N + 2 - j)) (N + 1) =
          sumFirst (fun j => sumFirst (fun k => f j k) (N + 1 - j)) (N + 1) +
          sumFirst (fun j => f j (N + 1 - j)) (N + 1) := by
        rw [← sumFirst_add_fn]
        apply sumFirst_congr
        intro j hj
        have hidx : N + 2 - j = (N + 1 - j) + 1 := by omega
        rw [hidx, sumFirst]
      rw [hsplit]; grind

/-- **Theorem 3b (THE FUNDAMENTAL COMMUTING MOTION LAW):**
    For ANY two commuting quaternion generators `A, B ∈ ℍ` (`A·B = B·A`):
      `qExp A · qExp B ~ qExp (A + B)`!
    In logarithmic (generator) coordinates, commuting motions compose by pure ADDITION! -/
theorem qExp_mul_comm {A B : QuatQ} (hcomm : qMul A B = qMul B A) :
    QCauchyEq (fun N => qMul (qExp A N) (qExp B N)) (qExp (qAdd A B)) := by
  rcases exists_nat_ge_rat (qNorm2 A + qNorm2 B + 1) with ⟨M0, hM0⟩
  let M : Nat := M0 + 1
  have hMA : qNorm2 A ≤ (M : Rat) * (M : Rat) := by
    have hge1 : ((1 : Nat) : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hge : (M0 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hnnB := qNorm2_nonneg B
    have hm := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ (M : Rat)) (by grind : (0 : Rat) ≤ (M : Rat))
    grind
  have hMB : qNorm2 B ≤ (M : Rat) * (M : Rat) := by
    have hge1 : ((1 : Nat) : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hge : (M0 : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hnnA := qNorm2_nonneg A
    have hm := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ (M : Rat)) (by grind : (0 : Rat) ≤ (M : Rat))
    grind
  let T : Nat → Nat → QuatQ := fun j k =>
    qMul (qScale ((1 : Rat) / (fact j : Rat)) (qPow A j))
         (qScale ((1 : Rat) / (fact k : Rat)) (qPow B k))
  let S : Nat → Nat → Rat := fun j k =>
    (ratPow (M : Rat) j / (fact j : Rat)) * (ratPow (M : Rat) k / (fact k : Rat))
  have hterm_bd : ∀ j k : Nat,
      ratAbs (T j k).w ≤ S j k ∧ ratAbs (T j k).x ≤ S j k ∧
      ratAbs (T j k).y ≤ S j k ∧ ratAbs (T j k).z ≤ S j k := by
    intro j k
    have hTeq : T j k = qScale (((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact k : Rat)))
        (qMul (qPow A j) (qPow B k)) := by
      simp only [T]; rw [qMul_scale_left, qMul_scale_right, ← qScale_mul]
    rw [hTeq]
    have hnorm : qNorm2 (qMul (qPow A j) (qPow B k)) ≤
        (ratPow (M : Rat) j * ratPow (M : Rat) k) * (ratPow (M : Rat) j * ratPow (M : Rat) k) := by
      rw [qNorm2_mul, qNorm2_qPow, qNorm2_qPow]
      have h1 : ratPow (qNorm2 A) j ≤ ratPow ((M : Rat) * (M : Rat)) j :=
        ratPow_mono (qNorm2_nonneg A) hMA j
      have h2 : ratPow (qNorm2 B) k ≤ ratPow ((M : Rat) * (M : Rat)) k :=
        ratPow_mono (qNorm2_nonneg B) hMB k
      rw [ratPow_mul_base] at h1 h2
      have hm := rat_mul_le_mul (ratPow_nonneg (qNorm2_nonneg A) j) (ratPow_nonneg (qNorm2_nonneg B) k) h1 h2
      grind
    have hBnn : 0 ≤ ratPow (M : Rat) j * ratPow (M : Rat) k :=
      Rat.mul_nonneg (ratPow_nonneg Rat.natCast_nonneg j) (ratPow_nonneg Rat.natCast_nonneg k)
    have hcs := qCoords_le_of_norm2_le hBnn hnorm
    have hfj : (0 : Rat) < (fact j : Rat) := Rat.natCast_pos.mpr (fact_pos j)
    have hfk : (0 : Rat) < (fact k : Rat) := Rat.natCast_pos.mpr (fact_pos k)
    have hc_nn : (0 : Rat) ≤ ((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact k : Rat)) :=
      Rat.mul_nonneg (rat_div_nonneg (by grind) hfj) (rat_div_nonneg (by grind) hfk)
    have hc_abs : ratAbs (((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact k : Rat))) =
        ((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact k : Rat)) := by
      unfold ratAbs; split <;> grind
    have hsc : ∀ v : Rat, ratAbs v ≤ ratPow (M : Rat) j * ratPow (M : Rat) k →
        ratAbs ((((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact k : Rat))) * v) ≤ S j k := by
      intro v hv
      rw [ratAbs_mul, hc_abs]
      have hm := Rat.mul_le_mul_of_nonneg_left hv hc_nn
      simp only [S]; grind
    simp only [qScale]
    exact ⟨hsc _ hcs.1, hsc _ hcs.2.1, hsc _ hcs.2.2.1, hsc _ hcs.2.2.2⟩
  have hprod_eq : ∀ N : Nat,
      qMul (qExp A N) (qExp B N) =
      qSumFirst (fun j => qSumFirst (fun k => T j k) (N + 1)) (N + 1) := by
    intro N
    unfold qExp
    rw [qSumFirst_mul_right]
    apply qSumFirst_congr
    intro j _
    rw [qSumFirst_mul_left]
  have hsum_eq : ∀ N : Nat,
      qExp (qAdd A B) N =
      qSumFirst (fun n => qSumFirst (fun j => T j (n - j)) (n + 1)) (N + 1) := by
    intro N
    unfold qExp
    apply qSumFirst_congr
    intro n _
    rw [qPow_add_comm hcomm n]
    have hsc_sum : ∀ (s : Rat) (f : Nat → QuatQ) (m : Nat),
        qScale s (qSumFirst f m) = qSumFirst (fun j => qScale s (f j)) m := by
      intro s f m
      induction m with
      | zero => exact qScale_qZero s
      | succ m ihm => simp only [qSumFirst, qScale_qAdd, ihm]
    rw [hsc_sum]
    apply qSumFirst_congr
    intro j hj
    have hjn : j ≤ n := by omega
    rw [← qScale_mul]
    have hcoef : ((1 : Rat) / (fact n : Rat)) * ((natChoose n j : Nat) : Rat) =
        ((1 : Rat) / (fact j : Rat)) * ((1 : Rat) / (fact (n - j) : Rat)) := by
      have h := natChoose_div_fact_eq hjn
      grind
    rw [hcoef]
    simp only [T]
    rw [qMul_scale_left, qMul_scale_right, ← qScale_mul]
  have hsum_choose_all : ∀ k : Nat, sumFirst (fun j => ((natChoose k j : Nat) : Rat)) (k + 1) = ratPow 2 k := by
    intro k
    induction k with
    | zero => simp [sumFirst, natChoose, ratPow]; grind
    | succ k ihk =>
        rw [sumFirst_shift _ (k + 1), ratPow_succ]
        have hpad : sumFirst (fun j => ((natChoose k (j + 1) : Nat) : Rat)) (k + 1) =
            sumFirst (fun j => ((natChoose k (j + 1) : Nat) : Rat)) k := by
          change sumFirst (fun j => ((natChoose k (j + 1) : Nat) : Rat)) k +
            ((natChoose k (k + 1) : Nat) : Rat) = _
          rw [natChoose_gt_zero (n := k) (k := k + 1) (by omega)]; grind
        have hsplit : sumFirst (fun j => ((natChoose (k + 1) (j + 1) : Nat) : Rat)) (k + 1) =
            sumFirst (fun j => ((natChoose k j : Nat) : Rat)) (k + 1) +
            sumFirst (fun j => ((natChoose k (j + 1) : Nat) : Rat)) (k + 1) := by
          rw [← sumFirst_add_fn]
          apply sumFirst_congr; intro j _; simp [natChoose, Rat.natCast_add]
        rw [hsplit, hpad, ihk]
        have hsh := sumFirst_shift (fun j => ((natChoose k j : Nat) : Rat)) k
        rw [ihk] at hsh
        have h0n : ((natChoose k 0 : Nat) : Rat) = 1 := by simp [natChoose]
        have h0s : ((natChoose (k + 1) 0 : Nat) : Rat) = 1 := by simp [natChoose]
        grind
  have hscalar_diff : ∀ N : Nat,
      sumFirst (fun j => sumFirst (fun k => S j (N + 1 - j + k)) j) (N + 1) ≤
      expSeries ((2 * M : Nat) : Rat) (2 * N) - expSeries ((2 * M : Nat) : Rat) N := by
    intro N
    have hS_tri : ∀ L : Nat,
        sumFirst (fun n => sumFirst (fun j => S j (n - j)) (n + 1)) (L + 1) =
        expSeries ((2 * M : Nat) : Rat) L := by
      intro L
      unfold expSeries
      apply sumFirst_congr
      intro n _
      have hterm : sumFirst (fun j => S j (n - j)) (n + 1) =
          (1 / (fact n : Rat)) * sumFirst (fun j => ((natChoose n j : Nat) : Rat) *
            (ratPow (M : Rat) j * ratPow (M : Rat) (n - j))) (n + 1) := by
        rw [← sumFirst_mul_left]
        apply sumFirst_congr
        intro j hj
        have h := natChoose_div_fact_eq (n := n) (j := j) (by omega)
        simp only [S]
        grind
      rw [hterm]
      have hbinom : sumFirst (fun j => ((natChoose n j : Nat) : Rat) *
          (ratPow (M : Rat) j * ratPow (M : Rat) (n - j))) (n + 1) =
          ratPow ((2 * M : Nat) : Rat) n := by
        have hpow_const : ∀ j, j < n + 1 →
            ((natChoose n j : Nat) : Rat) * (ratPow (M : Rat) j * ratPow (M : Rat) (n - j)) =
            ((natChoose n j : Nat) : Rat) * ratPow (M : Rat) n := by
          intro j hj
          rw [← ratPow_add]
          have : j + (n - j) = n := by omega
          rw [this]
        rw [sumFirst_congr hpow_const, sumFirst_mul_right, hsum_choose_all n, ← ratPow_mul_base]
        have h2M : (2 : Rat) * (M : Rat) = ((2 * M : Nat) : Rat) := by rw [Rat.natCast_mul]; rfl
        rw [h2M]
      rw [hbinom]; grind
    have hsplit_sq :
        sumFirst (fun j => sumFirst (fun k => S j k) (N + 1)) (N + 1) =
        sumFirst (fun j => sumFirst (fun k => S j k) (N + 1 - j)) (N + 1) +
        sumFirst (fun j => sumFirst (fun k => S j (N + 1 - j + k)) j) (N + 1) := by
      rw [← sumFirst_add_fn]
      apply sumFirst_congr
      intro j hj
      have hidx : N + 1 = (N + 1 - j) + j := by omega
      conv => lhs; rw [hidx]
      exact sumFirst_add (fun k => S j k) (N + 1 - j) j
    have htri_N : sumFirst (fun j => sumFirst (fun k => S j k) (N + 1 - j)) (N + 1) =
        expSeries ((2 * M : Nat) : Rat) N := by
      rw [← sumFirst_triangle_swap, hS_tri N]
    have hS_nn : ∀ j k : Nat, 0 ≤ S j k := by
      intro j k; simp only [S]
      exact Rat.mul_nonneg
        (rat_div_nonneg (ratPow_nonneg Rat.natCast_nonneg _) (Rat.natCast_pos.mpr (fact_pos _)))
        (rat_div_nonneg (ratPow_nonneg Rat.natCast_nonneg _) (Rat.natCast_pos.mpr (fact_pos _)))
    have hsum_mono : ∀ (g : Nat → Rat) (a b : Nat), (∀ k, 0 ≤ g k) → a ≤ b →
        sumFirst g a ≤ sumFirst g b := by
      intro g a b hg hab
      have hsp : b = a + (b - a) := by omega
      rw [hsp, sumFirst_add]
      have hnn : 0 ≤ sumFirst (fun t => g (a + t)) (b - a) := sumFirst_nonneg (fun t _ => hg _)
      grind
    have hsq_le_2N :
        sumFirst (fun j => sumFirst (fun k => S j k) (N + 1)) (N + 1) ≤
        expSeries ((2 * M : Nat) : Rat) (2 * N) := by
      rw [← hS_tri (2 * N), sumFirst_triangle_swap]
      have hpad : sumFirst (fun j => sumFirst (fun k => S j k) (N + 1)) (N + 1) ≤
          sumFirst (fun j => sumFirst (fun k => S j k) (2 * N + 1 - j)) (N + 1) := by
        apply sumFirst_le_sumFirst
        intro j hj
        exact hsum_mono (fun k => S j k) (N + 1) (2 * N + 1 - j) (fun k => hS_nn j k) (by omega)
      have hpad2 : sumFirst (fun j => sumFirst (fun k => S j k) (2 * N + 1 - j)) (N + 1) ≤
          sumFirst (fun j => sumFirst (fun k => S j k) (2 * N + 1 - j)) (2 * N + 1) :=
        hsum_mono (fun j => sumFirst (fun k => S j k) (2 * N + 1 - j)) (N + 1) (2 * N + 1)
          (fun j => sumFirst_nonneg (fun k _ => hS_nn j k)) (by omega)
      exact Rat.le_trans hpad hpad2
    rw [htri_N] at hsplit_sq
    have h1 : expSeries ((2 * M : Nat) : Rat) N +
        sumFirst (fun j => sumFirst (fun k => S j (N + 1 - j + k)) j) (N + 1) ≤
        expSeries ((2 * M : Nat) : Rat) (2 * N) := by
      rw [← hsplit_sq]; exact hsq_le_2N
    clear hS_tri hsplit_sq htri_N hS_nn hsum_mono hsq_le_2N hterm_bd hprod_eq hsum_eq hsum_choose_all
    grind
  have hcoord_eq : ∀ (p : QuatQ → Rat),
      (∀ f n, p (qSumFirst f n) = sumFirst (fun k => p (f k)) n) →
      (∀ j k, ratAbs (p (T j k)) ≤ S j k) →
      CauchyEq (fun N => p (qMul (qExp A N) (qExp B N))) (fun N => p (qExp (qAdd A B) N)) := by
    intro p hp_sum hp_bd ε hε
    rcases expSeries_cauchy ((2 * M : Nat) : Rat) ε hε with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    dsimp only
    rw [hprod_eq N, hsum_eq N, hp_sum, hp_sum]
    have h1 : sumFirst (fun j => p (qSumFirst (fun k => T j k) (N + 1))) (N + 1) =
        sumFirst (fun j => sumFirst (fun k => p (T j k)) (N + 1)) (N + 1) :=
      sumFirst_congr (fun j _ => hp_sum _ _)
    have h2 : sumFirst (fun n => p (qSumFirst (fun j => T j (n - j)) (n + 1))) (N + 1) =
        sumFirst (fun n => sumFirst (fun j => p (T j (n - j))) (n + 1)) (N + 1) :=
      sumFirst_congr (fun n _ => hp_sum _ _)
    rw [h1, h2, sumFirst_triangle_swap (fun j k => p (T j k)) N]
    have hdiff_eq :
        sumFirst (fun j => sumFirst (fun k => p (T j k)) (N + 1)) (N + 1) -
        sumFirst (fun j => sumFirst (fun k => p (T j k)) (N + 1 - j)) (N + 1) =
        sumFirst (fun j => sumFirst (fun k => p (T j (N + 1 - j + k))) j) (N + 1) := by
      rw [← sumFirst_sub_fn]
      apply sumFirst_congr
      intro j hj
      have hidx : N + 1 = (N + 1 - j) + j := by omega
      conv => lhs; lhs; rw [hidx]
      rw [sumFirst_add]
      clear h1 h2 hN₀ hscalar_diff hterm_bd hprod_eq hsum_eq hsum_choose_all hp_sum hp_bd
      grind
    rw [hdiff_eq]
    have habs_le :
        ratAbs (sumFirst (fun j => sumFirst (fun k => p (T j (N + 1 - j + k))) j) (N + 1)) ≤
        sumFirst (fun j => sumFirst (fun k => S j (N + 1 - j + k)) j) (N + 1) := by
      apply sumFirst_abs_le_sumFirst
      intro j _
      exact sumFirst_abs_le_sumFirst (fun k _ => hp_bd j (N + 1 - j + k))
    have hsc := hscalar_diff N
    have hcau := hN₀ (2 * N) N (by omega) hN
    have hca := (ratAbs_le_iff _ _).mp hcau
    exact Rat.le_trans habs_le (Rat.le_trans hsc hca.2)
  exact ⟨hcoord_eq (fun q => q.w) qSumFirst_w (fun j k => (hterm_bd j k).1),
         hcoord_eq (fun q => q.x) qSumFirst_x (fun j k => (hterm_bd j k).2.1),
         hcoord_eq (fun q => q.y) qSumFirst_y (fun j k => (hterm_bd j k).2.2.1),
         hcoord_eq (fun q => q.z) qSumFirst_z (fun j k => (hterm_bd j k).2.2.2)⟩

/-- **Corollary 3c (Real Additive Exponential Law `e^x · e^y = e^{x+y}`):** -/
theorem expSeries_mul_add (x y : Rat) :
    CauchyEq (fun N => expSeries x N * expSeries y N) (expSeries (x + y)) := by
  have hcomm : qMul (qScale x qOne) (qScale y qOne) = qMul (qScale y qOne) (qScale x qOne) :=
    qMul_real_comm x (qScale y qOne)
  have h := (qExp_mul_comm hcomm).1
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h' := hN n hn
  dsimp only at h'
  rw [qExp_real, qExp_real, ← qScale_add, qExp_real] at h'
  simp only [qMul, qScale, qOne] at h'
  grind

/-- **Corollary 3d (Scale-Turn Factorization `exp(α + ω⃗) = e^α · exp(ω⃗)`):**
    Because every real scalar commutes with every pure imaginary quaternion, unit motion
    cleanly separates into real scaling (`e^α`) times pure unit-sphere turning (`exp(ω⃗)`)! -/
theorem qExp_scale_turn_split (α : Rat) (ω : QuatQ) :
    QCauchyEq (fun N => qScale (expSeries α N) (qExp ω N))
              (qExp (qAdd (qScale α qOne) ω)) := by
  have h := qExp_mul_comm (qMul_real_comm α ω)
  have heq : (fun N => qMul (qExp (qScale α qOne) N) (qExp ω N)) =
      (fun N => qScale (expSeries α N) (qExp ω N)) := by
    funext N
    rw [qExp_real, qMul_scale_left, qMul_one_left]
  rwa [heq] at h

/-- **Corollary 3e (Universal Invertibility `exp(Ω) · exp(-Ω) = 1`):**
    Every finite unit motion has an exact inverse given by negating the generator! -/
theorem qExp_mul_neg_eq_one (Ω : QuatQ) :
    QCauchyEq (fun N => qMul (qExp Ω N) (qExp (qNeg Ω) N)) (fun _ => qOne) := by
  have hcomm : qMul Ω (qNeg Ω) = qMul (qNeg Ω) Ω := by
    rw [qMul_neg_right, qMul_neg_left]
  have h := qExp_mul_comm hcomm
  have hz : qAdd Ω (qNeg Ω) = qZero := by ext <;> simp [qAdd, qNeg, qZero] <;> grind
  rw [hz] at h
  have h1 : qExp qZero = fun _ => qOne := by funext N; exact qExp_zero_gen N
  rwa [h1] at h

/-- **Theorem 3f (ZERO EXPLOSION — Pure Imaginary Unit Motion Stays Identically on the Unit Circle!):**
    For EVERY pure imaginary generator `ω` (`ω.w = 0`), `‖exp(ω)‖² = 1`!
    Proof: `ω̄ = -ω`, so `qExp ω · conj(qExp ω) = qExp ω · qExp (-ω) ~ qExp(0) = 1`! -/
theorem qExp_pureIm_unit_norm {ω : QuatQ} (hω : ω.w = 0) :
    CauchyEq (fun N => qNorm2 (qExp ω N)) (fun _ => 1) := by
  have h := (qExp_mul_neg_eq_one ω).1
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h' := hN n hn
  dsimp only at h'
  have hc : qExp (qNeg ω) n = qConj (qExp ω n) := by
    rw [← qConj_pureIm hω, qExp_conj]
  rw [hc, qMul_qConj_eq_norm2] at h'
  simp only [qScale, qOne, Rat.mul_one] at h'
  exact h'

/-- **Corollary 3g (Pythagorean Circle Law `cos²(t) + sin²(t) = 1` Directly From Unit Motion):** -/
theorem cos_sq_add_sin_sq_eq_one (t : Rat) :
    CauchyEq (fun N => cosSeries t N * cosSeries t N + sinSeries t N * sinSeries t N) (fun _ => 1) := by
  have hω : (qScale t qI).w = 0 := by simp [qScale, qI]
  have h := qExp_pureIm_unit_norm hω
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h' := hN (2 * n + 1) (by omega)
  dsimp only at h'
  rw [qExp_pureUnitIm qI_pureUnitIm t n] at h'
  simp only [qExpSeries, qNorm2, qDot, qAdd, qScale, qOne, qI] at h'
  grind

/-- **Corollary 3h (Exact Angle Addition Laws From Commuting Imaginary Unit Motion):** -/
theorem cos_sin_add (t s : Rat) :
    CauchyEq (fun N => cosSeries t N * cosSeries s N - sinSeries t N * sinSeries s N) (cosSeries (t + s)) ∧
    CauchyEq (fun N => sinSeries t N * cosSeries s N + cosSeries t N * sinSeries s N) (sinSeries (t + s)) := by
  have hcomm : qMul (qScale t qI) (qScale s qI) = qMul (qScale s qI) (qScale t qI) := by
    ext <;> simp [qMul, qScale, qI] <;> grind
  have h := qExp_mul_comm hcomm
  have hadd : qAdd (qScale t qI) (qScale s qI) = qScale (t + s) qI := (qScale_add t s qI).symm
  rw [hadd] at h
  constructor
  · intro ε hε
    rcases h.1 ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h' := hN (2 * n + 1) (by omega)
    dsimp only at h'
    rw [qExp_pureUnitIm qI_pureUnitIm t n, qExp_pureUnitIm qI_pureUnitIm s n,
        qExp_pureUnitIm qI_pureUnitIm (t + s) n] at h'
    simp only [qExpSeries, qMul, qAdd, qScale, qOne, qI] at h'
    grind
  · intro ε hε
    rcases h.2.1 ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h' := hN (2 * n + 1) (by omega)
    dsimp only at h'
    rw [qExp_pureUnitIm qI_pureUnitIm t n, qExp_pureUnitIm qI_pureUnitIm s n,
        qExp_pureUnitIm qI_pureUnitIm (t + s) n] at h'
    simp only [qExpSeries, qMul, qAdd, qScale, qOne, qI] at h'
    grind

-- =====================================================================
-- 4. UNIT-VELOCITY CHARACTERIZATION & LOG-UNIT UNIQUENESS OF `e`
-- =====================================================================

/-- **Theorem 4a (Unit-Rate Velocity `(exp(h·Ω) - 1)/h → Ω` at `h → 0`):**
    For EVERY quaternion generator `Ω ∈ ℍ` (real scaling OR imaginary rotation!), the
    exact instantaneous velocity of `t ↦ qExp (t·Ω)` at `t = 0` IS `Ω` itself —
    zero conversion factor! In log coordinates, `e` literally IS the unit `1`. -/
theorem qExp_unit_velocity (Ω : QuatQ) :
    ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
      ∀ h : Rat, h ≠ 0 → ratAbs h ≤ δ →
        ∀ N : Nat, 1 ≤ N →
          let diff := qSub (qScale (1 / h) (qSub (qExp (qScale h Ω) N) qOne)) Ω
          ratAbs diff.w ≤ ε ∧ ratAbs diff.x ≤ ε ∧ ratAbs diff.y ≤ ε ∧ ratAbs diff.z ≤ ε := by
  intro ε hε
  rcases exists_nat_ge_rat (qNorm2 Ω + 1) with ⟨B0, hB0⟩
  let B : Nat := B0 + 1
  have hB_pos : (0 : Rat) < (B : Rat) := Rat.natCast_pos.mpr (by omega)
  have hB_sq : qNorm2 Ω ≤ (B : Rat) * (B : Rat) := by
    have hge1 : ((1 : Nat) : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hge0 : (B0 : Rat) ≤ (B : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have hm := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ (B : Rat)) (by grind : (0 : Rat) ≤ (B : Rat))
    grind
  let δ1 : Rat := 1 / (2 * (B : Rat))
  let δ2 : Rat := ε / (2 * (B : Rat) * (B : Rat))
  let δ : Rat := if δ1 ≤ δ2 then δ1 else δ2
  have h2B2_pos : (0 : Rat) < 2 * (B : Rat) * (B : Rat) :=
    Rat.mul_pos (by grind : (0 : Rat) < 2 * (B : Rat)) hB_pos
  have hδ1 : 0 < δ1 := rat_div_pos (by grind) (by grind)
  have hδ2 : 0 < δ2 := rat_div_pos hε h2B2_pos
  have hδ_pos : 0 < δ := by unfold δ; split <;> assumption
  refine ⟨δ, hδ_pos, fun h hh0 hhd N hN => ?_⟩
  have hhd1 : ratAbs h ≤ δ1 := by unfold δ at hhd; split at hhd <;> grind
  have hhd2 : ratAbs h ≤ δ2 := by unfold δ at hhd; split at hhd <;> grind
  have hBh_le_half : ratAbs h * (B : Rat) ≤ 1 / 2 := by
    have hm := Rat.mul_le_mul_of_nonneg_right hhd1 (by grind : (0 : Rat) ≤ (B : Rat))
    have hne : (B : Rat) ≠ 0 := by grind
    have hc : δ1 * (B : Rat) = 1 / 2 := by simp only [δ1]; grind
    grind
  have hpeel : qSub (qScale (1 / h) (qSub (qExp (qScale h Ω) N) qOne)) Ω =
      qSumFirst (fun j => qScale (ratPow h (j + 1) / (fact (j + 2) : Rat)) (qPow Ω (j + 2))) (N - 1) := by
    have hNsp : N + 1 = 2 + (N - 1) := by omega
    unfold qExp
    rw [hNsp, qSumFirst_add]
    have hhead : qSumFirst (fun k => qScale ((1 : Rat) / (fact k : Rat)) (qPow (qScale h Ω) k)) 2 =
        qAdd qOne (qScale h Ω) := by
      ext <;> simp [qSumFirst, qPow, fact, qAdd, qMul, qScale, qOne, qZero] <;> grind
    rw [hhead]
    have hrem : qSub (qAdd (qAdd qOne (qScale h Ω))
        (qSumFirst (fun t => qScale ((1 : Rat) / (fact (2 + t) : Rat)) (qPow (qScale h Ω) (2 + t))) (N - 1))) qOne =
        qAdd (qScale h Ω)
          (qSumFirst (fun t => qScale ((1 : Rat) / (fact (2 + t) : Rat)) (qPow (qScale h Ω) (2 + t))) (N - 1)) := by
      ext <;> simp [qSub, qAdd] <;> grind
    rw [hrem, qScale_qAdd]
    have h1h : qScale (1 / h) (qScale h Ω) = Ω := by
      rw [← qScale_mul]
      have : (1 / h) * h = 1 := by grind
      rw [this, qScale_one]
    rw [h1h]
    have hsub : ∀ R : QuatQ, qSub (qAdd Ω R) Ω = R := by
      intro R; ext <;> simp [qSub, qAdd] <;> grind
    rw [hsub]
    have hsc_sum : ∀ (s : Rat) (f : Nat → QuatQ) (m : Nat),
        qScale s (qSumFirst f m) = qSumFirst (fun k => qScale s (f k)) m := by
      intro s f m; induction m with
      | zero => exact qScale_qZero s
      | succ m ihm => simp only [qSumFirst, qScale_qAdd, ihm]
    rw [hsc_sum]
    apply qSumFirst_congr
    intro j _
    have hidx : 2 + j = j + 2 := by omega
    rw [hidx, qPow_scale, ← qScale_mul, ← qScale_mul]
    congr 1
    rw [ratPow_succ]
    have hne : h ≠ 0 := hh0
    grind
  have hterm_bd : ∀ j : Nat,
      ratAbs (ratPow h (j + 1) / (fact (j + 2) : Rat)) * ratPow (B : Rat) (j + 2) ≤
      (ratAbs h * ((B : Rat) * (B : Rat))) * pow2Inv j := by
    intro j
    have hfj_pos : (0 : Rat) < (fact (j + 2) : Rat) := Rat.natCast_pos.mpr (fact_pos (j + 2))
    have hfj_ge1 : (1 : Rat) ≤ (fact (j + 2) : Rat) := Rat.natCast_le_natCast.mpr (fact_pos (j + 2))
    rw [ratAbs_div_pos hfj_pos, ratAbs_pow]
    have hdiv_le : ratPow (ratAbs h) (j + 1) / (fact (j + 2) : Rat) ≤ ratPow (ratAbs h) (j + 1) := by
      exact (rat_div_le_iff hfj_pos).mpr (by
        have := Rat.mul_le_mul_of_nonneg_left hfj_ge1 (ratPow_nonneg (ratAbs_nonneg h) (j + 1))
        grind)
    have h1 := Rat.mul_le_mul_of_nonneg_right hdiv_le (ratPow_nonneg (Rat.natCast_nonneg (a := B)) (j + 2))
    have hre : ratPow (ratAbs h) (j + 1) * ratPow (B : Rat) (j + 2) =
        (ratAbs h * ((B : Rat) * (B : Rat))) * ratPow (ratAbs h * (B : Rat)) j := by
      rw [ratPow_mul_base, ratPow_succ, ratPow_succ, ratPow_succ]
      grind
    have hpow2 : ratPow (ratAbs h * (B : Rat)) j ≤ pow2Inv j := by
      have hp : ∀ m : Nat, pow2Inv m = ratPow (1 / 2) m := by
        intro m
        induction m with
        | zero => rfl
        | succ k ihk => rw [pow2Inv_succ, ihk, ratPow_succ]; grind
      rw [hp j]
      exact ratPow_mono (Rat.mul_nonneg (ratAbs_nonneg h) (by grind)) hBh_le_half j
    have hcoef_nn : 0 ≤ ratAbs h * ((B : Rat) * (B : Rat)) :=
      Rat.mul_nonneg (ratAbs_nonneg h) (Rat.mul_nonneg (by grind) (by grind))
    have h2 := Rat.mul_le_mul_of_nonneg_left hpow2 hcoef_nn
    grind
  have hsum_bd : ∀ p : QuatQ → Rat,
      (∀ f m, p (qSumFirst f m) = sumFirst (fun k => p (f k)) m) →
      (∀ q : QuatQ, ∀ R : Rat, 0 ≤ R → qNorm2 q ≤ R * R → ratAbs (p q) ≤ R) →
      (∀ s q, p (qScale s q) = s * p q) →
      ratAbs (p (qSub (qScale (1 / h) (qSub (qExp (qScale h Ω) N) qOne)) Ω)) ≤ ε := by
    intro p hp_sum hp_norm hp_sc
    rw [hpeel, hp_sum]
    have hle1 : ratAbs (sumFirst (fun j => p (qScale (ratPow h (j + 1) / (fact (j + 2) : Rat))
        (qPow Ω (j + 2)))) (N - 1)) ≤
        sumFirst (fun j => (ratAbs h * ((B : Rat) * (B : Rat))) * pow2Inv j) (N - 1) := by
      apply sumFirst_abs_le_sumFirst
      intro j _
      rw [hp_sc, ratAbs_mul]
      have hnorm : qNorm2 (qPow Ω (j + 2)) ≤ ratPow (B : Rat) (j + 2) * ratPow (B : Rat) (j + 2) := by
        rw [qNorm2_qPow, ← ratPow_mul_base]
        exact ratPow_mono (qNorm2_nonneg Ω) hB_sq (j + 2)
      have hpq := hp_norm _ _ (ratPow_nonneg (Rat.natCast_nonneg (a := B)) (j + 2)) hnorm
      have hm := Rat.mul_le_mul_of_nonneg_left hpq
        (ratAbs_nonneg (ratPow h (j + 1) / (fact (j + 2) : Rat)))
      have ht := hterm_bd j
      grind
    rw [sumFirst_mul_left] at hle1
    have htail := sum_pow2Inv_tail 0 (N - 1)
    have htail' : sumFirst (fun j => pow2Inv j) (N - 1) ≤ 2 := by
      have heq : sumFirst (fun j => pow2Inv (0 + j)) (N - 1) = sumFirst (fun j => pow2Inv j) (N - 1) :=
        sumFirst_congr (fun j _ => by simp)
      rw [heq, pow2Inv_zero] at htail; grind
    have hcoef_nn : 0 ≤ ratAbs h * ((B : Rat) * (B : Rat)) :=
      Rat.mul_nonneg (ratAbs_nonneg h) (Rat.mul_nonneg (by grind) (by grind))
    have hle2 := Rat.mul_le_mul_of_nonneg_left htail' hcoef_nn
    have hle3 : ratAbs h * ((B : Rat) * (B : Rat)) * 2 ≤ ε := by
      have hm := Rat.mul_le_mul_of_nonneg_right hhd2 (by grind : (0 : Rat) ≤ 2 * (B : Rat) * (B : Rat))
      have hne : 2 * (B : Rat) * (B : Rat) ≠ 0 := by grind
      have hc : δ2 * (2 * (B : Rat) * (B : Rat)) = ε := by
        simp only [δ2]; rw [Rat.div_def]; grind
      have hassoc : ratAbs h * ((B : Rat) * (B : Rat)) * 2 = ratAbs h * (2 * (B : Rat) * (B : Rat)) := by grind
      rw [hassoc, ← hc]; exact hm
    exact Rat.le_trans hle1 (Rat.le_trans hle2 hle3)
  exact ⟨hsum_bd (fun q => q.w) qSumFirst_w (fun q R hR h => (qCoords_le_of_norm2_le hR h).1) (fun _ _ => rfl),
         hsum_bd (fun q => q.x) qSumFirst_x (fun q R hR h => (qCoords_le_of_norm2_le hR h).2.1) (fun _ _ => rfl),
         hsum_bd (fun q => q.y) qSumFirst_y (fun q R hR h => (qCoords_le_of_norm2_le hR h).2.2.1) (fun _ _ => rfl),
         hsum_bd (fun q => q.z) qSumFirst_z (fun q R hR h => (qCoords_le_of_norm2_le hR h).2.2.2) (fun _ _ => rfl)⟩

/-- Exact ε-δ derivative over `Rat`: `lim_{h → 0} (f(t+h) - f(t))/h = d`. -/
def HasDerivAtQ (f : Rat → Rat) (d t : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, h ≠ 0 → ratAbs h ≤ δ → ratAbs ((f (t + h) - f t) / h - d) ≤ ε

/-- Continuous-time multiplicative evolution law with initial rate `rate`:
    `f(0) = 1`, `f(t + s) = f(t) * f(s)`, and `f'(0) = rate`. -/
def IsExpLaw (f : Rat → Rat) (rate : Rat) : Prop :=
  f 0 = 1 ∧ (∀ t s : Rat, f (t + s) = f t * f s) ∧ HasDerivAtQ f rate 0

theorem expLaw_deriv_everywhere {f : Rat → Rat} {rate : Rat}
    (hf : IsExpLaw f rate) (t : Rat) : HasDerivAtQ f (rate * f t) t := by
  intro ε hε
  let M : Rat := ratAbs (f t) + 1
  have hM : 0 < M := by have := ratAbs_nonneg (f t); simp only [M]; grind
  rcases hf.2.2 (ε / M) (rat_div_pos hε hM) with ⟨δ, hδ, hstep⟩
  refine ⟨δ, hδ, fun h hh0 hhd => ?_⟩
  have h0 := hstep h hh0 hhd
  have h0h : (0 : Rat) + h = h := by grind
  rw [hf.1, h0h] at h0
  have hmul_eq : (f (t + h) - f t) / h - rate * f t = f t * ((f h - 1) / h - rate) := by
    rw [hf.2.1 t h]; grind
  rw [hmul_eq, ratAbs_mul]
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 (ratAbs_nonneg (f t))
  have h2 := Rat.mul_le_mul_of_nonneg_right (by simp only [M]; grind : ratAbs (f t) ≤ M)
    (rat_div_nonneg (by grind : (0 : Rat) ≤ ε) hM)
  have hne : M ≠ 0 := by grind
  have h3 : M * (ε / M) = ε := by grind
  grind

theorem expLaw_pos {f : Rat → Rat} {rate : Rat} (hf : IsExpLaw f rate) (t : Rat) :
    0 < f t := by
  have hhalf : f t = f (t / 2) * f (t / 2) := by
    have hsum : t / 2 + t / 2 = t := by grind
    rw [← hf.2.1 (t / 2) (t / 2), hsum]
  have hnn : 0 ≤ f t := by rw [hhalf]; exact rat_sq_nonneg (f (t / 2))
  have hne : f t ≠ 0 := by
    intro h0
    have h1 : f t * f (-t) = 1 := by
      rw [← hf.2.1 t (-t)]
      have hz : t + -t = 0 := by grind
      rw [hz, hf.1]
    rw [h0] at h1; grind
  grind

theorem expLaw_nat_mul {f : Rat → Rat} {rate : Rat} (hf : IsExpLaw f rate) (x : Rat) (n : Nat) :
    f ((n : Rat) * x) = ratPow (f x) n := by
  induction n with
  | zero =>
      have hz : ((0 : Nat) : Rat) * x = 0 := by grind
      rw [hz, hf.1, ratPow_zero]
  | succ n ih =>
      have hcast : ((n + 1 : Nat) : Rat) * x = (n : Rat) * x + x := by
        rw [Rat.natCast_add]; grind
      rw [hcast, hf.2.1, ih, ratPow_succ]

theorem expLaw_unit_tangent_bound {f : Rat → Rat} (hf : IsExpLaw f 1) (x : Rat) :
    1 + x ≤ f x := by
  by_cases hx0 : x = 0
  · subst hx0; rw [hf.1]; grind
  · have hax_pos : 0 < ratAbs x := by unfold ratAbs; split <;> grind
    have hge_eps : ∀ ε : Rat, 0 < ε → 1 + x - ε * ratAbs x ≤ f x := by
      intro ε hε
      rcases hf.2.2 ε hε with ⟨δ, hδ, hderiv⟩
      have hC_nn : 0 ≤ ratAbs x := ratAbs_nonneg x
      rcases exists_nat_div_le (ratAbs x) δ hC_nn hδ with ⟨N₁, hN₁_pos, hN₁⟩
      have hB_nn : 0 ≤ ratAbs x * (1 + ε) := Rat.mul_nonneg hC_nn (by grind)
      rcases exists_nat_div_le (ratAbs x * (1 + ε)) 1 hB_nn (by grind) with ⟨N₂, _, hN₂⟩
      let N := Nat.max N₁ N₂
      have hN_pos : 1 ≤ N := Nat.le_trans hN₁_pos (Nat.le_max_left N₁ N₂)
      have hN_rpos : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN_pos
      have hN_ne : (N : Rat) ≠ 0 := by grind
      let h : Rat := x / (N : Rat)
      have hh0 : h ≠ 0 := by simp only [h]; grind
      have hha : ratAbs h = ratAbs x / (N : Rat) := ratAbs_div_pos hN_rpos
      have hhd : ratAbs h ≤ δ := by rw [hha]; exact hN₁ N (Nat.le_max_left N₁ N₂)
      have hd := (ratAbs_le_iff _ _).mp (hderiv h hh0 hhd)
      have h0h : (0 : Rat) + h = h := by grind
      rw [hf.1, h0h] at hd
      have hfh : 1 + h - ε * ratAbs h ≤ f h := by
        by_cases hp : 0 < h
        · have hab : ratAbs h = h := by unfold ratAbs; split <;> grind
          have h1 : 1 - ε ≤ (f h - 1) / h := by grind
          have h2 : (1 - ε) * h ≤ f h - 1 := (rat_le_div_iff hp).mp h1
          rw [hab]; grind
        · have hn : 0 < -h := by grind
          have hab : ratAbs h = -h := by unfold ratAbs; split <;> grind
          have h1 : (f h - 1) / h ≤ 1 + ε := by grind
          have h2 : (-(f h - 1)) / (-h) ≤ 1 + ε := by
            have heq : (-(f h - 1)) / (-h) = (f h - 1) / h := by grind
            rwa [heq]
          have h3 : -(f h - 1) ≤ (1 + ε) * (-h) := (rat_div_le_iff hn).mp h2
          rw [hab]; grind
      have hy_ge : -1 ≤ h - ε * ratAbs h := by
        have h2 := hN₂ N (Nat.le_max_right N₁ N₂)
        have hbd : ratAbs h * (1 + ε) ≤ 1 := by
          rw [hha]
          have heq : ratAbs x / (N : Rat) * (1 + ε) = ratAbs x * (1 + ε) / (N : Rat) := by grind
          rw [heq]; exact h2
        have hha_ge : -ratAbs h ≤ h := (ratAbs_le_iff h (ratAbs h)).mp (by grind) |>.1
        grind
      have hbern := bernoulli_ineq hy_ge N
      have hpow_le : ratPow (1 + (h - ε * ratAbs h)) N ≤ ratPow (f h) N :=
        ratPow_mono (by grind) (by grind) N
      have hfx : f x = ratPow (f h) N := by
        have hxN : x = (N : Rat) * h := by simp only [h]; grind
        conv => lhs; rw [hxN]
        exact expLaw_nat_mul hf h N
      have hNmul : (N : Rat) * (h - ε * ratAbs h) = x - ε * ratAbs x := by
        rw [hha]; simp only [h]; grind
      rw [hfx]; grind
    apply Decidable.byContradiction
    intro hlt
    let ε : Rat := (1 + x - f x) / (2 * ratAbs x)
    have hε : 0 < ε := rat_div_pos (by grind) (by grind)
    have hge := hge_eps ε hε
    have hcancel : ε * ratAbs x = (1 + x - f x) / 2 := by
      simp only [ε]
      have hne : ratAbs x ≠ 0 := by grind
      grind
    rw [hcancel] at hge; grind

theorem expLaw_pinch_bounds {f : Rat → Rat} (hf : IsExpLaw f 1) {n : Nat} (hn : 2 ≤ n) :
    ratPow (1 + (1 : Rat) / (n : Rat)) n ≤ f 1 ∧
    f 1 ≤ ratPow ((n : Rat) / ((n - 1 : Nat) : Rat)) n := by
  have hn_pos : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr (by omega)
  have hnm1_pos : (0 : Rat) < ((n - 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have h1 : ratPow (1 + (1 : Rat) / (n : Rat)) n ≤ f 1 := by
    have ht := expLaw_unit_tangent_bound hf ((1 : Rat) / (n : Rat))
    have hdiv_pos : (0 : Rat) < (1 : Rat) / (n : Rat) := rat_div_pos (by grind) hn_pos
    have hpow := ratPow_mono (by grind) ht n
    have hf1 : f 1 = ratPow (f ((1 : Rat) / (n : Rat))) n := by
      have heq : (1 : Rat) = (n : Rat) * ((1 : Rat) / (n : Rat)) := by
        have hne : (n : Rat) ≠ 0 := by grind
        grind
      conv => lhs; rw [heq]
      exact expLaw_nat_mul hf _ n
    rw [hf1]; exact hpow
  have h2 : f 1 ≤ ratPow ((n : Rat) / ((n - 1 : Nat) : Rat)) n := by
    have ht := expLaw_unit_tangent_bound hf (-((1 : Rat) / (n : Rat)))
    have hcast : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := by
      have hn1 : (n - 1) + 1 = n := by omega
      have hc : (((n - 1) + 1 : Nat) : Rat) = (n : Rat) := congrArg (fun k : Nat => (k : Rat)) hn1
      rw [Rat.natCast_add] at hc; grind
    have hfrac : 1 + -((1 : Rat) / (n : Rat)) = ((n - 1 : Nat) : Rat) / (n : Rat) := by
      rw [hcast]
      have hne : (n : Rat) ≠ 0 := by grind
      grind
    rw [hfrac] at ht
    have hpos_lhs : 0 < ((n - 1 : Nat) : Rat) / (n : Rat) := rat_div_pos hnm1_pos hn_pos
    have hpow := ratPow_mono (by grind) ht n
    have hfm1 : f (-1) = ratPow (f (-((1 : Rat) / (n : Rat)))) n := by
      have heq : (-1 : Rat) = (n : Rat) * (-((1 : Rat) / (n : Rat))) := by
        have hne : (n : Rat) ≠ 0 := by grind
        grind
      conv => lhs; rw [heq]
      exact expLaw_nat_mul hf _ n
    rw [← hfm1] at hpow
    have hprod1 : f 1 * f (-1) = 1 := by
      rw [← hf.2.1 1 (-1)]
      have hz : (1 : Rat) + (-1 : Rat) = 0 := by grind
      rw [hz, hf.1]
    have hinv_prod : ratPow (((n - 1 : Nat) : Rat) / (n : Rat)) n *
        ratPow ((n : Rat) / ((n - 1 : Nat) : Rat)) n = 1 := by
      rw [← ratPow_mul_base]
      have hne1 : (n : Rat) ≠ 0 := by grind
      have hne2 : ((n - 1 : Nat) : Rat) ≠ 0 := by grind
      have hone : (((n - 1 : Nat) : Rat) / (n : Rat)) * ((n : Rat) / ((n - 1 : Nat) : Rat)) = 1 := by grind
      rw [hone]; exact ratPow_one_left n
    have hpos_f1 : 0 < f 1 := expLaw_pos hf 1
    have hmul := Rat.mul_le_mul_of_nonneg_left hpow (by grind : 0 ≤ f 1)
    rw [hprod1] at hmul
    have hpos_rhs : (0 : Rat) < (n : Rat) / ((n - 1 : Nat) : Rat) := rat_div_pos hn_pos hnm1_pos
    have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul
      (ratPow_nonneg (by grind : (0 : Rat) ≤ (n : Rat) / ((n - 1 : Nat) : Rat)) n)
    have hassoc : f 1 * ratPow (((n - 1 : Nat) : Rat) / (n : Rat)) n *
        ratPow ((n : Rat) / ((n - 1 : Nat) : Rat)) n = f 1 := by
      have : f 1 * (ratPow (((n - 1 : Nat) : Rat) / (n : Rat)) n *
        ratPow ((n : Rat) / ((n - 1 : Nat) : Rat)) n) = f 1 := by rw [hinv_prod]; grind
      grind
    grind
  exact ⟨h1, h2⟩

theorem expLaw_pinches_e {f : Rat → Rat} (hf : IsExpLaw f 1) :
    (117649 / 46656 : Rat) ≤ f 1 ∧ f 1 ≤ 46656 / 15625 ∧ (2 : Rat) < f 1 ∧ f 1 < 3 := by
  rcases expLaw_pinch_bounds hf (n := 6) (by decide) with ⟨hlo, hhi⟩
  have hv1 : ratPow (1 + (1 : Rat) / ((6 : Nat) : Rat)) 6 = 117649 / 46656 := by simp only [ratPow]; grind
  have hv2 : ratPow (((6 : Nat) : Rat) / ((6 - 1 : Nat) : Rat)) 6 = 46656 / 15625 := by simp only [ratPow]; grind
  rw [hv1] at hlo; rw [hv2] at hhi
  exact ⟨hlo, hhi, by grind, by grind⟩

/-- **Theorem 4b (Log-Coordinate Rescaling Law & Uniqueness of Base `e`):**
    Any rescaled rate `c` corresponds to changing the logarithmic ruler by `t ↦ c·t` (`b^t = e^{c·t}`):
    `IsExpLaw (fun t => exp(c·t)) c`, so the unique base whose logarithmic slope at `1` equals `1`
    is `c = 1` (`e` itself!). -/
theorem expSeries_rescaled_velocity (c : Rat) :
    ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
      ∀ h : Rat, h ≠ 0 → ratAbs h ≤ δ →
        ∀ N : Nat, 1 ≤ N →
          ratAbs ((expSeries (c * h) N - 1) / h - c) ≤ ε := by
  intro ε hε
  rcases qExp_unit_velocity (qScale c qOne) ε hε with ⟨δ, hδ, hstep⟩
  refine ⟨δ, hδ, fun h hh0 hhd N hN => ?_⟩
  have h1 := (hstep h hh0 hhd N hN).1
  have hsc : qScale h (qScale c qOne) = qScale (c * h) qOne := by
    rw [← qScale_mul]; congr 1; grind
  rw [hsc, qExp_real] at h1
  simp only [qSub, qScale, qOne] at h1
  grind

/-- Helper: `expSeries 0 N = 1` for every `N`. -/
theorem expSeries_zero (N : Nat) : expSeries 0 N = 1 := by
  induction N with
  | zero => simp [expSeries, sumFirst, ratPow, fact]; grind
  | succ k ih =>
      change expSeries 0 k + ratPow 0 (k + 1) / (fact (k + 1) : Rat) = 1
      rw [ih, ratPow_zero_left (by omega)]; grind

/-- **Theorem 4c (Strict Positivity Tail of Real Unit Motion `expSeries`):**
    For EVERY `x : Rat`, `expSeries x N` is eventually bounded strictly above `0`! -/
theorem expSeries_pos_tail (x : Rat) :
    ∃ c : Rat, 0 < c ∧ ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → c ≤ expSeries x N := by
  rcases isCauchy_bounded (expSeries_cauchy (-x)) with ⟨M, hM, hbdM⟩
  have hmul_one : CauchyEq (fun N => expSeries x N * expSeries (-x) N) (fun _ => 1) := by
    have h := expSeries_mul_add x (-x)
    have hz : x + -x = 0 := by grind
    rw [hz] at h
    have he0 : expSeries 0 = fun _ => 1 := by funext N; exact expSeries_zero N
    rwa [he0] at h
  have hsq : CauchyEq (fun N => expSeries (x / 2) N * expSeries (x / 2) N) (expSeries x) := by
    have h := expSeries_mul_add (x / 2) (x / 2)
    have hh : x / 2 + x / 2 = x := by grind
    rwa [hh] at h
  rcases hmul_one (1 / 2) (by grind) with ⟨N₁, hN₁⟩
  rcases hsq (1 / (4 * M)) (rat_div_pos (by grind) (by grind)) with ⟨N₂, hN₂⟩
  refine ⟨1 / (2 * M), rat_div_pos (by grind) (by grind), Nat.max N₁ N₂, fun N hN => ?_⟩
  have h1 := (ratAbs_le_iff _ _).mp (hN₁ N (Nat.le_trans (Nat.le_max_left _ _) hN))
  have h2 := (ratAbs_le_iff _ _).mp (hN₂ N (Nat.le_trans (Nat.le_max_right _ _) hN))
  have hsq_nn : 0 ≤ expSeries (x / 2) N * expSeries (x / 2) N := rat_sq_nonneg _
  have hlow_neg : -(1 / (4 * M)) ≤ expSeries x N := by clear hmul_one hsq hN₁ hN₂ hbdM h1; grind
  have hprod_ge : (1 : Rat) / 2 ≤ expSeries x N * expSeries (-x) N := by clear hmul_one hsq hN₁ hN₂ hbdM h2; grind
  have habs_prod : (1 : Rat) / 2 ≤ ratAbs (expSeries x N) * M := by
    have ha : expSeries x N * expSeries (-x) N ≤ ratAbs (expSeries x N * expSeries (-x) N) := by
      unfold ratAbs; split <;> grind
    rw [ratAbs_mul] at ha
    have hm := Rat.mul_le_mul_of_nonneg_left (hbdM N) (ratAbs_nonneg (expSeries x N))
    clear hmul_one hsq hN₁ hN₂ hbdM h1 h2 hsq_nn hlow_neg
    grind
  have habs_ge : 1 / (2 * M) ≤ ratAbs (expSeries x N) := by
    apply (rat_div_le_iff (by grind : (0 : Rat) < 2 * M)).mpr
    clear hmul_one hsq hN₁ hN₂ hbdM h1 h2 hsq_nn hlow_neg hprod_ge
    grind
  unfold ratAbs at habs_ge
  split at habs_ge
  · exact habs_ge
  · have hposM : (0 : Rat) < 1 / (4 * M) := rat_div_pos (by grind) (by grind)
    have h2eq : 1 / (2 * M) = 2 * (1 / (4 * M)) := by
      have hne : M ≠ 0 := by grind
      clear hmul_one hsq hN₁ hN₂ hbdM h1 h2 hsq_nn hlow_neg hprod_ge habs_prod habs_ge
      grind
    clear hmul_one hsq hN₁ hN₂ hbdM h1 h2 hsq_nn hprod_ge habs_prod
    grind

/-- **Theorem 4d (Strict Monotonicity of Real Unit Motion `expSeries`):**
    For any `x < y`, `expSeries y N - expSeries x N` is eventually bounded strictly above `0`
    (`exp(y) > exp(x)`), so along the real axis `ln : ℝ_{>0} → ℝ` is strictly single-valued! -/
theorem expSeries_strict_mono {x y : Rat} (hxy : x < y) :
    ∃ δ : Rat, 0 < δ ∧ ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → δ ≤ expSeries y N - expSeries x N := by
  rcases expSeries_pos_tail x with ⟨c, hc, N₁, hN₁⟩
  have hadd := expSeries_mul_add x (y - x)
  have hsum : x + (y - x) = y := by grind
  rw [hsum] at hadd
  have hd : 0 < y - x := by grind
  have hge_diff : ∀ N : Nat, 1 ≤ N → y - x ≤ expSeries (y - x) N - 1 := by
    intro N hN
    have hsp : N + 1 = 2 + (N - 1) := by omega
    unfold expSeries
    rw [hsp, sumFirst_add]
    have h2 : sumFirst (fun k => ratPow (y - x) k / (fact k : Rat)) 2 = 1 + (y - x) := by
      simp [sumFirst, ratPow, fact]; grind
    rw [h2]
    have hnn : 0 ≤ sumFirst (fun t => ratPow (y - x) (2 + t) / (fact (2 + t) : Rat)) (N - 1) := by
      apply sumFirst_nonneg; intro t _
      exact rat_div_nonneg (ratPow_nonneg (by grind) _) (Rat.natCast_pos.mpr (fact_pos _))
    clear hadd hN₁
    grind
  let δ : Rat := c * (y - x) / 2
  have hδ : 0 < δ := rat_div_pos (Rat.mul_pos hc hd) (by grind)
  rcases hadd δ hδ with ⟨N₂, hN₂⟩
  refine ⟨δ, hδ, Nat.max (Nat.max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 := hN₁ N (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hN)
  have hN2 := (ratAbs_le_iff _ _).mp (hN₂ N (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hN))
  have hN1' : 1 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have hdiff := hge_diff N hN1'
  have hmul := rat_mul_le_mul (by grind : 0 ≤ c) (by grind : 0 ≤ y - x) hN1 hdiff
  have hfac : expSeries x N * expSeries (y - x) N - expSeries x N =
      expSeries x N * (expSeries (y - x) N - 1) := by
    clear hadd hN₁ hN₂ hge_diff hmul; grind
  clear hadd hN₁ hN₂ hge_diff
  grind

private theorem ratAbs_one_div {h : Rat} (hh0 : h ≠ 0) :
    ratAbs (1 / h) = 1 / ratAbs h := by
  have hpos : 0 < ratAbs h := by unfold ratAbs; split <;> grind
  have hmul_abs : ratAbs (1 / h) * ratAbs h = 1 := by
    rw [← ratAbs_mul]
    have : (1 / h) * h = 1 := by grind
    rw [this]; unfold ratAbs; split <;> grind
  have hne : ratAbs h ≠ 0 := by grind
  grind

private theorem log_deriv_comb {h ε a1 b1 a2 b2 om : Rat}
    (hh0 : h ≠ 0)
    (d1 : ratAbs (a1 - b1) ≤ (ε / 4) * ratAbs h)
    (d2 : ratAbs (a2 - b2) ≤ (ε / 4) * ratAbs h)
    (d3 : ratAbs ((1 / h) * (b1 - b2) - om) ≤ ε / 2) :
    ratAbs ((1 / h) * (a1 - a2) - om) ≤ ε := by
  have hsp : (1 / h) * (a1 - a2) - om =
      (1 / h) * ((a1 - b1) + (-(a2 - b2))) + ((1 / h) * (b1 - b2) - om) := by grind
  rw [hsp]
  have t1 := ratAbs_tri ((1 / h) * ((a1 - b1) + (-(a2 - b2)))) ((1 / h) * (b1 - b2) - om)
  rw [ratAbs_mul, ratAbs_one_div hh0] at t1
  have t2 := ratAbs_tri (a1 - b1) (-(a2 - b2))
  rw [ratAbs_neg] at t2
  have hpos_h : 0 < ratAbs h := by unfold ratAbs; split <;> grind
  have hinv_nn : 0 ≤ 1 / ratAbs h := rat_div_nonneg (by grind) hpos_h
  have hm := Rat.mul_le_mul_of_nonneg_left
    (by grind : ratAbs ((a1 - b1) + (-(a2 - b2))) ≤ 2 * ((ε / 4) * ratAbs h)) hinv_nn
  have hcancel : (1 / ratAbs h) * (2 * ((ε / 4) * ratAbs h)) = ε / 2 := by
    have hne : ratAbs h ≠ 0 := by grind
    grind
  grind

/-- **Theorem 4e (Logarithmic Derivative / Self-Ratio Recovers `1` and Every Generator `Ω`!):**
    Just as `1 / 1 = 1` is the static self-ratio fixed point, dividing the instantaneous
    velocity of `t ↦ qExp (t·Ω)` by the state `qExp (t·Ω)` itself recovers the generator `Ω`:
      `((qExp((t+h)Ω) - qExp(tΩ)) / h) · qExp(-tΩ) → Ω`!
    In particular:
      • For `Ω = 1` (`e^t`), the dynamic self-ratio `f'(t)/f(t)` IS literally `1`.
      • For `Ω = n · 1` (`(e^t)^n`), composing unit motion `n` times recovers every number `n`
        as its exact logarithmic velocity! -/
theorem qExp_log_deriv_recovers_generator (Ω : QuatQ) (t : Rat) :
    ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
      ∀ h : Rat, h ≠ 0 → ratAbs h ≤ δ →
        ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
          let vel := qScale (1 / h) (qSub (qExp (qScale (t + h) Ω) N) (qExp (qScale t Ω) N))
          let ratio := qMul vel (qExp (qScale (-t) Ω) N)
          let err := qSub ratio Ω
          ratAbs err.w ≤ ε ∧ ratAbs err.x ≤ ε ∧ ratAbs err.y ≤ ε ∧ ratAbs err.z ≤ ε := by
  intro ε hε
  rcases qExp_unit_velocity Ω (ε / 2) (by grind) with ⟨δ, hδ, hvel⟩
  refine ⟨δ, hδ, fun h hh0 hhd => ?_⟩
  have hcomm1 : qMul (qScale (t + h) Ω) (qScale (-t) Ω) = qMul (qScale (-t) Ω) (qScale (t + h) Ω) := by
    rw [qMul_scale_left, qMul_scale_right, qMul_scale_left, qMul_scale_right, ← qScale_mul, ← qScale_mul]
    congr 1; grind
  have hmul1 := qExp_mul_comm hcomm1
  have hadd1 : qAdd (qScale (t + h) Ω) (qScale (-t) Ω) = qScale h Ω := by
    rw [← qScale_add]; congr 1; grind
  rw [hadd1] at hmul1
  have hmul2 := qExp_mul_neg_eq_one (qScale t Ω)
  have hneg_sc : qNeg (qScale t Ω) = qScale (-t) Ω := by ext <;> simp [qNeg, qScale] <;> grind
  rw [hneg_sc] at hmul2
  have hsub_eq : ∀ N : Nat,
      qMul (qScale (1 / h) (qSub (qExp (qScale (t + h) Ω) N) (qExp (qScale t Ω) N))) (qExp (qScale (-t) Ω) N) =
      qScale (1 / h) (qSub (qMul (qExp (qScale (t + h) Ω) N) (qExp (qScale (-t) Ω) N))
                           (qMul (qExp (qScale t Ω) N) (qExp (qScale (-t) Ω) N))) := by
    intro N
    rw [qMul_scale_left]
    congr 1
    ext <;> simp [qMul, qSub] <;> grind
  let η : Rat := (ε / 4) * ratAbs h
  have hη : 0 < η := Rat.mul_pos (by grind) (by unfold ratAbs; split <;> grind)
  rcases hmul1.1 η hη with ⟨Nw1, hNw1⟩
  rcases hmul1.2.1 η hη with ⟨Nx1, hNx1⟩
  rcases hmul1.2.2.1 η hη with ⟨Ny1, hNy1⟩
  rcases hmul1.2.2.2 η hη with ⟨Nz1, hNz1⟩
  rcases hmul2.1 η hη with ⟨Nw2, hNw2⟩
  rcases hmul2.2.1 η hη with ⟨Nx2, hNx2⟩
  rcases hmul2.2.2.1 η hη with ⟨Ny2, hNy2⟩
  rcases hmul2.2.2.2 η hη with ⟨Nz2, hNz2⟩
  let N1 : Nat := Nat.max (Nat.max Nw1 Nx1) (Nat.max Ny1 Nz1)
  let N2 : Nat := Nat.max (Nat.max Nw2 Nx2) (Nat.max Ny2 Nz2)
  let N₀ : Nat := Nat.max 1 (Nat.max N1 N2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hN_1 : N1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
  have hN_2 : N2 ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN)
  have hv := hvel h hh0 hhd N hN1
  have hN_w1 := hNw1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hN_1))
  have hN_x1 := hNx1 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hN_1))
  have hN_y1 := hNy1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN_1))
  have hN_z1 := hNz1 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN_1))
  have hN_w2 := hNw2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hN_2))
  have hN_x2 := hNx2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hN_2))
  have hN_y2 := hNy2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hN_2))
  have hN_z2 := hNz2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hN_2))
  dsimp only
  rw [hsub_eq N]
  simp only [qSub, qScale] at hv ⊢
  exact ⟨log_deriv_comb hh0 hN_w1 hN_w2 hv.1,
         log_deriv_comb hh0 hN_x1 hN_x2 hv.2.1,
         log_deriv_comb hh0 hN_y1 hN_y2 hv.2.2.1,
         log_deriv_comb hh0 hN_z1 hN_z2 hv.2.2.2⟩

/-- **Theorem 4f (Degree-1 No-Go — No Rational-Valued Natural Exponential Exists):**
    Direct Fourier proof that NO function `f : Rat → Rat` can satisfy `IsExpLaw f 1`.
    (In Section 7 below, Hermite's algebraic finite-difference proof strengthens this to
    `e^q ∉ ℚ` for EVERY nonzero rational `q ∈ ℚ \ {0}`!) -/
private theorem binomial_one_add (x : Rat) (n : Nat) :
    ratPow (1 + x) n = sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x k) (n + 1) := by
  induction n with
  | zero => simp [ratPow, sumFirst, natChoose]; grind
  | succ n ih =>
      rw [ratPow_succ, ih]
      have hmul_x : sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x k) (n + 1) * (1 + x) =
          sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x k) (n + 1) +
          sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x (k + 1)) (n + 1) := by
        rw [← sumFirst_mul_right]
        have hcongr :
            sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x k * (1 + x)) (n + 1) =
            sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x k +
              ((natChoose n k : Nat) : Rat) * ratPow x (k + 1)) (n + 1) := by
          apply sumFirst_congr; intro k _; rw [ratPow_succ]; grind
        rw [hcongr, sumFirst_add_fn]
      rw [hmul_x]
      conv => rhs; rw [sumFirst_shift _ (n + 1)]
      conv => lhs; lhs; rw [sumFirst_shift _ n]
      have hpad :
          sumFirst (fun k => ((natChoose n (k + 1) : Nat) : Rat) * ratPow x (k + 1)) n =
          sumFirst (fun k => ((natChoose n (k + 1) : Nat) : Rat) * ratPow x (k + 1)) (n + 1) := by
        simp only [sumFirst, natChoose_gt_zero (n := n) (k := n + 1) (by omega)]; grind
      have hmid :
          sumFirst (fun k => ((natChoose n (k + 1) : Nat) : Rat) * ratPow x (k + 1)) n +
          sumFirst (fun k => ((natChoose n k : Nat) : Rat) * ratPow x (k + 1)) (n + 1) =
          sumFirst (fun k => ((natChoose (n + 1) (k + 1) : Nat) : Rat) * ratPow x (k + 1)) (n + 1) := by
        rw [hpad, ← sumFirst_add_fn]
        apply sumFirst_congr; intro k _; simp only [natChoose, Rat.natCast_add]; grind
      have h0eq : ((natChoose n 0 : Nat) : Rat) * ratPow x 0 =
          ((natChoose (n + 1) 0 : Nat) : Rat) * ratPow x 0 := by simp [natChoose]
      grind

private theorem fallFact_div_bounds {m k : Nat} (hm : 1 ≤ m) :
    ((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k ≤ 1 ∧
    (k ≤ m → 1 - ((k * k : Nat) : Rat) / (m : Rat) ≤ ((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k) := by
  have hm_pos : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr hm
  have h1 : ((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k ≤ 1 := by
    have hnat : fallFact m k ≤ m ^ k := by
      induction k with
      | zero => simp [fallFact]
      | succ k ih => simp only [fallFact, Nat.pow_succ]; exact Nat.mul_le_mul ih (Nat.sub_le m k)
    have hrat : ((fallFact m k : Nat) : Rat) ≤ ratPow (m : Rat) k := by
      rw [ratPow_natCast]; exact Rat.natCast_le_natCast.mpr hnat
    exact (rat_div_le_iff (ratPow_pos hm_pos k)).mpr (by grind)
  have h2 : ∀ j : Nat, j ≤ m → 1 - ((j * j : Nat) : Rat) / (m : Rat) ≤
      ((fallFact m j : Nat) : Rat) / ratPow (m : Rat) j := by
    intro j
    induction j with
    | zero => intro _; simp [fallFact, ratPow]; grind
    | succ j ih =>
        intro hjm
        have hprev := ih (by omega)
        have hpos_j : 0 < ratPow (m : Rat) j := ratPow_pos hm_pos j
        have hcast : ((fallFact m (j + 1) : Nat) : Rat) / ratPow (m : Rat) (j + 1) =
            (((fallFact m j : Nat) : Rat) / ratPow (m : Rat) j) * (1 - (j : Rat) / (m : Rat)) := by
          simp only [fallFact, ratPow, Rat.natCast_mul]
          have hsub : ((m - j : Nat) : Rat) = (m : Rat) - (j : Rat) := by
            have hadd : (m - j) + j = m := by omega
            have hc : (((m - j) + j : Nat) : Rat) = (m : Rat) := congrArg (fun a : Nat => (a : Rat)) hadd
            rw [Rat.natCast_add] at hc; grind
          rw [hsub]
          have hne1 : ratPow (m : Rat) j ≠ 0 := by grind
          have hne2 : (m : Rat) ≠ 0 := by grind
          grind
        rw [hcast]
        have hjm_rat : (j : Rat) / (m : Rat) ≤ 1 :=
          (rat_div_le_iff hm_pos).mpr (by have := Rat.natCast_le_natCast.mpr (by omega : j ≤ m); grind)
        have hmul := Rat.mul_le_mul_of_nonneg_right hprev (by grind : 0 ≤ 1 - (j : Rat) / (m : Rat))
        have hprod_ge : 1 - (((j + 1) * (j + 1) : Nat) : Rat) / (m : Rat) ≤
            (1 - ((j * j : Nat) : Rat) / (m : Rat)) * (1 - (j : Rat) / (m : Rat)) := by
          have hnn : 0 ≤ (((j * j : Nat) : Rat) / (m : Rat)) * ((j : Rat) / (m : Rat)) :=
            Rat.mul_nonneg (rat_div_nonneg Rat.natCast_nonneg hm_pos) (rat_div_nonneg Rat.natCast_nonneg hm_pos)
          have hnat_le : j * j + j ≤ (j + 1) * (j + 1) := by
            have : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
              rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
            omega
          have hrat_le : ((j * j : Nat) : Rat) + (j : Rat) ≤ (((j + 1) * (j + 1) : Nat) : Rat) := by
            have h := Rat.natCast_le_natCast.mpr hnat_le
            rw [Rat.natCast_add] at h; exact h
          have hdiv := rat_div_le_div_of_le_left hrat_le hm_pos
          grind
        grind
  exact ⟨h1, h2 k⟩

theorem one_add_inv_pow_eq_sum (m : Nat) (hm : 1 ≤ m) :
    ratPow (1 + (1 : Rat) / (m : Rat)) m =
      sumFirst (fun k => (((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k) / (fact k : Rat)) (m + 1) := by
  rw [binomial_one_add]
  apply sumFirst_congr
  intro k _
  have hm0 : (m : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hm; grind
  have hfk0 : (fact k : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos k); grind
  have hpm0 : ratPow (m : Rat) k ≠ 0 := by
    have := ratPow_pos (Rat.natCast_pos.mpr hm) k; grind
  rw [ratPow_inv_one hm0 k]
  have hcf : ((natChoose m k : Nat) : Rat) * (fact k : Rat) = ((fallFact m k : Nat) : Rat) := by
    have h := congrArg (fun a : Nat => (a : Rat)) (natChoose_mul_fact m k)
    simpa only [Rat.natCast_mul] using h
  grind

theorem expSeries_one_tail_le (N d : Nat) (hN : 1 ≤ N) :
    expSeries 1 (N + d) - expSeries 1 N ≤ 1 / ((fact N : Rat) * (N : Rat)) := by
  have htail_eq : expSeries 1 (N + d) - expSeries 1 N =
      sumFirst (fun j => (1 : Rat) / (fact (N + 1 + j) : Rat)) d := by
    unfold expSeries
    have hsp : N + d + 1 = (N + 1) + d := by omega
    rw [hsp, sumFirst_add]
    have h1 : ∀ j, j < d →
        ratPow (1 : Rat) (N + 1 + j) / (fact (N + 1 + j) : Rat) =
        (1 : Rat) / (fact (N + 1 + j) : Rat) := fun j _ => by rw [ratPow_one_left]
    have hc := sumFirst_congr h1
    grind
  rw [htail_eq]
  have hfact_lower : ∀ j : Nat, fact N * (N + 1) ^ (j + 1) ≤ fact (N + 1 + j) := by
    intro j
    induction j with
    | zero =>
        change fact N * (N + 1) ^ 1 ≤ fact (N + 1)
        rw [Nat.pow_one, fact, Nat.mul_comm]
        exact Nat.le_refl _
    | succ j ih =>
        have hidx : N + 1 + (j + 1) = (N + 1 + j) + 1 := by omega
        rw [hidx, fact, Nat.pow_succ, ← Nat.mul_assoc]
        have hstep1 : fact N * (N + 1) ^ (j + 1) * (N + 1) ≤ fact (N + 1 + j) * (N + 1) :=
          Nat.mul_le_mul_right (N + 1) ih
        have hstep2 : fact (N + 1 + j) * (N + 1) ≤ fact (N + 1 + j) * (N + 1 + j + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_comm (N + 1 + j + 1) (fact (N + 1 + j))]
        exact Nat.le_trans hstep1 hstep2
  have hterm_le : ∀ j, j < d →
      (1 : Rat) / (fact (N + 1 + j) : Rat) ≤
      (1 / (fact N : Rat)) * ratPow ((1 : Rat) / ((N + 1 : Nat) : Rat)) (j + 1) := by
    intro j _
    have hnat := hfact_lower j
    have hrat : (fact N : Rat) * ratPow ((N + 1 : Nat) : Rat) (j + 1) ≤ (fact (N + 1 + j) : Rat) := by
      have h := Rat.natCast_le_natCast.mpr hnat
      rw [Rat.natCast_mul, ← ratPow_natCast] at h; exact h
    have hpos_lhs : (0 : Rat) < (fact N : Rat) * ratPow ((N + 1 : Nat) : Rat) (j + 1) :=
      Rat.mul_pos (Rat.natCast_pos.mpr (fact_pos N)) (ratPow_pos (Rat.natCast_pos.mpr (Nat.succ_pos N)) (j + 1))
    have hinv := rat_inv_le_inv hpos_lhs hrat
    have hne1 : (fact N : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos N); grind
    have hne2 : ((N + 1 : Nat) : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (Nat.succ_pos N); grind
    have hne3 : ratPow ((N + 1 : Nat) : Rat) (j + 1) ≠ 0 := by
      have := ratPow_pos (Rat.natCast_pos.mpr (Nat.succ_pos N)) (j + 1); grind
    rw [ratPow_inv_one hne2 (j + 1), rat_one_div_mul_one_div hne1 hne3]
    exact hinv
  have hsum_le := sumFirst_le_sumFirst hterm_le
  rw [sumFirst_mul_left] at hsum_le
  have hgeom : sumFirst (fun j => ratPow ((1 : Rat) / ((N + 1 : Nat) : Rat)) (j + 1)) d ≤ 1 / (N : Rat) := by
    have hclosed : ∀ n : Nat,
        sumFirst (fun j => ratPow ((1 : Rat) / ((N + 1 : Nat) : Rat)) (j + 1)) n =
        (1 - ratPow ((1 : Rat) / ((N + 1 : Nat) : Rat)) n) / (N : Rat) := by
      intro n
      induction n with
      | zero => simp [sumFirst, ratPow]; grind
      | succ n ih =>
          simp only [sumFirst, ih]
          rw [ratPow_succ]
          have hNpos : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN
          have hN0 : (N : Rat) ≠ 0 := by grind
          have hN1_eq : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by rw [Rat.natCast_add]; rfl
          have hN10 : ((N + 1 : Nat) : Rat) ≠ 0 := by grind
          grind
    rw [hclosed]
    have hnn : 0 ≤ ratPow ((1 : Rat) / ((N + 1 : Nat) : Rat)) d :=
      ratPow_nonneg (rat_div_nonneg (by grind) (Rat.natCast_pos.mpr (Nat.succ_pos N))) d
    exact rat_div_le_div_of_le_left (by grind) (Rat.natCast_pos.mpr hN)
  have hfn_pos : (0 : Rat) < (fact N : Rat) := Rat.natCast_pos.mpr (fact_pos N)
  have hfn_ne : (fact N : Rat) ≠ 0 := by grind
  have hN_ne : (N : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hN; grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hgeom (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hfn_pos)
  rw [rat_one_div_mul_one_div hfn_ne hN_ne] at hmul
  grind

theorem expSeries_one_upper_bound {f : Rat → Rat} (hf : IsExpLaw f 1) (N : Nat) (hN : 1 ≤ N) :
    expSeries 1 N < f 1 ∧ f 1 ≤ expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat)) := by
  have hlow_N : ∀ K : Nat, 1 ≤ K → expSeries 1 K ≤ f 1 := by
    intro K hK
    have hge_eps : ∀ ε : Rat, 0 < ε → expSeries 1 K - ε ≤ f 1 := by
      intro ε hε
      let C : Rat := ((K + 1 : Nat) : Rat) * ((K * K : Nat) : Rat)
      have hC_nn : 0 ≤ C := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
      rcases exists_nat_div_le C ε hC_nn hε with ⟨M₀, hM₀, hM⟩
      let m : Nat := Nat.max M₀ (Nat.max K 2)
      have hm_ge2 : 2 ≤ m := Nat.le_trans (Nat.le_max_right K 2) (Nat.le_max_right M₀ _)
      have hm_geK : K ≤ m := Nat.le_trans (Nat.le_max_left K 2) (Nat.le_max_right M₀ _)
      have hm_pos : 1 ≤ m := by omega
      have hpinch := (expLaw_pinch_bounds hf hm_ge2).1
      rw [one_add_inv_pow_eq_sum m hm_pos] at hpinch
      have htrunc :
          sumFirst (fun k => (((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k) / (fact k : Rat)) (K + 1) ≤
          sumFirst (fun k => (((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k) / (fact k : Rat)) (m + 1) := by
        have hsp : m + 1 = (K + 1) + (m - K) := by omega
        conv => rhs; rw [hsp, sumFirst_add]
        have hnn : 0 ≤ sumFirst (fun j => (((fallFact m (K + 1 + j) : Nat) : Rat) /
            ratPow (m : Rat) (K + 1 + j)) / (fact (K + 1 + j) : Rat)) (m - K) := by
          apply sumFirst_nonneg; intro j _
          exact rat_div_nonneg
            (rat_div_nonneg Rat.natCast_nonneg (ratPow_pos (Rat.natCast_pos.mpr hm_pos) _))
            (Rat.natCast_pos.mpr (fact_pos _))
        grind
      have hterm_ge : ∀ k, k < K + 1 →
          (1 : Rat) / (fact k : Rat) - ((K * K : Nat) : Rat) / (m : Rat) ≤
          (((fallFact m k : Nat) : Rat) / ratPow (m : Rat) k) / (fact k : Rat) := by
        intro k hk
        have hfb := (fallFact_div_bounds hm_pos (k := k)).2 (by omega)
        have hfk_pos : (0 : Rat) < (fact k : Rat) := Rat.natCast_pos.mpr (fact_pos k)
        have hdiv := rat_div_le_div_of_le_left hfb hfk_pos
        have hk_le : ((k * k : Nat) : Rat) ≤ ((K * K : Nat) : Rat) :=
          Rat.natCast_le_natCast.mpr (Nat.mul_le_mul (by omega) (by omega))
        have hfk_ge1 : (1 : Rat) ≤ (fact k : Rat) := Rat.natCast_le_natCast.mpr (fact_pos k)
        have hm_rpos : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr hm_pos
        have herr1 : ((k * k : Nat) : Rat) / (m : Rat) / (fact k : Rat) ≤ ((k * k : Nat) : Rat) / (m : Rat) :=
          (rat_div_le_iff hfk_pos).mpr (by
            have := Rat.mul_le_mul_of_nonneg_left hfk_ge1
              (rat_div_nonneg (Rat.natCast_nonneg (a := k * k)) hm_rpos)
            grind)
        have herr2 : ((k * k : Nat) : Rat) / (m : Rat) ≤ ((K * K : Nat) : Rat) / (m : Rat) :=
          rat_div_le_div_of_le_left hk_le hm_rpos
        grind
      have hsum_ge := sumFirst_le_sumFirst hterm_ge
      rw [sumFirst_sub_fn, sumFirst_const] at hsum_ge
      have hexp_eq : sumFirst (fun k => (1 : Rat) / (fact k : Rat)) (K + 1) = expSeries 1 K := by
        unfold expSeries; apply sumFirst_congr; intro k _; rw [ratPow_one_left]
      rw [hexp_eq] at hsum_ge
      have hC_eps : ((K + 1 : Nat) : Rat) * (((K * K : Nat) : Rat) / (m : Rat)) ≤ ε := by
        have hm_eps := hM m (Nat.le_max_left M₀ _)
        simp only [C] at hm_eps; grind
      grind
    apply Decidable.byContradiction
    intro hgt
    have hε : 0 < expSeries 1 K - f 1 := by grind
    have h := hge_eps ((expSeries 1 K - f 1) / 2) (by grind)
    grind
  have hstrict : expSeries 1 N < f 1 := by
    have hN1 := hlow_N (N + 1) (by omega)
    have hstep : expSeries 1 (N + 1) = expSeries 1 N + 1 / (fact (N + 1) : Rat) := by
      unfold expSeries
      change sumFirst (fun k => ratPow (1 : Rat) k / (fact k : Rat)) (N + 1) +
        ratPow (1 : Rat) (N + 1) / (fact (N + 1) : Rat) = _
      rw [ratPow_one_left]
    have hpos : (0 : Rat) < 1 / (fact (N + 1) : Rat) :=
      rat_div_pos (by grind) (Rat.natCast_pos.mpr (fact_pos (N + 1)))
    grind
  have hup : f 1 ≤ expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat)) := by
    have hle_eps : ∀ ε : Rat, 0 < ε → f 1 ≤ expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat)) + ε := by
      intro ε hε
      rcases exists_nat_div_le 6 ε (by grind) hε with ⟨M₀, hM₀, hM⟩
      let m : Nat := Nat.max M₀ (Nat.max (N + 1) 2)
      have hm_ge2 : 2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hm_geN1 : N + 1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hm_pos : 1 ≤ m := by omega
      have hpinch := (expLaw_pinch_bounds hf hm_ge2).2
      have hratio_eq : (m : Rat) / ((m - 1 : Nat) : Rat) = 1 + 1 / ((m - 1 : Nat) : Rat) := by
        have hcast : ((m - 1 : Nat) : Rat) = (m : Rat) - 1 := by
          have hn1 : (m - 1) + 1 = m := by omega
          have hc : (((m - 1) + 1 : Nat) : Rat) = (m : Rat) := congrArg (fun k : Nat => (k : Rat)) hn1
          rw [Rat.natCast_add] at hc; grind
        have hne : ((m - 1 : Nat) : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (by omega : 0 < m - 1); grind
        grind
      rw [hratio_eq] at hpinch
      have hpow_split : ratPow (1 + 1 / ((m - 1 : Nat) : Rat)) m =
          ratPow (1 + 1 / ((m - 1 : Nat) : Rat)) (m - 1) * (1 + 1 / ((m - 1 : Nat) : Rat)) := by
        have hmeq : m = (m - 1) + 1 := by omega
        conv => lhs; arg 2; rw [hmeq]
        rfl
      rw [hpow_split, one_add_inv_pow_eq_sum (m - 1) (by omega)] at hpinch
      have hsum_le_exp :
          sumFirst (fun k => (((fallFact (m - 1) k : Nat) : Rat) / ratPow ((m - 1 : Nat) : Rat) k) / (fact k : Rat)) ((m - 1) + 1) ≤
          expSeries 1 (m - 1) := by
        unfold expSeries
        apply sumFirst_le_sumFirst
        intro k _
        rw [ratPow_one_left]
        exact rat_div_le_div_of_le_left (fallFact_div_bounds (by omega : 1 ≤ m - 1) (k := k)).1
          (Rat.natCast_pos.mpr (fact_pos k))
      have hexp_le_tail : expSeries 1 (m - 1) ≤ expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat)) := by
        have hsp : m - 1 = N + (m - 1 - N) := by omega
        have ht := expSeries_one_tail_le N (m - 1 - N) hN
        rw [← hsp] at ht; grind
      have hexp_le_3 : expSeries 1 (m - 1) ≤ 3 := by
        have hlo := hlow_N (m - 1) (by omega)
        have hlt3 := (expLaw_pinches_e hf).2.2.2
        grind
      have h1 : f 1 ≤ expSeries 1 (m - 1) * (1 + 1 / ((m - 1 : Nat) : Rat)) := by
        have hpos_fac : 0 ≤ 1 + 1 / ((m - 1 : Nat) : Rat) := by
          have := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (Rat.natCast_pos.mpr (by omega : 0 < m - 1)); grind
        have hmul := Rat.mul_le_mul_of_nonneg_right hsum_le_exp hpos_fac
        exact Rat.le_trans hpinch hmul
      have h2 : expSeries 1 (m - 1) * (1 / ((m - 1 : Nat) : Rat)) ≤ 6 / (m : Rat) := by
        have hpos_nm1 : (0 : Rat) < ((m - 1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
        have hpos_m : (0 : Rat) < (m : Rat) := Rat.natCast_pos.mpr hm_pos
        have hm3 : expSeries 1 (m - 1) * (1 / ((m - 1 : Nat) : Rat)) ≤ 3 / ((m - 1 : Nat) : Rat) := by
          have hm := Rat.mul_le_mul_of_nonneg_right hexp_le_3 (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hpos_nm1)
          have : (3 : Rat) * (1 / ((m - 1 : Nat) : Rat)) = 3 / ((m - 1 : Nat) : Rat) := by
            rw [Rat.div_def, Rat.div_def]; simp
          rwa [this] at hm
        have h36 : 3 / ((m - 1 : Nat) : Rat) ≤ 6 / (m : Rat) := by
          have hnat : 3 * m ≤ 6 * (m - 1) := by omega
          have hrat : (3 : Rat) * (m : Rat) ≤ 6 * ((m - 1 : Nat) : Rat) := by
            have h := Rat.natCast_le_natCast.mpr hnat
            have h3 : ((3 : Nat) : Rat) = 3 := by decide
            have h6 : ((6 : Nat) : Rat) = 6 := by decide
            rw [Rat.natCast_mul, Rat.natCast_mul, h3, h6] at h
            exact h
          have h1' : (3 : Rat) / ((m - 1 : Nat) : Rat) * (m : Rat) ≤ 6 := by
            have hne : ((m - 1 : Nat) : Rat) ≠ 0 := by grind
            have hmul := Rat.mul_le_mul_of_nonneg_right hrat (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hpos_nm1)
            clear hlow_N hM hpinch hsum_le_exp hexp_le_tail hexp_le_3 h1 hm3 hnat hrat
            grind
          exact (rat_le_div_iff hpos_m).mpr h1'
        exact Rat.le_trans hm3 h36
      have hm_eps : 6 / (m : Rat) ≤ ε := hM m (Nat.le_max_left M₀ _)
      have hdist : expSeries 1 (m - 1) * (1 + 1 / ((m - 1 : Nat) : Rat)) =
          expSeries 1 (m - 1) + expSeries 1 (m - 1) * (1 / ((m - 1 : Nat) : Rat)) := by
        rw [Rat.mul_add, Rat.mul_one]
      rw [hdist] at h1
      clear hlow_N hM hpinch hsum_le_exp hexp_le_3 hdist
      grind
    apply Decidable.byContradiction
    intro hgt
    have hε : 0 < f 1 - (expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat))) := by grind
    have h := hle_eps ((f 1 - (expSeries 1 N + 1 / ((fact N : Rat) * (N : Rat)))) / 2) (by grind)
    grind
  exact ⟨hstrict, hup⟩

theorem no_rat_valued_natural_exp : ¬ ∃ f : Rat → Rat, IsExpLaw f 1 := by
  rintro ⟨f, hf⟩
  let r : Rat := f 1
  let N : Nat := Nat.max r.den 2
  have hN_ge2 : 2 ≤ N := Nat.le_max_right _ _
  have hN_pos : 1 ≤ N := by omega
  have hden_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hden_le_N : r.den ≤ N := Nat.le_max_left _ _
  have hden_dvd_factN : r.den ∣ fact N := by
    have h1 : r.den ∣ fact r.den := by
      cases hd : r.den with
      | zero => omega
      | succ k => simp only [fact]; exact Nat.dvd_mul_right (k + 1) (fact k)
    exact Nat.dvd_trans h1 (fact_dvd_fact hden_le_N)
  have hfactN_f1_int : ∃ a : Int, ((fact N : Nat) : Rat) * f 1 = (a : Rat) := by
    rcases hden_dvd_factN with ⟨q, hq⟩
    refine ⟨(q : Int) * r.num, ?_⟩
    have hr : f 1 = (r.num : Rat) / (r.den : Rat) := rat_eq_num_div_den r
    rw [hr]
    have hcast_f : ((fact N : Nat) : Rat) = (r.den : Rat) * (q : Rat) := by
      rw [hq, Rat.natCast_mul]
    have hden0 : (r.den : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hden_pos; grind
    rw [hcast_f, Rat.intCast_mul]
    have hq_eq : ((q : Int) : Rat) = (q : Rat) := rfl
    rw [hq_eq]; grind
  have hfactN_sum_int : ∃ b : Nat, ((fact N : Nat) : Rat) * expSeries 1 N = (b : Rat) := by
    have haux : ∀ k : Nat, k ≤ N + 1 →
        ∃ b : Nat, ((fact N : Nat) : Rat) * sumFirst (fun j => ratPow (1 : Rat) j / (fact j : Rat)) k = (b : Rat) := by
      intro k
      induction k with
      | zero => intro _; refine ⟨0, ?_⟩; simp [sumFirst]
      | succ k ih =>
          intro hk
          rcases ih (by omega) with ⟨b, hb⟩
          have hk_le_N : k ≤ N := by omega
          rcases rat_cast_dvd_int (fact_pos k) (fact_dvd_fact hk_le_N) with ⟨m, hm⟩
          refine ⟨b + m, ?_⟩
          simp only [sumFirst]
          rw [Rat.mul_add, hb, ratPow_one_left, Rat.natCast_add]
          have hterm : ((fact N : Nat) : Rat) * ((1 : Rat) / (fact k : Rat)) = (m : Rat) := by
            rw [← hm]; grind
          rw [hterm]
    exact haux (N + 1) (Nat.le_refl _)
  rcases hfactN_f1_int with ⟨a, ha⟩
  rcases hfactN_sum_int with ⟨b, hb⟩
  rcases expSeries_one_upper_bound hf N hN_pos with ⟨hlo, hhi⟩
  have hfn_pos : (0 : Rat) < ((fact N : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos N)
  have hN_rpos : (0 : Rat) < (N : Rat) := Rat.natCast_pos.mpr hN_pos
  have hdiff_pos : 0 < ((fact N : Nat) : Rat) * (f 1 - expSeries 1 N) :=
    Rat.mul_pos hfn_pos (by grind)
  have hdiff_lt1 : ((fact N : Nat) : Rat) * (f 1 - expSeries 1 N) < 1 := by
    have hmul := Rat.mul_le_mul_of_nonneg_left (by grind : f 1 - expSeries 1 N ≤ 1 / ((fact N : Rat) * (N : Rat)))
      (by grind : (0 : Rat) ≤ ((fact N : Nat) : Rat))
    have hcancel : ((fact N : Nat) : Rat) * (1 / ((fact N : Rat) * (N : Rat))) = 1 / (N : Rat) := by
      have hne1 : ((fact N : Nat) : Rat) ≠ 0 := by grind
      have hne2 : (N : Rat) ≠ 0 := by grind
      grind
    rw [hcancel] at hmul
    have hN_gt1 : (1 : Rat) < (N : Rat) := by
      have : ((1 : Nat) : Rat) < (N : Rat) := Rat.natCast_lt_natCast.mpr (by omega); grind
    have hlt1 : 1 / (N : Rat) < 1 := (rat_div_lt_iff hN_rpos).mpr (by grind)
    grind
  let M : Int := a - (b : Int)
  have hM_eq : (M : Rat) = ((fact N : Nat) : Rat) * (f 1 - expSeries 1 N) := by
    simp only [M]; rw [Rat.intCast_sub]
    have hbn : ((b : Int) : Rat) = (b : Rat) := rfl
    rw [hbn]; grind
  have hM_gt0 : (0 : Int) < M := by
    apply Decidable.byContradiction; intro hle
    have hr : (M : Rat) ≤ ((0 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    grind
  have hM_ge1 : (1 : Int) ≤ M := by omega
  have hM_rge1 : ((1 : Int) : Rat) ≤ (M : Rat) := Rat.intCast_le_intCast.mpr hM_ge1
  grind

-- =====================================================================
-- 5. IMMEDIATE STRUCTURAL EDGE CASES OF `qExp` & UNIFIED `Kernel.Axioms`
-- =====================================================================

/-- **Edge Case 1 (The Zero Horizon — `0` Is Unreachable in Finite Logarithmic Time):**
    Because `qExp Ω · qExp (-Ω) ~ 1` for EVERY quaternion generator `Ω ∈ ℍ`, `qExp Ω`
    can NEVER converge to `0` (`qZero`). Reaching `0` requires `-∞` in log-space. -/
theorem qExp_never_zero (Ω : QuatQ) : ¬ QCauchyEq (qExp Ω) (fun _ => qZero) := by
  intro hz
  have hprod_one := qExp_mul_neg_eq_one Ω
  have hprod_zero : QCauchyEq (fun N => qMul (qExp Ω N) (qExp (qNeg Ω) N)) (fun _ => qZero) := by
    have hmul := qcauchyEq_mul (qExp_cauchy Ω) (qExp_cauchy (qNeg Ω)) hz (qcauchyEq_refl (qExp (qNeg Ω)))
    have h0 : (fun N => qMul qZero (qExp (qNeg Ω) N)) = fun _ => qZero := by
      funext N; exact qMul_zero_left _
    rwa [h0] at hmul
  have hone_zero : CauchyEq (fun _ => (1 : Rat)) (fun _ => (0 : Rat)) :=
    cauchyEq_trans (cauchyEq_symm hprod_one.1) hprod_zero.1
  have h10 : (1 : Rat) = 0 := cauchyEq_const_eq hone_zero
  grind

/-- **Edge Case 2 (3D Non-Commutativity — Baker–Campbell–Hausdorff Quadratic Defect):**
    In logarithmic coordinates, `exp(A)·exp(B) = exp(A + B)` holds whenever `A` and `B`
    commute (`qExp_mul_comm`). In full 3D/4D quaternion space, expanding `exp(tA)·exp(tB)`
    vs. `exp(t(A + B))` to order `t²` reveals the EXACT commutator defect `(1/2)·[A, B]`:
      `qExp(tA, 2)·qExp(tB, 2) - qExp(t(A+B), 2) = (t² / 2)·[A, B] + O(t³)`!
    For orthogonal 3D axes `i, j`, `[i, j] = 2k ≠ 0`, so composing distinct 3D turns
    strictly bends out of naive additive log-space into the orthogonal commutator axis! -/
theorem qExp_bch_quadratic_defect (A B : QuatQ) (t : Rat) :
    qSub (qMul (qExp (qScale t A) 2) (qExp (qScale t B) 2))
         (qExp (qScale t (qAdd A B)) 2) =
      qAdd (qScale (t * t / 2) (qComm A B))
        (qAdd (qScale (t * t * t / 2) (qAdd (qMul (qMul A A) B) (qMul A (qMul B B))))
              (qScale (t * t * t * t / 4) (qMul (qMul A A) (qMul B B)))) := by
  have hE : ∀ X : QuatQ, qExp (qScale t X) 2 =
      qAdd (qAdd qOne (qScale t X)) (qScale (t * t / 2) (qMul X X)) := by
    intro X
    have hpow2 : qPow (qScale t X) 2 = qScale (t * t) (qMul X X) := by
      rw [qPow_scale]; congr 1
      · simp [ratPow]
      · simp [qPow, qMul_one_left]
    unfold qExp
    change qAdd (qAdd (qAdd qZero (qScale ((1 : Rat) / (fact 0 : Rat)) (qPow (qScale t X) 0)))
                      (qScale ((1 : Rat) / (fact 1 : Rat)) (qPow (qScale t X) 1)))
                (qScale ((1 : Rat) / (fact 2 : Rat)) (qPow (qScale t X) 2)) = _
    rw [qPow_zero, qPow_one, hpow2, qAdd_zero_left]
    have hf0 : (1 : Rat) / (fact 0 : Rat) = 1 := by simp [fact]; grind
    have hf1 : (1 : Rat) / (fact 1 : Rat) = 1 := by simp [fact]; grind
    have hf2 : (1 : Rat) / (fact 2 : Rat) = 1 / 2 := by simp [fact]
    rw [hf0, hf1, hf2, qScale_one, qScale_one, ← qScale_mul]
    congr 1; congr 1; grind
  rw [hE A, hE B, hE (qAdd A B)]
  -- Purely algebraic quaternion expansion (zero coordinate blowup!):
  rw [qMul_add_left, qMul_add_left, qMul_add_right, qMul_add_right, qMul_add_right,
      qMul_add_right, qMul_add_right, qMul_add_right]
  rw [qMul_one_left, qMul_one_left, qMul_one_left, qMul_one_right, qMul_one_right,
      qMul_scale_left, qMul_scale_left, qMul_scale_left, qMul_scale_left,
      qMul_scale_right, qMul_scale_right, qMul_scale_right, qMul_scale_right,
      qMul_add_left, qMul_add_right, qMul_add_right]
  rw [← qScale_mul, ← qScale_mul, ← qScale_mul, ← qScale_mul,
      qScale_qAdd, qScale_qAdd, qScale_qAdd, qScale_qAdd, qScale_qAdd]
  -- Now every monomial is an atomic `QuatQ` term (`qOne`, `A`, `B`, `AA`, `AB`, `BA`, `BB`, `AAB`, `ABB`, `AABB`)!
  simp only [qComm]
  generalize qMul A A = AA
  generalize qMul A B = AB
  generalize qMul B A = BA
  generalize qMul B B = BB
  generalize qMul AA B = AAB
  generalize qMul A BB = ABB
  generalize qMul AA BB = AABB
  ext <;> simp [qSub, qAdd, qScale] <;> grind

theorem qComm_i_j_eq_two_k : qComm qI qJ = qScale 2 qK := by
  ext <;> simp [qComm, qSub, qMul, qScale, qI, qJ, qK] <;> grind

theorem qComm_i_j_nonzero : qComm qI qJ ≠ qZero := by
  rw [qComm_i_j_eq_two_k]
  intro h
  have hz := congrArg QuatQ.z h
  simp [qScale, qK, qZero] at hz

/-- **Unified with `Kernel.Axioms`:** Pure rule system for unit-motion Cauchy convergence on `ℍ`. -/
inductive EJudgment where
  | cauchyWithin : (Nat → Rat) → Rat → EJudgment
  | isCauchy     : (Nat → Rat) → EJudgment
  | qCauchy      : (Nat → QuatQ) → EJudgment

inductive ERuleId where
  | observeCauchyBound : ERuleId
  | cauchyOmegaLimit   : ERuleId
  | combineQuatCauchy  : ERuleId
  deriving DecidableEq, Repr

abbrev eRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} EJudgment where
  Id := ERuleId
  step
    | .observeCauchyBound =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ seq ε, j = .cauchyWithin seq ε ∧ 0 < ε ∧
            ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → ratAbs (seq m - seq n) ≤ ε
    | .cauchyOmegaLimit => fun P c =>
        ∃ seq,
          P = (fun p => ∃ ε : Rat, 0 < ε ∧ p = .cauchyWithin seq ε) ∧
          c = .isCauchy seq
    | .combineQuatCauchy => fun P c =>
        ∃ q : Nat → QuatQ,
          P = (fun p => p = .isCauchy (fun n => (q n).w) ∨
                        p = .isCauchy (fun n => (q n).x) ∨
                        p = .isCauchy (fun n => (q n).y) ∨
                        p = .isCauchy (fun n => (q n).z)) ∧
          c = .qCauchy q

theorem eRuleSystem_sound {j : EJudgment}
    (hd : Kernel.Axioms.Derives eRuleSystem j) :
    match j with
    | .cauchyWithin seq ε => 0 < ε ∧ ∃ N, ∀ m n, N ≤ m → N ≤ n → ratAbs (seq m - seq n) ≤ ε
    | .isCauchy seq       => IsCauchy seq
    | .qCauchy q          => QCauchy q := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeCauchyBound =>
          rcases h with ⟨_, seq, ε, rfl, hε, hbd⟩
          exact ⟨hε, hbd⟩
      | cauchyOmegaLimit =>
          rcases h with ⟨seq, rfl, rfl⟩
          intro ε hε
          exact (ih (.cauchyWithin seq ε) ⟨ε, hε, rfl⟩).2
      | combineQuatCauchy =>
          rcases h with ⟨q, rfl, rfl⟩
          exact ⟨ih _ (Or.inl rfl),
                 ih _ (Or.inr (Or.inl rfl)),
                 ih _ (Or.inr (Or.inr (Or.inl rfl))),
                 ih _ (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem eRuleSystem_isCauchy {seq : Nat → Rat} (hc : IsCauchy seq) :
    Kernel.Axioms.Derives eRuleSystem (.isCauchy seq) := by
  refine Kernel.Axioms.Derives.step (S := eRuleSystem) .cauchyOmegaLimit ⟨seq, rfl, rfl⟩ ?_
  rintro p ⟨ε, hε, rfl⟩
  exact Kernel.Axioms.Derives.step (S := eRuleSystem) .observeCauchyBound
    ⟨rfl, seq, ε, rfl, hε, hc ε hε⟩ (fun _ hp => False.elim hp)

theorem eRuleSystem_qExp_cauchy (Ω : QuatQ) :
    Kernel.Axioms.Derives eRuleSystem (.qCauchy (qExp Ω)) := by
  have hc := qExp_cauchy Ω
  refine Kernel.Axioms.Derives.step (S := eRuleSystem) .combineQuatCauchy ⟨qExp Ω, rfl, rfl⟩ ?_
  rintro p (rfl | rfl | rfl | rfl)
  · exact eRuleSystem_isCauchy hc.1
  · exact eRuleSystem_isCauchy hc.2.1
  · exact eRuleSystem_isCauchy hc.2.2.1
  · exact eRuleSystem_isCauchy hc.2.2.2

theorem eRuleSystem_cauchy_independent :
    Kernel.Axioms.Independent eRuleSystem .cauchyOmegaLimit := by
  refine ⟨.isCauchy (expSeries 1), eRuleSystem_isCauchy (expSeries_cauchy 1), ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hj : j.val with
      | observeCauchyBound =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, _, heq, _, _⟩; cases heq
      | cauchyOmegaLimit =>
          exact j.property hj
      | combineQuatCauchy =>
          rw [hj] at hstep; rcases hstep with ⟨_, _, heq⟩; cases heq

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms qExp_real
#print axioms qExp_pureUnitIm
#print axioms qExp_cauchy
#print axioms qExp_mul_comm
#print axioms expSeries_mul_add
#print axioms qExp_scale_turn_split
#print axioms qExp_mul_neg_eq_one
#print axioms qExp_pureIm_unit_norm
#print axioms cos_sq_add_sin_sq_eq_one
#print axioms cos_sin_add
#print axioms qExp_unit_velocity
#print axioms expSeries_rescaled_velocity
#print axioms expSeries_strict_mono
#print axioms qExp_log_deriv_recovers_generator
#print axioms expLaw_pinches_e
#print axioms no_rat_valued_natural_exp
#print axioms qExp_never_zero
#print axioms qExp_bch_quadratic_defect
#print axioms eRuleSystem_sound
#print axioms eRuleSystem_qExp_cauchy
#print axioms eRuleSystem_cauchy_independent

end Kernel.E

