import Mirror
import WalkToRH
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The short mirror half carries the whole walk exponent.

At a see-through cutoff N = UU the pairing d ↔ N/d has fixed point U, and the
class identity Σ_{d ≤ N} μ(d)⌊N/d⌋ = 1 splits into a short half (d ≤ U) and a
long half (d > U). The short half

  S(U) = Σ_{d ≤ U} μ(d) ⌊UU / d⌋

uses only the class-only words below the fold. We prove, elementarily:

* `classTheta_of_mirror`:  S(U) ≪ U^(1+θ+ε) for all ε  ⇒  M(N) ≪ N^(θ+ε) for all ε  (0 < θ < 1);
* `mirror_of_classTheta`:  the converse (0 ≤ θ < 1), through the long half;
* `mirror_confines_zeros`: S(U) ≪ U^(1+θ+ε) ⇒ zeros in 1 − θ ≤ Re s ≤ θ (with 047);
* `mirror_implies_RH`:     S(U) ≪ U^(3/2+ε) ⇒ `RiemannHypothesis`.

So the reflection maps walk exponent θ at N to exponent (1+θ)/2 at N (= 1+θ at U),
losing and gaining nothing: the RH content moves intact to a sum of √N terms. -/

open Finset ArithmeticFunction

namespace MirrorRH

/-- The short half of the class identity at the see-through cutoff UU. -/
def shortHalf (U : ℕ) : ℤ := ∑ d ∈ Ioc 0 U, moebius d * ((U * U / d : ℕ) : ℤ)

lemma shortHalf_eq (U : ℕ) :
    shortHalf U = ∑ d ∈ Ioc 0 (Nat.sqrt (U * U)), moebius d * ((U * U / d : ℕ) : ℤ) := by
  rw [Nat.sqrt_eq]; rfl

/-- The short half has mirror exponent θ: S(U) ≪ U^(1+θ+ε) for every ε. -/
def MirrorBound (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ U : ℕ, 1 ≤ U → |(shortHalf U : ℝ)| ≤ C * (U : ℝ) ^ (1 + θ + ε)

/-- The reciprocal class walk m(y) = Σ_{d ≤ y} μ(d)/d. -/
noncomputable def mR (y : ℕ) : ℝ := ∑ d ∈ Ioc 0 y, (moebius d : ℝ) / d

/-- Tangent line of the concave power x^b at y+1. -/
lemma tangent (y : ℕ) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    b * ((y : ℝ) + 1) ^ (b - 1) + (y : ℝ) ^ b ≤ ((y : ℝ) + 1) ^ b := by
  set z : ℝ := (y : ℝ) + 1 with hz
  have hz0 : 0 < z := by positivity
  have hs : (-1 : ℝ) ≤ -1 / z := by
    rw [neg_div, neg_le_neg_iff, div_le_one hz0]; simp [hz]
  have hy : (y : ℝ) = z * (1 + -1 / z) := by field_simp; ring
  have hB := rpow_one_add_le_one_add_mul_self hs hb0.le hb1
  have h1 : (0 : ℝ) ≤ 1 + -1 / z := by linarith
  rw [hy, Real.mul_rpow hz0.le h1, Real.rpow_sub_one hz0.ne']
  have : z ^ b * (1 + -1 / z) ^ b ≤ z ^ b * (1 + b * (-1 / z)) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have e : z ^ b * (1 + b * (-1 / z)) = z ^ b - b * (z ^ b / z) := by field_simp; ring
  linarith

/-- Σ_{d ≤ y} d^a ≤ y^(1+a)/(1+a) for −1 < a ≤ 0. -/
lemma sum_rpow_le {a : ℝ} (ha0 : -1 < a) (ha1 : a ≤ 0) (y : ℕ) :
    ∑ d ∈ Ioc 0 y, (d : ℝ) ^ a ≤ (y : ℝ) ^ (1 + a) / (1 + a) := by
  have hb : 0 < 1 + a := by linarith
  induction y with
  | zero => simp [Real.zero_rpow hb.ne']
  | succ y ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le y)]
    have ht := tangent y hb (by linarith)
    rw [show 1 + a - 1 = a by ring] at ht
    push_cast
    have : ((y : ℝ) + 1) ^ a ≤ (((y : ℝ) + 1) ^ (1 + a) - (y : ℝ) ^ (1 + a)) / (1 + a) := by
      rw [le_div_iff₀ hb]; linarith
    calc ∑ d ∈ Ioc 0 y, (d : ℝ) ^ a + ((y : ℝ) + 1) ^ a
        ≤ (y : ℝ) ^ (1 + a) / (1 + a) +
            (((y : ℝ) + 1) ^ (1 + a) - (y : ℝ) ^ (1 + a)) / (1 + a) := add_le_add ih this
      _ = ((y : ℝ) + 1) ^ (1 + a) / (1 + a) := by ring

/-- Abel: M(y) = (y+1)·m(y) − Σ_{d ≤ y} m(d). -/
lemma abel (y : ℕ) :
    (M y : ℝ) = ((y : ℝ) + 1) * mR y - ∑ d ∈ Ioc 0 y, mR d := by
  induction y with
  | zero => simp [M, mR]
  | succ y ih =>
    have hM : (M (y + 1) : ℝ) = M y + moebius (y + 1) := by
      simp only [M, Icc_one_eq_Ioc]
      rw [sum_Ioc_succ_top (Nat.zero_le y)]; push_cast; ring
    have hm : mR (y + 1) = mR y + (moebius (y + 1) : ℝ) / ((y : ℝ) + 1) := by
      simp only [mR]; rw [sum_Ioc_succ_top (Nat.zero_le y)]; push_cast; ring
    rw [hM, ih, sum_Ioc_succ_top (Nat.zero_le y), hm]
    have hy : (y : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The floors cost at most one per term: |U²·m(U) − S(U)| ≤ U. -/
lemma floor_gap (U : ℕ) : |(U : ℝ) ^ 2 * mR U - shortHalf U| ≤ U := by
  have key : (U : ℝ) ^ 2 * mR U - shortHalf U =
      ∑ d ∈ Ioc 0 U, (moebius d : ℝ) * (((U * U % d : ℕ) : ℝ) / d) := by
    simp only [mR, shortHalf, mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by have := (mem_Ioc.mp hd).1; positivity
    have hc : (U : ℝ) * U = d * ((U * U / d : ℕ) : ℝ) + ((U * U % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (U * U) d).symm
    generalize ((U * U / d : ℕ) : ℝ) = q at hc ⊢
    generalize ((U * U % d : ℕ) : ℝ) = r at hc ⊢
    rw [show (U : ℝ) ^ 2 = d * q + r by rw [← hc]; ring]
    field_simp
    ring
  rw [key]
  calc |∑ d ∈ Ioc 0 U, (moebius d : ℝ) * (((U * U % d : ℕ) : ℝ) / d)|
      ≤ ∑ d ∈ Ioc 0 U, |(moebius d : ℝ) * (((U * U % d : ℕ) : ℝ) / d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Ioc 0 U, (1 : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by have := (mem_Ioc.mp hd).1; positivity
        rw [abs_mul]
        have hmu : |(moebius d : ℝ)| ≤ 1 := by
          have := abs_moebius_le_one (n := d); exact_mod_cast this
        have hfr : |((U * U % d : ℕ) : ℝ) / d| ≤ 1 := by
          rw [abs_of_nonneg (by positivity), div_le_one hd0]
          exact_mod_cast (Nat.mod_lt _ (by exact_mod_cast hd0)).le
        calc |(moebius d : ℝ)| * |((U * U % d : ℕ) : ℝ) / d| ≤ 1 * 1 :=
              mul_le_mul hmu hfr (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = U := by simp

/-- **Mirror exponent θ gives class-walk exponent θ.** -/
theorem classTheta_of_mirror {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : MirrorBound θ) :
    ThetaBound θ M := by
  intro ε hε
  set δ := min ε (1 - θ) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 - θ := min_le_right _ _
  obtain ⟨C₀, hC₀⟩ := h δ hδ0
  set C := max C₀ 0
  set a := θ + δ - 1 with ha
  have ha0 : -1 < a := by linarith
  have ha1 : a ≤ 0 := by linarith
  -- pointwise bound on m
  have hm : ∀ d : ℕ, 1 ≤ d → |mR d| ≤ (C + 1) * (d : ℝ) ^ a := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hS : |(shortHalf d : ℝ)| ≤ C * (d : ℝ) ^ (1 + θ + δ) :=
      (hC₀ d hd).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hg := floor_gap d
    have hsplit : (d : ℝ) ^ (1 + θ + δ) = (d : ℝ) ^ 2 * (d : ℝ) ^ a := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hd0]; congr 1; push_cast; ring
    have hinv : (d : ℝ) ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ a := by
      have : (d : ℝ) ^ (-1 : ℝ) ≤ (d : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hd1 ha0.le
      rw [Real.rpow_neg_one] at this
      have h2 : (d : ℝ) = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ := by field_simp
      calc (d : ℝ) = (d : ℝ) ^ 2 * (d : ℝ)⁻¹ := h2
        _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ a := mul_le_mul_of_nonneg_left this (by positivity)
    have hdd : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have : (d : ℝ) ^ 2 * |mR d| ≤ (d : ℝ) ^ 2 * ((C + 1) * (d : ℝ) ^ a) := by
      have e1 : (d : ℝ) ^ 2 * |mR d| = |(d : ℝ) ^ 2 * mR d| := by
        rw [abs_mul, abs_of_pos hdd]
      have e2 : |(d : ℝ) ^ 2 * mR d| ≤ |(shortHalf d : ℝ)| + d := by
        have := abs_sub_abs_le_abs_sub ((d : ℝ) ^ 2 * mR d) (shortHalf d : ℝ)
        linarith
      rw [e1]
      calc |(d : ℝ) ^ 2 * mR d| ≤ |(shortHalf d : ℝ)| + d := e2
        _ ≤ C * (d : ℝ) ^ (1 + θ + δ) + (d : ℝ) ^ 2 * (d : ℝ) ^ a := add_le_add hS hinv
        _ = (d : ℝ) ^ 2 * ((C + 1) * (d : ℝ) ^ a) := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left this hdd
  refine ⟨(C + 1) * (2 + 1 / (1 + a)), fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 0 < 1 + a := by linarith
  have hC1 : 0 < C + 1 := by have := le_max_right C₀ 0; linarith
  rw [abel N]
  have h1 : |((N : ℝ) + 1) * mR N| ≤ 2 * (C + 1) * (N : ℝ) ^ (1 + a) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := hm N hN
    have hpow : (N : ℝ) * (N : ℝ) ^ a = (N : ℝ) ^ (1 + a) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    have hNa : 0 ≤ (N : ℝ) ^ a := by positivity
    calc ((N : ℝ) + 1) * |mR N| ≤ (2 * N) * ((C + 1) * (N : ℝ) ^ a) :=
          mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
      _ = 2 * (C + 1) * ((N : ℝ) * (N : ℝ) ^ a) := by ring
      _ = 2 * (C + 1) * (N : ℝ) ^ (1 + a) := by rw [hpow]
  have h2 : |∑ d ∈ Ioc 0 N, mR d| ≤ (C + 1) * ((N : ℝ) ^ (1 + a) / (1 + a)) := by
    calc |∑ d ∈ Ioc 0 N, mR d| ≤ ∑ d ∈ Ioc 0 N, |mR d| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 N, (C + 1) * (d : ℝ) ^ a :=
          sum_le_sum fun d hd => hm d (mem_Ioc.mp hd).1
      _ = (C + 1) * ∑ d ∈ Ioc 0 N, (d : ℝ) ^ a := by rw [mul_sum]
      _ ≤ (C + 1) * ((N : ℝ) ^ (1 + a) / (1 + a)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_le ha0 ha1 N) hC1.le
  have hexp : (N : ℝ) ^ (1 + a) ≤ (N : ℝ) ^ (θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc |((N : ℝ) + 1) * mR N - ∑ d ∈ Ioc 0 N, mR d|
      ≤ |((N : ℝ) + 1) * mR N| + |∑ d ∈ Ioc 0 N, mR d| := abs_sub _ _
    _ ≤ 2 * (C + 1) * (N : ℝ) ^ (1 + a) + (C + 1) * ((N : ℝ) ^ (1 + a) / (1 + a)) :=
        add_le_add h1 h2
    _ = (C + 1) * (2 + 1 / (1 + a)) * (N : ℝ) ^ (1 + a) := by field_simp
    _ ≤ (C + 1) * (2 + 1 / (1 + a)) * (N : ℝ) ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

lemma mirrorM_eq (x : ℕ) : Mirror.M x = M x := by
  simp [Mirror.M, Mirror.P, M, Icc_one_eq_Ioc]

/-- The short half is 1 minus the long half, and the long half is the reflected class walk. -/
lemma shortHalf_reflect (U : ℕ) (hU : 1 ≤ U) :
    (shortHalf U : ℝ) = 1 - ∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ) + U * (M U : ℝ) := by
  have h := Mirror.moebius_mirror (U * U) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [Nat.sqrt_eq] at h
  simp only [mirrorM_eq] at h
  have h' : (shortHalf U : ℤ) = 1 - ∑ e ∈ Ioc 0 U, M (U * U / e) + U * M U := by
    rw [shortHalf]; linarith
  rw [h']; push_cast; ring

/-- **Class-walk exponent θ gives mirror exponent θ** (the converse). -/
theorem mirror_of_classTheta {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ThetaBound θ M) :
    MirrorBound θ := by
  intro ε hε
  set δ := min ε ((1 - θ) / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ (1 - θ) / 2 := min_le_right _ _
  obtain ⟨C₀, hC₀⟩ := h δ hδ0
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  set b := θ + δ with hb
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hM : ∀ x : ℕ, 1 ≤ x → |(M x : ℝ)| ≤ C * (x : ℝ) ^ b := fun x hx =>
    (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨1 + C + C / (1 - b), fun U hU => ?_⟩
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hU1 : (1 : ℝ) ≤ U := by exact_mod_cast hU
  set Pb := (U : ℝ) ^ b with hPb
  have hPb0 : 0 ≤ Pb := by positivity
  -- each reflected term
  have hterm : ∀ e ∈ Ioc 0 U, |(M (U * U / e) : ℝ)| ≤ C * (Pb * Pb * (e : ℝ) ^ (-b)) := by
    intro e he
    have he' := mem_Ioc.mp he
    have he0 : (0 : ℝ) < e := by exact_mod_cast he'.1
    have hx : 1 ≤ U * U / e := by
      rw [Nat.le_div_iff_mul_le he'.1]; nlinarith [he'.2]
    refine (hM _ hx).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hle : ((U * U / e : ℕ) : ℝ) ≤ (U : ℝ) * U / e := by
      have := Nat.cast_div_le (α := ℝ) (m := U * U) (n := e); push_cast at this; exact this
    calc ((U * U / e : ℕ) : ℝ) ^ b ≤ ((U : ℝ) * U / e) ^ b :=
          Real.rpow_le_rpow (by positivity) hle hb0.le
      _ = Pb * Pb * (e : ℝ) ^ (-b) := by
          rw [Real.div_rpow (by positivity) he0.le, Real.mul_rpow hU0.le hU0.le,
            Real.rpow_neg he0.le]
          ring
  have hsum : |∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ)| ≤ C * (U * Pb) / (1 - b) := by
    calc |∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ)| ≤ ∑ e ∈ Ioc 0 U, |(M (U * U / e) : ℝ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Ioc 0 U, C * (Pb * Pb * (e : ℝ) ^ (-b)) := sum_le_sum hterm
      _ = C * (Pb * Pb) * ∑ e ∈ Ioc 0 U, (e : ℝ) ^ (-b) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ C * (Pb * Pb) * ((U : ℝ) ^ (1 + -b) / (1 + -b)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_le (by linarith) (by linarith) U) (by positivity)
      _ = C * (U * Pb) / (1 - b) := by
          have : Pb * (U : ℝ) ^ (1 + -b) = U := by
            rw [hPb, ← Real.rpow_add hU0]; norm_num
          rw [show 1 + -b = 1 - b by ring] at this ⊢
          rw [← mul_div_assoc]
          congr 1
          linear_combination C * Pb * this
  have hUM : |(U : ℝ) * (M U : ℝ)| ≤ C * (U * Pb) := by
    rw [abs_mul, abs_of_pos hU0]
    calc (U : ℝ) * |(M U : ℝ)| ≤ U * (C * Pb) := mul_le_mul_of_nonneg_left (hM U hU) hU0.le
      _ = C * (U * Pb) := by ring
  have hUP : 1 ≤ (U : ℝ) * Pb := by
    have : (1 : ℝ) ≤ Pb := Real.one_le_rpow hU1 hb0.le
    nlinarith
  have hexp : (U : ℝ) * Pb ≤ (U : ℝ) ^ (1 + θ + ε) := by
    have h1 : Pb ≤ (U : ℝ) ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
    have h2 : (U : ℝ) ^ (1 + θ + ε) = U * (U : ℝ) ^ (θ + ε) := by
      rw [show (1 + θ + ε) = 1 + (θ + ε) by ring, Real.rpow_add hU0 1 (θ + ε), Real.rpow_one]
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 hU0.le
  rw [shortHalf_reflect U hU]
  have hb2 : 0 < 1 - b := by linarith
  calc |1 - ∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ) + U * (M U : ℝ)|
      ≤ 1 + |∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ)| + |(U : ℝ) * (M U : ℝ)| := by
        have := abs_add_le (1 - ∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ)) ((U : ℝ) * (M U : ℝ))
        have := abs_sub (1 : ℝ) (∑ e ∈ Ioc 0 U, (M (U * U / e) : ℝ))
        simp only [abs_one] at this
        linarith
    _ ≤ (U * Pb) + C * (U * Pb) / (1 - b) + C * (U * Pb) := by linarith
    _ = (1 + C + C / (1 - b)) * (U * Pb) := by field_simp; ring
    _ ≤ (1 + C + C / (1 - b)) * (U : ℝ) ^ (1 + θ + ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **The mirror exponent is the walk exponent**, exactly (0 < θ < 1). -/
theorem mirror_iff_classTheta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MirrorBound θ ↔ ThetaBound θ M :=
  ⟨classTheta_of_mirror hθ0 hθ1, mirror_of_classTheta hθ0.le hθ1⟩

/-- **Mirror exponent θ confines the zeros** to 1 − θ ≤ Re s ≤ θ (1/2 ≤ θ < 1). -/
theorem mirror_confines_zeros {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) (h : MirrorBound θ)
    (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    1 - θ ≤ s.re ∧ s.re ≤ θ :=
  zeros_in_strip hθ (no_zeros_right_of_classTheta (by linarith) hθ1
    (classTheta_of_mirror (by linarith) hθ1 h)) s hz htriv hs1

/-- **RH from the short mirror half.** If Σ_{d ≤ U} μ(d)⌊UU/d⌋ ≪ U^(3/2+ε) for every ε,
then every nontrivial zero of ζ lies on Re s = 1/2. -/
theorem mirror_implies_RH (h : MirrorBound (1 / 2)) : RiemannHypothesis := by
  intro s hz htriv hs1
  have := mirror_confines_zeros le_rfl (by norm_num) h s hz htriv hs1
  linarith [this.1, this.2]

end MirrorRH

#print axioms MirrorRH.classTheta_of_mirror
#print axioms MirrorRH.mirror_confines_zeros
#print axioms MirrorRH.mirror_implies_RH
#print axioms MirrorRH.mirror_of_classTheta
#print axioms MirrorRH.mirror_iff_classTheta
