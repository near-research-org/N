import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-! **ln in N: the only way to add along composition that respects the chain.**

Erdős (1946): if f turns composition into addition, f(m·n) = f(m) + f(n), and never
decreases along the chain, then f is a multiple of log. So ln is not a prior: it is forced
by composition plus the chain's order, normalised by its value on ◆. -/

namespace N.Constants

theorem additive_pow (f : ℕ → ℝ) (hadd : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) = f m + f n)
    (a : ℕ) (ha : 1 ≤ a) (k : ℕ) : f (a ^ k) = k * f a := by
  have h1 : f 1 = 0 := by have := hadd 1 1 le_rfl le_rfl; simp at this; linarith
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, hadd _ _ (Nat.one_le_pow _ _ ha) ha, ih]
    push_cast; ring

theorem eq_zero_of_abs_le_div (x a : ℝ) (h : ∀ k : ℕ, 1 ≤ k → |x| ≤ a / k) : x = 0 := by
  by_contra hx
  have hpos : 0 < |x| := abs_pos.mpr hx
  have ha : 0 ≤ a := by
    have := h 1 le_rfl; simp at this; linarith [abs_nonneg x]
  obtain ⟨k, hk⟩ := exists_nat_gt (a / |x|)
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp at hk; exact absurd hk (not_lt.mpr (div_nonneg ha hpos.le))
    · exact h0
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 := h k hk1
  rw [le_div_iff₀ hkpos] at h2
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-- **Erdős: a chain-monotone completely additive function is c·log**, with c = f(◆)/log 2. -/
theorem additive_monotone_eq_log (f : ℕ → ℝ)
    (hadd : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) = f m + f n)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → f a ≤ f b) :
    ∀ n, 1 ≤ n → f n = f 2 / Real.log 2 * Real.log n := by
  have h1 : f 1 = 0 := by have := hadd 1 1 le_rfl le_rfl; simp at this; linarith
  have hf2 : 0 ≤ f 2 := h1 ▸ hmono 1 2 le_rfl (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := f 2 / Real.log 2
  have hc : 0 ≤ c := div_nonneg hf2 hlog2.le
  have hc2 : c * Real.log 2 = f 2 := by simp only [c]; field_simp
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [h1]
  refine sub_eq_zero.mp (eq_zero_of_abs_le_div _ (f 2) fun k hk => ?_)
  set j := Nat.log 2 (n ^ k)
  have hnk : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
  have hlo : 2 ^ j ≤ n ^ k := Nat.pow_log_le_self 2 (by omega)
  have hhi : n ^ k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have m1 : f (2 ^ j) ≤ f (n ^ k) := hmono _ _ (Nat.one_le_pow _ _ (by norm_num)) hlo
  have m2 : f (n ^ k) ≤ f (2 ^ (j + 1)) := hmono _ _ hnk hhi.le
  rw [additive_pow f hadd 2 (by norm_num), additive_pow f hadd n hn] at m1
  rw [additive_pow f hadd 2 (by norm_num), additive_pow f hadd n hn] at m2
  have l1 : (j : ℝ) * Real.log 2 ≤ k * Real.log n := by
    have := Real.log_le_log (by positivity)
      (show ((2 ^ j : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) by exact_mod_cast hlo)
    push_cast at this; rwa [Real.log_pow, Real.log_pow] at this
  have l2 : (k : ℝ) * Real.log n ≤ ((j : ℝ) + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity)
      (show ((n ^ k : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) by exact_mod_cast hhi.le)
    push_cast at this; rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (j : ℝ) * f 2 ≤ k * (c * Real.log n) := by
    calc (j : ℝ) * f 2 = c * ((j : ℝ) * Real.log 2) := by rw [← hc2]; ring
      _ ≤ c * (k * Real.log n) := mul_le_mul_of_nonneg_left l1 hc
      _ = k * (c * Real.log n) := by ring
  have e2 : (k : ℝ) * (c * Real.log n) ≤ ((j : ℝ) + 1) * f 2 := by
    calc (k : ℝ) * (c * Real.log n) = c * (k * Real.log n) := by ring
      _ ≤ c * (((j : ℝ) + 1) * Real.log 2) := mul_le_mul_of_nonneg_left l2 hc
      _ = ((j : ℝ) + 1) * f 2 := by rw [← hc2]; ring
  push_cast at m2
  have hx : |(f n - c * Real.log n) * k| ≤ f 2 :=
    abs_le.mpr ⟨by nlinarith [m1, e2], by nlinarith [m2, e1]⟩
  rw [le_div_iff₀ hkpos]
  calc |f n - c * Real.log n| * k = |(f n - c * Real.log n) * k| := by
        rw [abs_mul, abs_of_pos hkpos]
    _ ≤ f 2 := hx

#print axioms additive_monotone_eq_log

end N.Constants
