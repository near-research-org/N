import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace LittlewoodGlyph

def RationalEpsilonBound (a b : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
    |(f N : ℝ)| ≤ C * (N : ℝ) ^ ((a : ℝ) / b + ε)

def RationalPowerBound (a b : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
    (f N).natAbs ^ (b * k) ≤ D * N ^ (a * k + 1)

theorem rational_epsilon_implies_power (a b : ℕ) (hb : 0 < b)
    (f : ℕ → ℤ) (hf0 : f 0 = 0) (h : RationalEpsilonBound a b f) :
    RationalPowerBound a b f := by
  intro k hk
  have hk0 : 0 < k := by omega
  have hr0 : 0 < b * k := Nat.mul_pos hb hk0
  have hrR : (0 : ℝ) < (b * k : ℕ) := by exact_mod_cast hr0
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk0)
  obtain ⟨C, hC⟩ := h (1 / (b * k : ℕ)) (one_div_pos.mpr hrR)
  let A : ℕ := ⌈|C|⌉₊
  refine ⟨A ^ (b * k), ?_⟩
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hf0, Nat.ne_of_gt hr0]
  have hA : C ≤ (A : ℝ) := (le_abs_self C).trans (Nat.le_ceil _)
  have hfb : |(f N : ℝ)| ≤ (A : ℝ) *
      (N : ℝ) ^ ((a : ℝ) / b + 1 / (b * k : ℕ)) :=
    (hC N hN).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have hpow : |(f N : ℝ)| ^ (b * k) ≤
      ((A : ℝ) * (N : ℝ) ^ ((a : ℝ) / b + 1 / (b * k : ℕ))) ^ (b * k) := by
    gcongr
  have he : ((a : ℝ) / b + 1 / (b * k : ℕ)) * (b * k : ℕ) = (a * k + 1 : ℕ) := by
    push_cast
    field_simp
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), he, Real.rpow_natCast] at hpow
  have hpow' : ((f N).natAbs : ℝ) ^ (b * k) ≤ (A : ℝ) ^ (b * k) *
      (N : ℝ) ^ (a * k + 1) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hpow
  exact_mod_cast hpow'

theorem rational_power_implies_epsilon (a b : ℕ) (hb : 0 < b)
    (f : ℕ → ℤ) (h : RationalPowerBound a b f) : RationalEpsilonBound a b f := by
  intro ε hε
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (mul_pos hε hbR)
  let k : ℕ := m + 1
  have hk : 1 ≤ k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hr0 : b * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hb (by omega))
  obtain ⟨D, hD⟩ := h k hk
  refine ⟨(D + 1 : ℕ), ?_⟩
  intro N hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hDpow : D ≤ (D + 1) ^ (b * k) :=
    (Nat.le_succ D).trans (Nat.le_self_pow hr0 (D + 1))
  have hDpowR : (D : ℝ) ≤ (D + 1 : ℕ) ^ (b * k) := by exact_mod_cast hDpow
  have hsmall : (1 : ℝ) < ε * b * k := by
    apply (div_lt_iff₀ hkR).mp
    simpa only [k, Nat.cast_add, Nat.cast_one] using hm
  have hexp : ((a * k + 1 : ℕ) : ℝ) ≤ ((a : ℝ) / b + ε) * (b * k : ℕ) := by
    have he : ((a : ℝ) / b + ε) * (b * k : ℕ) = a * k + ε * b * k := by
      push_cast
      field_simp
    rw [he]
    push_cast
    linarith
  have hNp : (N : ℝ) ^ (a * k + 1) ≤
      ((N : ℝ) ^ ((a : ℝ) / b + ε)) ^ (b * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hNreal hexp
  have hbase : |(f N : ℝ)| ^ (b * k) ≤ (D : ℝ) * (N : ℝ) ^ (a * k + 1) := by
    have hc : ((f N).natAbs : ℝ) ^ (b * k) ≤ (D : ℝ) * (N : ℝ) ^ (a * k + 1) := by
      exact_mod_cast hD N
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
  have hpow : |(f N : ℝ)| ^ (b * k) ≤
      (((D + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((a : ℝ) / b + ε)) ^ (b * k) := by
    rw [mul_pow]
    exact hbase.trans (mul_le_mul hDpowR hNp (by positivity) (by positivity))
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hr0).mp hpow

theorem rational_epsilon_iff_power (a b : ℕ) (hb : 0 < b)
    (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    RationalEpsilonBound a b f ↔ RationalPowerBound a b f :=
  ⟨rational_epsilon_implies_power a b hb f hf0, rational_power_implies_epsilon a b hb f⟩

theorem seven_eighths_epsilon_iff_power (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(f N : ℝ)| ≤ C * (N : ℝ) ^ ((7 : ℝ) / 8 + ε)) ↔
    (∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ N : ℕ,
      (f N).natAbs ^ (8 * k) ≤ D * N ^ (7 * k + 1)) :=
  rational_epsilon_iff_power 7 8 (by decide) f hf0

end LittlewoodGlyph

#print axioms LittlewoodGlyph.rational_epsilon_iff_power
#print axioms LittlewoodGlyph.seven_eighths_epsilon_iff_power
