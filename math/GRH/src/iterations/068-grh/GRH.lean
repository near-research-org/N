import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Reflect
import Mathlib.Tactic

namespace N

def GRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def PrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem grh_implies_RH (h : GRH) : RiemannHypothesis := by
  apply rh_of_no_zeros_right
  intro s hs hs1 hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hc := h 1 (1 : DirichletCharacter ℂ 1) s (by linarith)
      (lt_of_not_ge h1) (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
    linarith

theorem modulus_one_iff_RH :
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      (1 : DirichletCharacter ℂ 1).LFunction s = 0 → s.re = 1 / 2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply rh_of_no_zeros_right
    intro s hs hs1 hz
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hc := h s (by linarith) (lt_of_not_ge h1)
        (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
      linarith
  · intro h s hs0 hs1 hz
    apply h s (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro he
      have hre := congrArg Complex.re he
      simp only [Complex.one_re] at hre
      linarith

theorem even_trivial_zero_excluded {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : DirichletCharacter.Even χ) (n : ℕ) :
    χ.LFunction (-(2 * (n + 1))) = 0 ∧
      ¬ (0 < (-(2 * (n + 1)) : ℂ).re ∧ (-(2 * (n + 1)) : ℂ).re < 1) := by
  refine ⟨hχ.LFunction_neg_two_mul_nat_add_one n, ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro h
  have hre : (0 : ℝ) < -(2 * ((n : ℝ) + 1)) := by simpa using h.1
  linarith

theorem odd_trivial_zero_excluded {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : DirichletCharacter.Odd χ) (n : ℕ) :
    χ.LFunction (-(2 * n) - 1) = 0 ∧
      ¬ (0 < (-(2 * n) - 1 : ℂ).re ∧ (-(2 * n) - 1 : ℂ).re < 1) := by
  refine ⟨hχ.LFunction_neg_two_mul_nat_sub_one n, ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro h
  have hre : (0 : ℝ) < -(2 * (n : ℝ)) - 1 := by simpa using h.1
  linarith

theorem pole_and_origin_excluded :
    ¬ (0 < (1 : ℂ).re ∧ (1 : ℂ).re < 1) ∧
      ¬ (0 < (0 : ℂ).re ∧ (0 : ℂ).re < 1) := by
  norm_num

theorem euler_factor_ne_zero_of_pos_re {q : ℕ}
    (χ : DirichletCharacter ℂ q) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : 1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    calc
      _ = ‖χ p‖ * (p : ℝ) ^ (-s.re) := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
        simp only [Complex.neg_re]
      _ ≤ (p : ℝ) ^ (-s.re) :=
        mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  simp only [norm_one] at hn
  linarith

theorem changeLevel_zero_iff {m q : ℕ} [NeZero m] [NeZero q]
    (hmq : m ∣ q) (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    (DirichletCharacter.changeLevel hmq χ).LFunction s = 0 ↔ χ.LFunction s = 0 := by
  rw [DirichletCharacter.LFunction_changeLevel hmq χ (.inr hs1)]
  have hprod : (∏ p ∈ q.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact euler_factor_ne_zero_of_pos_re χ (Nat.prime_of_mem_primeFactors hp) hs0
  exact mul_eq_zero.trans (or_iff_left hprod)

theorem grh_iff_primitive : GRH ↔ PrimitiveGRH := by
  constructor
  · intro h q _ χ _ s hs0 hs1 hz
    exact h q χ s hs0 hs1 hz
  · intro h q _ χ s hs0 hs1 hz
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hsne : s ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [Complex.one_re] at hre
      linarith
    have hchange := changeLevel_zero_iff χ.conductor_dvd_level χ.primitiveCharacter hs0 hsne
    rw [χ.changeLevel_primitiveCharacter] at hchange
    exact h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs0 hs1
      (hchange.mp hz)

#print axioms grh_implies_RH
#print axioms modulus_one_iff_RH
#print axioms even_trivial_zero_excluded
#print axioms odd_trivial_zero_excluded
#print axioms pole_and_origin_excluded
#print axioms euler_factor_ne_zero_of_pos_re
#print axioms changeLevel_zero_iff
#print axioms grh_iff_primitive

end N
