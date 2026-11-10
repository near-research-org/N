import FTN

/-! Reflection and removal of imprimitive Euler factors for the Dirichlet GRH bridge.
These theorems prove the analytic reduction; they do not assume GRH or cancellation.
-/
open Complex

namespace Benchmarks.Twisted

/-- Gamma factors have no zero at a point in the positive half-plane. -/
theorem gammaFactor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · apply Gammaℝ_ne_zero_of_re_pos
    simpa only [add_re, one_re] using (show 0 < s.re + 1 by linarith)

/-- Missing Euler factors cannot create zeros in the positive half-plane. -/
theorem eulerFactor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod q) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hpn : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsmall : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hpn (by linarith)
  have hprod : ‖χ (p : ZMod q) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)) hsmall
  intro h
  have heq : χ (p : ZMod q) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  simp [heq] at hprod

/-- A primitive character's zero reflects to the inverse character at `1-s`. -/
theorem primitive_zero_reflects {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hz : χ.LFunction s = 0) :
    χ⁻¹.LFunction (1 - s) = 0 := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hcompleted : χ.completedLFunction s = 0 := by
    have hz' := hz
    rw [χ.LFunction_eq_completed_div_gammaFactor s (.inl hs0)] at hz'
    exact (div_eq_zero_iff.mp hz').resolve_right (gammaFactor_ne_zero χ hs)
  have hinv : χ⁻¹.IsPrimitive := by
    change χ⁻¹.conductor = q
    rw [DirichletCharacter.conductor_inv]
    exact hχ
  have hfe := hinv.completedLFunction_one_sub s
  simp only [inv_inv, hcompleted, mul_zero] at hfe
  have hz0 : 1 - s ≠ 0 := by
    intro heq
    exact hs1 (sub_eq_zero.mp heq).symm
  rw [χ⁻¹.LFunction_eq_completed_div_gammaFactor (1 - s) (.inl hz0), hfe, zero_div]

/-- A zero in `Re s > 0` comes from the underlying primitive character. -/
theorem primitiveCharacter_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hz : χ.LFunction s = 0) :
    χ.primitiveCharacter.LFunction s = 0 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := s) (.inr hs1)
  rw [χ.changeLevel_primitiveCharacter, hz] at h
  have hp : (∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact eulerFactor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hs
  exact (mul_eq_zero.mp h.symm).resolve_right hp

/-- All-character right-half-strip nonvanishing implies full Dirichlet GRH. -/
theorem grh_of_no_zeros_right
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  intro q _ χ s hs hs1 hz
  by_contra he
  rcases lt_or_gt_of_ne he with hleft | hright
  · letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hne1 : s ≠ 1 := by intro heq; simp [heq] at hs1
    have hp := primitiveCharacter_zero χ hs hne1 hz
    have hr := primitive_zero_reflects χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hs hne1 hp
    exact h χ.conductor χ.primitiveCharacter⁻¹ (1 - s)
      (by simp only [sub_re, one_re]; linarith)
      (by simp only [sub_re, one_re]; linarith) hr
  · exact h q χ s hright hs1 hz

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.grh_of_no_zeros_right
