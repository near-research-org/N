import ArithmeticTwistedAnalytic

/-!
Unconditional boundary extension of the actual character-twisted FTN Möbius
series. Nonvanishing on Re(s) >= 1 is a proved Mathlib theorem. The principal
character's pole is removed using Mathlib's entire regularization, so its
reciprocal extends with value zero at one. No GRH estimate is assumed.
-/
namespace Benchmarks.Twisted
open Complex Set
variable {q : ℕ} [NeZero q]

noncomputable def inverseContinuation (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then (s - 1) / DirichletCharacter.LFunctionTrivChar₁ q s
  else (χ.LFunction s)⁻¹

theorem regularized_principal_ne_zero {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0 := by
  by_cases he : s = 1
  · subst s
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne he]
    exact mul_ne_zero (sub_ne_zero.mpr he)
      ((1 : DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re (.inr he) hs)

/-- The inverse has a continuous boundary value everywhere on Re(s)>=1,
including the principal character at one. -/
theorem inverseContinuation_continuousOn (χ : DirichletCharacter ℂ q) :
    ContinuousOn (inverseContinuation χ) {s : ℂ | 1 ≤ s.re} := by
  classical
  by_cases hχ : χ = 1
  · have he : inverseContinuation χ =
        fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ q s := by
      funext s
      simp only [inverseContinuation, hχ, if_true]
    rw [he]
    intro s hs
    exact ((continuousAt_id.sub (continuousAt_const (y := (1 : ℂ)))).div
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q s).continuousAt
      (regularized_principal_ne_zero (q := q) hs)).continuousWithinAt
  · have he : inverseContinuation χ = fun s : ℂ => (χ.LFunction s)⁻¹ := by
      funext s
      simp only [inverseContinuation, hχ, if_false]
    rw [he]
    intro s hs
    exact ((χ.differentiableAt_LFunction s (.inr hχ)).continuousAt.inv₀
      (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) hs)).continuousWithinAt

theorem inverseContinuation_eq_inv (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) : inverseContinuation χ s = (χ.LFunction s)⁻¹ := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp only [inverseContinuation, if_true,
      DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
    rw [div_mul_eq_div_div, div_self (sub_ne_zero.mpr hs), one_div]
  · simp [inverseContinuation, hχ]

/-- On the absolutely convergent half-plane the boundary extension is exactly
the Dirichlet series of the actual FTN character reading. -/
theorem inverseContinuation_eq_LSeries (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    inverseContinuation χ s = LSeries (coefficient χ) s := by
  have hs1 : s ≠ 1 := by intro he; simp [he] at hs
  rw [inverseContinuation_eq_inv χ hs1]
  have hL : χ.LFunction s ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le
  have hm : χ.LFunction s * LSeries (coefficient χ) s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  calc
    (χ.LFunction s)⁻¹ = (χ.LFunction s)⁻¹ * 1 := by ring
    _ = (χ.LFunction s)⁻¹ * (χ.LFunction s * LSeries (coefficient χ) s) := by rw [hm]
    _ = LSeries (coefficient χ) s := by rw [← mul_assoc, inv_mul_cancel₀ hL, one_mul]

theorem inverseContinuation_principal_one :
    inverseContinuation (1 : DirichletCharacter ℂ q) 1 = 0 := by
  simp [inverseContinuation]

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.inverseContinuation_continuousOn
#print axioms Benchmarks.Twisted.inverseContinuation_eq_LSeries
#print axioms Benchmarks.Twisted.inverseContinuation_principal_one
