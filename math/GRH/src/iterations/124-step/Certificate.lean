import Step

/-! **124: the step as extending a price.**

Economics note: prices are Lagrange multipliers, the shadow prices that certify an optimum. For
positivity at reach L the certificate is a price per rhythm: a weight σ ≥ 0 on turning time that the
curves of reach L cannot tell apart from the universe's weight. `posAt_of_certificate`: a certificate
at reach L gives positivity at reach L. So the step is: the price at reach L extends to reach L + δ. -/

namespace N.Reflection

open Complex Zeta23 N.Chain MeasureTheory

/-- A price at reach L: a non-negative weight on turning time matching the universe's weight on every
pole-free curve of reach L paired with its mirror. -/
def Certificate (L : ℝ) : Prop :=
  ∃ σ : ℝ → ℝ, (∀ r, 0 ≤ σ r) ∧ ∀ f : ℝ → ℂ, PoleFree f → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) →
    (universeWeight (pairWithMirror f f)).re = ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 * σ r

/-- **A price certifies positivity.** -/
theorem posAt_of_certificate {L : ℝ} (h : Certificate L) : PosAt L := by
  obtain ⟨σ, hσ, hmatch⟩ := h
  intro f hf hfs
  rw [hmatch f hf hfs]
  exact integral_nonneg fun (r : ℝ) => mul_nonneg (sq_nonneg _) (hσ r)

/-- **Reflection positivity from prices at every reach.** -/
theorem reflection_of_certificates (h : ∀ L > 0, Certificate L) : ReflectionPositive :=
  reflection_of_reaches fun L hL => posAt_of_certificate (h L hL)

#print axioms posAt_of_certificate
#print axioms reflection_of_certificates

end N.Reflection
