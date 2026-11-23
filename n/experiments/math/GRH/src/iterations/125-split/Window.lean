import Gram

/-! **125: where the step can fail.** Positivity at reach L already gives the cross Cauchy–Schwarz
for every pair of curves that fit together in one window of length L. So `CrossCS L δ` can fail only
for a left curve reaching into the far-left strip [−(L+δ)/2, −(L−δ)/2) together with a right curve
reaching into the far-right strip ((L−δ)/2, (L+δ)/2]: the two ends, L apart, meeting for the first
time. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory

noncomputable section

/-- **Pairs inside one window of length L obey the cross Cauchy–Schwarz.** -/
theorem cs_of_window {L : ℝ} (hL : PosAt L) {f₁ f₂ : ℝ → ℂ} (hf₁ : PoleFree f₁) (hf₂ : PoleFree f₂)
    {s : ℝ} (s₁ : tsupport f₁ ⊆ Set.Icc (-(L / 2) + s) (L / 2 + s))
    (s₂ : tsupport f₂ ⊆ Set.Icc (-(L / 2) + s) (L / 2 + s)) :
    (Wr f₁ f₂ + Wr f₂ f₁) ^ 2 ≤ 4 * Wr f₁ f₁ * Wr f₂ f₂ := by
  have hq : ∀ t : ℝ, 0 ≤ Wr f₁ f₁ * (t * t) + (Wr f₁ f₂ + Wr f₂ f₁) * t + Wr f₂ f₂ := by
    intro t
    rw [← quad t hf₁.1 hf₂.1 hf₁.2.1 hf₂.2.1]
    refine diag_of_posAt hL (poleFree_comb t hf₁ hf₂) (s := s) ?_
    intro x hx
    rcases (tsupport_add _ _) hx with hx | hx
    · exact s₁ (tsupport_mul_subset_right hx)
    · exact s₂ hx
  have := discrim_le_zero hq
  unfold discrim at this
  linarith

/-- **The step can fail only at the two ends.** If the left curve stays out of the far-left strip,
or the right curve stays out of the far-right strip, the cross Cauchy–Schwarz holds. -/
theorem cs_unless_ends {L δ : ℝ} (hδ : 0 < δ) (hL : PosAt L) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : PoleFree f₁) (hf₂ : PoleFree f₂)
    (s₁ : tsupport f₁ ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2))
    (s₂ : tsupport f₂ ⊆ Set.Icc (-((L - δ) / 2)) ((L + δ) / 2))
    (hends : tsupport f₁ ⊆ Set.Icc (-((L - δ) / 2)) ((L - δ) / 2) ∨
      tsupport f₂ ⊆ Set.Icc (-((L - δ) / 2)) ((L - δ) / 2)) :
    (Wr f₁ f₂ + Wr f₂ f₁) ^ 2 ≤ 4 * Wr f₁ f₁ * Wr f₂ f₂ := by
  rcases hends with h | h
  · exact cs_of_window hL hf₁ hf₂ (s := δ / 2)
      (h.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
      (s₂.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
  · exact cs_of_window hL hf₁ hf₂ (s := -(δ / 2))
      (s₁.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
      (h.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))

#print axioms cs_unless_ends

end
end N.Split
