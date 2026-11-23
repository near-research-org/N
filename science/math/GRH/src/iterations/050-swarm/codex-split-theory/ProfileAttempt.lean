import OAI.NumberTheory.DirichletL.Dictionary.InverseUniformSource

open OAI
open OAI.SevenEighths
open HeckeDetectorProfiles HeckeDetectorDyadicProfiles HeckeDetectorDyadicBridge
open DetectorDictionaryInverseUniform

namespace DetectorProfileAttempt

noncomputable section

theorem inverse_profile_eq_annular (Dstar D : ℝ) (hD : 0 ≤ D)
    (hDstar : 0 < Dstar) (hratio : 2 * D ≤ Dstar) :
    HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D = positiveAnnular := by
  funext x
  by_cases hx : positiveAnnular x = 0
  · simp [HeckeDetectorDyadicBridge.inverseProfile, hx]
  have hs := positiveAnnular_support_sharp hx
  have h0 : 0 ≤ D * x / Dstar := div_nonneg (mul_nonneg hD (by linarith [hs.1])) hDstar.le
  have h1 : D * x / Dstar ≤ 1 := by
    apply (div_le_iff₀ hDstar).2
    nlinarith [mul_nonneg hD (show 0 ≤ 2 - x by linarith [hs.2])]
  simp only [HeckeDetectorDyadicBridge.inverseProfile, cutoff_one _ h0 h1, one_mul]

theorem inverse_profile_eq_annular_at_split (U r m : ℝ) (hU : 0 < U)
    (hm : 2 ≤ U ^ m) :
    HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular (U ^ (r + m)) (U ^ r) = positiveAnnular := by
  apply inverse_profile_eq_annular
  · positivity
  · positivity
  · rw [Real.rpow_add hU]
    nlinarith [mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hU.le r)]

theorem critical_inverse_detector_same_profile
    (χ : HeckeFamily.Character) (Dstar D σ ω : ℝ)
    (hD : 0 ≤ D) (hDstar : 0 < Dstar) (hratio : 2 * D ≤ Dstar) :
    HeckeDyadic.polynomial χ true (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D) D σ ω =
      HeckeDyadic.polynomial χ true positiveAnnular D σ ω := by
  rw [inverse_profile_eq_annular Dstar D hD hDstar hratio]

theorem positive_annular_one : positiveAnnular 1 = 1 := by
  rw [positiveAnnular_eq 1 (by norm_num)]
  unfold DyadicTransfer.annularCutoff
  rw [show (2 : ℝ) * 1 = 2 by ring, cutoff_one 1 (by norm_num) (by norm_num),
    cutoff_zero 2 (by norm_num)]
  ring

theorem annular_pair_not_product_only :
    ¬ ∃ H : ℝ → ℂ, ∀ x y : ℝ, 0 < x → 0 < y →
      positiveAnnular x * positiveAnnular y = H (x * y) := by
  rintro ⟨H, hH⟩
  have h1 := hH 1 1 (by norm_num) (by norm_num)
  have h2 := hH 2 (1 / 2) (by norm_num) (by norm_num)
  have hw2 : positiveAnnular 2 = 0 := positiveAnnular_zero 2 (by norm_num)
  simp only [positive_annular_one, one_mul] at h1
  norm_num [hw2] at h2
  exact one_ne_zero (h1.trans h2.symm)

theorem annular_product_uniform_error (H : ℝ → ℂ) (ε : ℝ)
    (h : ∀ x y : ℝ, 0 < x → 0 < y →
      ‖positiveAnnular x * positiveAnnular y - H (x * y)‖ ≤ ε) :
    (1 / 2 : ℝ) ≤ ε := by
  have h1 := h 1 1 (by norm_num) (by norm_num)
  have h2 := h 2 (1 / 2) (by norm_num) (by norm_num)
  have hw2 : positiveAnnular 2 = 0 := positiveAnnular_zero 2 (by norm_num)
  simp only [positive_annular_one, one_mul] at h1
  norm_num [hw2] at h2
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - H 1‖ + ‖H 1‖ := by
    calc
      _ = ‖((1 : ℂ) - H 1) + H 1‖ := by simp
      _ ≤ _ := norm_add_le _ _
  linarith

end
end DetectorProfileAttempt

#print axioms DetectorProfileAttempt.inverse_profile_eq_annular
#print axioms DetectorProfileAttempt.inverse_profile_eq_annular_at_split
#print axioms DetectorProfileAttempt.critical_inverse_detector_same_profile
#print axioms DetectorProfileAttempt.annular_pair_not_product_only

#print axioms DetectorProfileAttempt.annular_product_uniform_error
