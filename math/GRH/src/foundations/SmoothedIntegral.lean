import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace FTM.SmoothedIntegral

open MeasureTheory Set Filter

noncomputable def envelope (δ R t : ℝ) : ℝ :=
  (Ioc 0 R).indicator (fun x : ℝ => x ^ (δ - 1)) t +
    (Ioi R).indicator (fun x : ℝ => R * x ^ (δ - 2)) t

theorem envelope_nonneg {δ R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ envelope δ R t := by
  apply add_nonneg
  · apply Set.indicator_nonneg
    intro x hx
    exact Real.rpow_nonneg (le_of_lt hx.1) _
  · apply Set.indicator_nonneg
    intro x hx
    exact mul_nonneg hR.le (Real.rpow_nonneg (hR.trans hx).le _)

theorem envelope_integrable {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    Integrable (envelope δ R) := by
  have hlow : IntegrableOn (fun t : ℝ => t ^ (δ - 1)) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).1
  have hhigh : IntegrableOn (fun t : ℝ => R * t ^ (δ - 2)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : δ - 2 < -1) hR).const_mul R
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hlow).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr hhigh)

theorem envelope_integral {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) :
    (∫ t : ℝ, envelope δ R t) = R ^ δ * (1 / δ + 1 / (1 - δ)) := by
  have hlow : IntegrableOn (fun t : ℝ => t ^ (δ - 1)) (Ioc 0 R) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).1
  have hhigh : IntegrableOn (fun t : ℝ => R * t ^ (δ - 2)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : δ - 2 < -1) hR).const_mul R
  unfold envelope
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr hlow)
    ((integrable_indicator_iff measurableSet_Ioi).mpr hhigh),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith : -1 < δ - 1)), integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : δ - 2 < -1) hR]
  have hlowexp : δ - 1 + 1 = δ := by ring
  have hhighexp : δ - 2 + 1 = δ - 1 := by ring
  rw [hlowexp, hhighexp, Real.zero_rpow hδ.ne', sub_zero]
  have hpower : R * R ^ (δ - 1) = R ^ δ := by
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hd : δ ≠ 0 := hδ.ne'
  have hd1 : 1 - δ ≠ 0 := by linarith
  have hd' : δ - 1 ≠ 0 := by linarith
  rw [← mul_div_assoc, mul_neg, hpower]
  field_simp
  ring

theorem norm_integral_le {f : ℝ → ℂ} {δ R A : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hA : 0 ≤ A)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfirst : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ A * t ^ (δ - 1))
    (hsecond : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ A * R * t ^ (δ - 2)) :
    IntegrableOn f (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ A * R ^ δ * (1 / δ + 1 / (1 - δ)) := by
  have he := (envelope_integrable hδ hδ1 hR).const_mul A
  have hbound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ A * envelope δ R t := by
    intro t ht
    by_cases h : t ≤ R
    · simpa [envelope, ht, h, not_lt.mpr h] using hfirst t ht
    · have hgt : R < t := lt_of_not_ge h
      simpa [envelope, ht, h, hgt, mul_assoc] using hsecond t ht
  have hae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖f t‖ ≤ A * envelope δ R t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht
  have hi : IntegrableOn f (Ioi 0) := he.integrableOn.mono' hf hae
  refine ⟨hi, ?_⟩
  calc
    ‖∫ t in Ioi (0 : ℝ), f t‖ ≤ ∫ t in Ioi (0 : ℝ), ‖f t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), A * envelope δ R t := integral_mono_ae hi.norm he.integrableOn hae
    _ ≤ ∫ t : ℝ, A * envelope δ R t :=
      setIntegral_le_integral he (Eventually.of_forall (fun t => mul_nonneg hA (envelope_nonneg hR t)))
    _ = A * R ^ δ * (1 / δ + 1 / (1 - δ)) := by
      rw [integral_const_mul, envelope_integral hδ hδ1 hR]
      ring

theorem norm_integral_line_le {f : ℝ → ℂ} {δ R A : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hA : 0 ≤ A) (hf : Continuous f)
    (hfirst : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ A * |t| ^ (δ - 1))
    (hsecond : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ A * R * |t| ^ (δ - 2)) :
    Integrable f ∧ ‖∫ t : ℝ, f t‖ ≤ 2 * A * R ^ δ * (1 / δ + 1 / (1 - δ)) := by
  have hpos := norm_integral_le hδ hδ1 hR hA hf.aestronglyMeasurable
    (fun t ht => by simpa only [abs_of_pos ht] using hfirst t ht.ne')
    (fun t ht => by simpa only [abs_of_pos ht] using hsecond t ht.ne')
  have hneg := norm_integral_le hδ hδ1 hR hA (hf.comp continuous_neg).aestronglyMeasurable
    (fun t ht => by
      simpa only [Function.comp_def, abs_neg, abs_of_pos ht]
        using (hfirst (-t) (neg_ne_zero.mpr ht.ne')))
    (fun t ht => by
      simpa only [Function.comp_def, abs_neg, abs_of_pos ht]
        using (hsecond (-t) (neg_ne_zero.mpr ht.ne')))
  have hleft : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hneg.1
  have htotal := hleft.union hpos.1
  rw [Iic_union_Ioi, integrableOn_univ] at htotal
  refine ⟨htotal, ?_⟩
  have hnb : ‖∫ t in Iic (0 : ℝ), f t‖ ≤ A * R ^ δ * (1 / δ + 1 / (1 - δ)) := by
    simpa only [Function.comp_def, integral_comp_neg_Ioi, neg_zero] using hneg.2
  rw [← intervalIntegral.integral_Iic_add_Ioi hleft hpos.1]
  calc
    ‖(∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t‖ ≤
        ‖∫ t in Iic (0 : ℝ), f t‖ + ‖∫ t in Ioi (0 : ℝ), f t‖ := norm_add_le _ _
    _ ≤ 2 * A * R ^ δ * (1 / δ + 1 / (1 - δ)) := by linarith [hpos.2]

theorem smoothing_bound {f : ℝ → ℂ} {δ ε A : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hA : 0 ≤ A) (hf : Continuous f)
    (hfirst : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ A * |t| ^ (δ - 1))
    (hsecond : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ (A / ε) * |t| ^ (δ - 2)) :
    Integrable f ∧ ‖∫ t : ℝ, f t‖ ≤
      (2 * A * (1 / δ + 1 / (1 - δ))) * ε ^ (-δ) := by
  have h := norm_integral_line_le hδ hδ1 (inv_pos.mpr hε) hA hf hfirst
    (fun t ht => by simpa only [div_eq_mul_inv] using hsecond t ht)
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le] at h
  refine ⟨h.1, ?_⟩
  calc
    ‖∫ t : ℝ, f t‖ ≤ 2 * A * ε ^ (-δ) * (1 / δ + 1 / (1 - δ)) := h.2
    _ = (2 * A * (1 / δ + 1 / (1 - δ))) * ε ^ (-δ) := by ring

theorem sharp_bound_of_smoothed {F : ℝ → ℂ} {G : ℝ → ℝ → ℂ}
    {σ δ D E K : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hδ : 0 < δ)
    (_hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (happrox : ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ‖F X - G ε X‖ ≤ E * ε * X + K)
    (hsmoothed : ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ‖G ε X‖ ≤ D * X ^ σ * ε ^ (-δ)) :
    ∀ X : ℝ, 1 ≤ X →
      ‖F X‖ ≤ (D * 2 ^ δ + E / 2 + K) * X ^ (σ + δ * (1 - σ)) := by
  intro X hX
  have hXp : 0 < X := zero_lt_one.trans_le hX
  let ε : ℝ := (1 / 2) * X ^ (σ - 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε2 : ε ≤ 1 / 2 := by
    dsimp [ε]
    have hp : X ^ (σ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
    linarith
  have hεX : ε * X = X ^ σ / 2 := by
    dsimp [ε]
    rw [Real.rpow_sub hXp, Real.rpow_one]
    field_simp
  have hhalf : (1 / 2 : ℝ) ^ (-δ) = 2 ^ δ := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have hεpow : ε ^ (-δ) = 2 ^ δ * X ^ (δ * (1 - σ)) := by
    dsimp [ε]
    rw [Real.mul_rpow (by norm_num) (by positivity), hhalf, ← Real.rpow_mul hXp.le]
    congr 2
    ring
  have hβ : 0 ≤ σ + δ * (1 - σ) := by positivity
  have hσβ : X ^ σ ≤ X ^ (σ + δ * (1 - σ)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  have h1β : 1 ≤ X ^ (σ + δ * (1 - σ)) := Real.one_le_rpow hX hβ
  have hmain : D * X ^ σ * ε ^ (-δ) =
      (D * 2 ^ δ) * X ^ (σ + δ * (1 - σ)) := by
    rw [hεpow, Real.rpow_add hXp]
    ring
  calc
    ‖F X‖ = ‖(F X - G ε X) + G ε X‖ := by congr 1; abel
    _ ≤ ‖F X - G ε X‖ + ‖G ε X‖ := norm_add_le _ _
    _ ≤ (E * ε * X + K) + D * X ^ σ * ε ^ (-δ) :=
      add_le_add (happrox X hX ε hε hε2) (hsmoothed X hX ε hε hε2)
    _ = (E / 2) * X ^ σ + K + (D * 2 ^ δ) * X ^ (σ + δ * (1 - σ)) := by
      rw [hmain, mul_assoc E ε X, hεX]
      ring
    _ ≤ (E / 2) * X ^ (σ + δ * (1 - σ)) + K * X ^ (σ + δ * (1 - σ)) +
        (D * 2 ^ δ) * X ^ (σ + δ * (1 - σ)) := by
      gcongr
      exact le_mul_of_one_le_right hK h1β
    _ = (D * 2 ^ δ + E / 2 + K) * X ^ (σ + δ * (1 - σ)) := by ring

theorem choose_exponents {a α : ℝ} (ha : a < 1) (hα : a < α) :
    ∃ σ δ : ℝ, a < σ ∧ σ < 1 ∧ 0 < δ ∧ δ < 1 ∧ σ + δ * (1 - σ) < α := by
  obtain ⟨σ, haσ, hσtop⟩ := exists_between (lt_min hα ha)
  have hσα : σ < α := hσtop.trans_le (min_le_left _ _)
  have hσ1 : σ < 1 := hσtop.trans_le (min_le_right _ _)
  let δ : ℝ := min (1 / 2) ((α - σ) / (2 * (1 - σ)))
  have hden : 0 < 2 * (1 - σ) := by linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hσα) hden)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsmall : δ * (2 * (1 - σ)) ≤ α - σ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  refine ⟨σ, δ, haσ, hσ1, hδ, hδ1, ?_⟩
  nlinarith

theorem growth_of_smoothed_family {F : ℝ → ℂ} {G : ℝ → ℝ → ℂ}
    {a E K : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (happrox : ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ‖F X - G ε X‖ ≤ E * ε * X + K)
    (hsmoothed : ∀ σ : ℝ, a < σ → σ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ‖G ε X‖ ≤ D * X ^ σ * ε ^ (-δ)) :
    ∀ α : ℝ, a < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ‖F X‖ ≤ C * X ^ α := by
  intro α hα
  obtain ⟨σ, δ, haσ, hσ1, hδ, hδ1, hβα⟩ := choose_exponents ha1 hα
  obtain ⟨D, hD, hbound⟩ := hsmoothed σ haσ hσ1 δ hδ hδ1
  let C : ℝ := D * 2 ^ δ + E / 2 + K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro X hX
  have hsharp := sharp_bound_of_smoothed (ha.trans_lt haσ) hσ1 hδ hD hE hK
    happrox hbound X hX
  exact hsharp.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hX hβα.le) hC)

#print axioms norm_integral_le
#print axioms norm_integral_line_le
#print axioms smoothing_bound
#print axioms sharp_bound_of_smoothed
#print axioms growth_of_smoothed_family

end FTM.SmoothedIntegral
