import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

open MeasureTheory Set
open scoped FourierTransform

namespace CertifiedWeil

noncomputable def frequencyForm (pole : ℝ) (symbol density : ℝ → ℝ) : ℝ :=
  pole + (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), symbol t * density t)

noncomputable def reducedForm (pole mass beta T : ℝ) (symbol density : ℝ → ℝ) : ℝ :=
  pole + (1 / Real.pi) * (∫ t in Ioc (0 : ℝ) T, (symbol t - beta) * density t)
    + beta * mass

theorem finite_reduction (pole mass beta T : ℝ) (symbol density : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hd : IntegrableOn density (Ioi (0 : ℝ)))
    (hwd : IntegrableOn (fun t => symbol t * density t) (Ioi (0 : ℝ)))
    (hpos : ∀ t, T < t → 0 ≤ density t)
    (henvelope : ∀ t, T < t → beta ≤ symbol t)
    (hparseval : ∫ t in Ioi (0 : ℝ), density t = Real.pi * mass) :
    reducedForm pole mass beta T symbol density ≤ frequencyForm pole symbol density := by
  have hsub : IntegrableOn (fun t => (symbol t - beta) * density t) (Ioi (0 : ℝ)) := by
    apply (hwd.sub (hd.const_mul beta)).congr
    filter_upwards with t
    simp [sub_mul]
  have htail : IntegrableOn (fun t => (symbol t - beta) * density t) (Ioi T) :=
    hsub.mono_set (Ioi_subset_Ioi hT)
  have htail_pos : 0 ≤ ∫ t in Ioi T, (symbol t - beta) * density t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr (henvelope t ht)) (hpos t ht)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hsub htail
  rw [intervalIntegral.integral_of_le hT] at hsplit
  have hfull : (∫ t in Ioi (0 : ℝ), (symbol t - beta) * density t) =
      (∫ t in Ioi (0 : ℝ), symbol t * density t) - beta * (Real.pi * mass) := by
    simp_rw [sub_mul]
    rw [integral_sub hwd (hd.const_mul beta), integral_const_mul, hparseval]
  have hhead : (∫ t in Ioc (0 : ℝ) T, (symbol t - beta) * density t) ≤
      (∫ t in Ioi (0 : ℝ), symbol t * density t) - beta * (Real.pi * mass) := by
    rw [hfull] at hsplit
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hhead
    (show 0 ≤ 1 / Real.pi by positivity)
  have hcancel : (1 / Real.pi) * (beta * (Real.pi * mass)) = beta * mass := by
    field_simp
  unfold reducedForm frequencyForm
  rw [mul_sub, hcancel] at hscaled
  linarith

theorem finite_reduction_square (pole mass beta T : ℝ) (symbol F : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hF : IntegrableOn (fun t => F t ^ 2) (Ioi (0 : ℝ)))
    (hweighted : IntegrableOn (fun t => symbol t * F t ^ 2) (Ioi (0 : ℝ)))
    (henvelope : ∀ t, T < t → beta ≤ symbol t)
    (hparseval : ∫ t in Ioi (0 : ℝ), F t ^ 2 = Real.pi * mass) :
    reducedForm pole mass beta T symbol (fun t => F t ^ 2) ≤
      frequencyForm pole symbol (fun t => F t ^ 2) :=
  finite_reduction pole mass beta T symbol _ hT hF hweighted
    (fun _ _ => sq_nonneg _) henvelope hparseval

noncomputable def angularFourier (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  𝓕 f (t / (-2 * Real.pi))

theorem angularFourier_eq_integral (f : ℝ → ℂ) (t : ℝ) :
    angularFourier f t = ∫ u : ℝ, Complex.exp ((↑(u * t) : ℂ) * Complex.I) * f u := by
  rw [angularFourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext u
  rw [smul_eq_mul]
  congr 2
  congr 1
  field_simp

theorem angularFourier_even (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u) :
    ∀ t, angularFourier f (-t) = angularFourier f t := by
  have hneg : (fun u => f (-u)) = f := funext heven
  intro t
  have h := congrFun (Real.fourierInv_eq_fourier_comp_neg f) (t / (-2 * Real.pi))
  rw [Real.fourierInv_eq_fourier_neg, hneg] at h
  simpa [angularFourier, neg_div] using h

open scoped ComplexConjugate in
theorem angularFourier_conj (f : ℝ → ℂ) (hreal : ∀ u, conj (f u) = f u) (t : ℝ) :
    conj (angularFourier f t) = angularFourier f (-t) := by
  rw [angularFourier_eq_integral, angularFourier_eq_integral, ← integral_conj]
  congr 1
  funext u
  rw [map_mul, ← Complex.exp_conj, hreal]
  congr 2
  simp

theorem angularFourier_im_zero (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u)
    (hreal : ∀ u, (f u).im = 0) (t : ℝ) : (angularFourier f t).im = 0 := by
  have hr (u : ℝ) : starRingEnd ℂ (f u) = f u := by
    apply Complex.ext <;> simp [hreal]
  have h := angularFourier_conj f hr t
  rw [angularFourier_even f heven] at h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith

theorem angularFourier_norm_sq_real (f : ℝ → ℂ) (heven : ∀ u, f (-u) = f u)
    (hreal : ∀ u, (f u).im = 0) (t : ℝ) :
    ‖angularFourier f t‖ ^ 2 = (angularFourier f t).re ^ 2 := by
  have h := Complex.sq_norm_sub_sq_re (angularFourier f t)
  rw [angularFourier_im_zero f heven hreal, zero_pow (by decide : 2 ≠ 0)] at h
  linarith

theorem angularFourier_parseval (f : SchwartzMap ℝ ℂ) :
    (∫ t : ℝ, ‖angularFourier f t‖ ^ 2) =
      (2 * Real.pi) * (∫ u : ℝ, ‖f u‖ ^ 2) := by
  change (∫ t : ℝ, ‖(𝓕 f) (t / (-2 * Real.pi))‖ ^ 2) = _
  have h := Measure.integral_comp_div (fun t : ℝ => ‖(𝓕 f) t‖ ^ 2) (-2 * Real.pi)
  change (∫ t : ℝ, ‖(𝓕 f) (t / (-2 * Real.pi))‖ ^ 2) =
    |-2 * Real.pi| • (∫ t : ℝ, ‖(𝓕 f) t‖ ^ 2) at h
  rw [h, SchwartzMap.integral_norm_sq_fourier]
  simp [abs_mul, abs_of_pos Real.pi_pos, smul_eq_mul]

theorem angularFourier_integrable_norm_sq (f : SchwartzMap ℝ ℂ) :
    Integrable (fun t : ℝ => ‖angularFourier f t‖ ^ 2) := by
  have h := ((𝓕 f).memLp 2).integrable_norm_pow (by decide : 2 ≠ 0)
  have hscale : (-2 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hh := h.comp_mul_right' hscale
  change Integrable (fun t : ℝ => ‖(𝓕 f) (t / (-2 * Real.pi))‖ ^ 2)
  simpa only [div_eq_mul_inv] using hh

theorem angularFourier_half_parseval (f : SchwartzMap ℝ ℂ)
    (heven : ∀ u, f (-u) = f u) :
    (∫ t in Ioi (0 : ℝ), ‖angularFourier f t‖ ^ 2) =
      Real.pi * (∫ u : ℝ, ‖f u‖ ^ 2) := by
  have he : ∀ t : ℝ, ‖angularFourier f |t|‖ ^ 2 = ‖angularFourier f t‖ ^ 2 := by
    intro t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, angularFourier_even f heven]
  have h := integral_comp_abs (f := fun t => ‖angularFourier f t‖ ^ 2)
  simp_rw [he] at h
  rw [angularFourier_parseval] at h
  linarith

theorem finite_reduction_schwartz (f : SchwartzMap ℝ ℂ)
    (heven : ∀ u, f (-u) = f u) (pole beta T : ℝ) (symbol : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hweighted : IntegrableOn (fun t => symbol t * ‖angularFourier f t‖ ^ 2)
      (Ioi (0 : ℝ)))
    (henvelope : ∀ t, T < t → beta ≤ symbol t) :
    reducedForm pole (∫ u : ℝ, ‖f u‖ ^ 2) beta T symbol
      (fun t => ‖angularFourier f t‖ ^ 2) ≤
      frequencyForm pole symbol (fun t => ‖angularFourier f t‖ ^ 2) :=
  finite_reduction pole _ beta T symbol _ hT
    (angularFourier_integrable_norm_sq f).integrableOn hweighted
    (fun _ _ => sq_nonneg _) henvelope (angularFourier_half_parseval f heven)

#print axioms finite_reduction
#print axioms finite_reduction_square
#print axioms angularFourier_eq_integral
#print axioms angularFourier_norm_sq_real
#print axioms angularFourier_parseval
#print axioms angularFourier_half_parseval
#print axioms finite_reduction_schwartz

end CertifiedWeil
