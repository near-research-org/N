import FTN

/-!
Variable-rate control for a gradient-energy inequality. The coefficient is a
time-dependent strain bound, not an assumed global-regularity conclusion.
No Navier–Stokes existence or continuation theorem is supplied by this lemma.
-/
open Set MeasureTheory

namespace Benchmarks.NSHigherControl

/-- Integrating-factor Grönwall estimate with the exact variable rate `2 K`.
Continuity is required through the interval endpoints; derivatives only in
the interior. No sign assumption on `Y` or `K` is needed for this comparison. -/
theorem variable_rate_bound {Y Y' K : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hK : Continuous K) (hY : ContinuousOn Y (Icc a b))
    (hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t)
    (hrate : ∀ t ∈ Ioo a b, Y' t ≤ 2 * K t * Y t) :
    ∀ t ∈ Icc a b,
      Y t ≤ Y a * Real.exp (2 * ∫ s in a..t, K s) := by
  let A : ℝ → ℝ := fun t => ∫ s in a..t, 2 * K s
  let P : ℝ → ℝ := fun t => Real.exp (-A t) * Y t
  have h2K : Continuous (fun t => 2 * K t) := continuous_const.mul hK
  have hA : ∀ t, HasDerivAt A (2 * K t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right
      (h2K.intervalIntegrable a t)
      h2K.aestronglyMeasurable.stronglyMeasurableAtFilter h2K.continuousAt
  have hAd : Differentiable ℝ A := fun t => (hA t).differentiableAt
  have hAc : Continuous A := hAd.continuous
  have hP : ∀ t ∈ Ioo a b,
      HasDerivAt P (Real.exp (-A t) * (Y' t - 2 * K t * Y t)) t := by
    intro t ht
    convert ((hA t).neg.exp).mul (hY' t ht) using 1 <;> dsimp [P] <;> ring
  have hanti : AntitoneOn P (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact (Real.continuous_exp.comp hAc.neg).continuousOn.mul hY
    · intro t ht
      exact (hP t (by simpa using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa using ht
      rw [(hP t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hrate t ht'))
  intro t ht
  have h := hanti (left_mem_Icc.mpr hab) ht ht.1
  have hPa : P a = Y a := by simp [P, A]
  rw [hPa] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (A t)).le
  have he : Real.exp (A t) * P t = Y t := by
    dsimp [P]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [he] at hm
  simpa [A, intervalIntegral.integral_const_mul, mul_comm] using hm

/-- Only continuity of the strain bound on the interval is required. A
clamped extension proves this from the whole-line integrating-factor lemma;
it does not prescribe any dynamics outside the interval under study. -/
theorem variable_rate_bound_on {Y Y' K : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K (Icc a b))
    (hY : ContinuousOn Y (Icc a b))
    (hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t)
    (hrate : ∀ t ∈ Ioo a b, Y' t ≤ 2 * K t * Y t) :
    ∀ t ∈ Icc a b,
      Y t ≤ Y a * Real.exp (2 * ∫ s in a..t, K s) := by
  let Kc : ℝ → ℝ := fun t => K (max a (min b t))
  have hc : Continuous Kc := hK.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)
  have hceq : ∀ t ∈ Icc a b, Kc t = K t := by
    intro t ht
    simp only [Kc, min_eq_right ht.2, max_eq_right ht.1]
  have hbound := variable_rate_bound hab hc hY hY' (by
    intro t ht
    rw [hceq t ⟨ht.1.le, ht.2.le⟩]
    exact hrate t ht)
  intro t ht
  have hi : (∫ s in a..t, Kc s) = ∫ s in a..t, K s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hceq s ⟨hs.1, hs.2.trans ht.2⟩
  simpa only [hi] using hbound t ht

/-- A finite accumulated rate gives a uniform energy bound on the interval.
The difficult PDE premise is obtaining that rate bound, not this comparison. -/
theorem bound_of_accumulated_rate {Y Y' K : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hK : ContinuousOn K (Icc a b))
    (hY : ContinuousOn Y (Icc a b)) (hYa : 0 ≤ Y a)
    (hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t)
    (hrate : ∀ t ∈ Ioo a b, Y' t ≤ 2 * K t * Y t)
    (hacc : ∀ t ∈ Icc a b, (∫ s in a..t, K s) ≤ M) :
    ∀ t ∈ Icc a b, Y t ≤ Y a * Real.exp (2 * M) := by
  intro t ht
  apply (variable_rate_bound_on hab hK hY hY' hrate t ht).trans
  apply mul_le_mul_of_nonneg_left _ hYa
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hacc t ht) (by norm_num))

/-- The nonnegative viscous term may be discarded after proving its sign.
It is retained in the hypothesis so the use of a gradient-energy balance is
explicit; this theorem makes no local existence or continuation claim. -/
theorem dissipative_rate_bound {Y Y' K D : ℝ → ℝ} {a b ν : ℝ}
    (hab : a ≤ b) (hν : 0 ≤ ν) (hK : ContinuousOn K (Icc a b))
    (hY : ContinuousOn Y (Icc a b))
    (hY' : ∀ t ∈ Ioo a b, HasDerivAt Y (Y' t) t)
    (hD : ∀ t ∈ Ioo a b, 0 ≤ D t)
    (hrate : ∀ t ∈ Ioo a b, Y' t + ν * D t ≤ 2 * K t * Y t) :
    ∀ t ∈ Icc a b,
      Y t ≤ Y a * Real.exp (2 * ∫ s in a..t, K s) := by
  apply variable_rate_bound_on hab hK hY hY'
  intro t ht
  have hd := mul_nonneg hν (hD t ht)
  linarith [hrate t ht]

end Benchmarks.NSHigherControl

#print axioms Benchmarks.NSHigherControl.variable_rate_bound
#print axioms Benchmarks.NSHigherControl.variable_rate_bound_on
#print axioms Benchmarks.NSHigherControl.bound_of_accumulated_rate
#print axioms Benchmarks.NSHigherControl.dissipative_rate_bound
