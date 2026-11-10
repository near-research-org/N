import Mathlib

/-! **117, Vasyunin milestone 1: the diagonal.**  ⟨tick₁, tick₁⟩ = ∫₀^∞ {1/x}² dx = log(2π) − γ.

After x = 1/t this is ∫₀^∞ {t}²/t² dt = 1 + Σ_{m≥1} ∫_m^{m+1} (t−m)²/t² dt, each piece is
1 − 2m log((m+1)/m) + m/(m+1), and the partial sums are 2N + 1 − H_{N+1} − 2N log(N+1) + 2 log N!,
whose limit (Stirling, Euler–Mascheroni) is log(2π) − γ − 1. -/

namespace N.Vasyunin

open MeasureTheory Set Filter Topology Real

noncomputable section

/-- The integrand after t = 1/x. -/
def f (t : ℝ) : ℝ := Int.fract t ^ 2 / t ^ 2

lemma f_nonneg (t : ℝ) : 0 ≤ f t := by unfold f; positivity

lemma f_le {t : ℝ} (ht : 0 < t) : f t ≤ t ^ (-2 : ℝ) := by
  unfold f
  rw [Real.rpow_neg ht.le, Real.rpow_two, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  nlinarith

lemma f_meas : Measurable f := by
  unfold f
  exact (measurable_fract.pow_const 2).div (measurable_id.pow_const 2)

lemma integrableOn_f_high : IntegrableOn f (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).mono'
    f_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg t)]
  exact f_le (lt_trans zero_lt_one ht)

lemma integrableOn_f_low : IntegrableOn f (Ioc 0 1) := by
  refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' f_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg t)]
  unfold f
  rw [div_le_one (by have := ht.1; positivity)]
  have h0 := Int.fract_nonneg t
  have h1 : Int.fract t ≤ t := by
    rw [Int.fract, sub_le_self_iff]; exact_mod_cast Int.floor_nonneg.mpr ht.1.le
  nlinarith

lemma low_integral : ∫ t in Ioc (0 : ℝ) 1, f t = 1 := by
  rw [integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ)) fun t ht => by
    simp only [f, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]
    field_simp [ht.1.ne']]
  simp

/-- One piece: ∫_m^{m+1} {t}²/t² dt = 1 − 2m log((m+1)/m) + m/(m+1). -/
lemma piece (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (m : ℝ)..(m + 1), f t = 1 - 2 * m * Real.log ((m + 1) / m) + m / (m + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hcongr : ∫ t in (m : ℝ)..(m + 1), f t = ∫ t in (m : ℝ)..(m + 1), (t - m) ^ 2 / t ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hfin : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (m : ℝ) + 1 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hfin] with t ht hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hlt : t < (m : ℝ) + 1 := lt_of_le_of_ne hmem.2 ht
    have hfl : Int.floor t = (m : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨hmem.1.le, hlt⟩
    simp only [f, Int.fract, hfl]
    push_cast; ring
  rw [hcongr]
  have hderiv : ∀ t ∈ uIcc (m : ℝ) (m + 1),
      HasDerivAt (fun t => t - 2 * m * Real.log t - (m : ℝ) ^ 2 / t) ((t - m) ^ 2 / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hm0 ht.1
    have h1 := ((hasDerivAt_id t).sub ((Real.hasDerivAt_log ht0.ne').const_mul (2 * (m : ℝ)))).sub
      ((hasDerivAt_inv ht0.ne').const_mul ((m : ℝ) ^ 2))
    convert h1 using 1
    · funext x; simp [div_eq_mul_inv]
    · field_simp; ring
  have hint : IntervalIntegrable (fun t : ℝ => (t - m) ^ 2 / t ^ 2) volume (m : ℝ) (m + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_id.sub continuousOn_const).pow 2).div (continuousOn_id.pow 2) ?_
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have : 0 < t := lt_of_lt_of_le hm0 ht.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.log_div (by positivity) hm0.ne']
  field_simp
  ring

/-- The partial sums in closed form. -/
lemma partialSum (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 - 2 * ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) +
        ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) =
      2 * N + 1 - (harmonic (N + 1) : ℝ) - 2 * N * Real.log (N + 1) + 2 * Real.log (N.factorial) := by
  induction N with
  | zero => simp [harmonic]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ (N + 1), Nat.factorial_succ N]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
    field_simp
    ring

lemma piece_int (k : ℕ) : IntervalIntegrable f volume ((k : ℝ) + 1) ((k : ℝ) + 1 + 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
    (integrableOn_f_high.mono_set fun t ht => lt_of_le_of_lt (by have := k.cast_nonneg (α := ℝ); linarith) ht.1)

lemma partial_integral (N : ℕ) : ∫ t in (1 : ℝ)..((N : ℝ) + 1), f t =
    ∑ n ∈ Finset.range N, (1 - 2 * ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1 + 1) / ((n : ℝ) + 1)) +
      ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) + 1) (n := N) (fun k _ => by
      have := piece_int k; push_cast; simpa using this)
  simp only [Nat.cast_zero, zero_add] at h
  rw [← h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := piece (n + 1) (by omega)
  push_cast at this ⊢
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 1 + 1 by ring] at this
  exact this

/-- The limit of the partial sums (Stirling and Euler–Mascheroni). -/
lemma partial_limit : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1 - (harmonic (N + 1) : ℝ) -
    2 * N * Real.log (N + 1) + 2 * Real.log (N.factorial)) atTop
      (𝓝 (Real.log (2 * π) - eulerMascheroniConstant - 1)) := by
  have hH : Tendsto (fun N : ℕ => (harmonic (N + 1) : ℝ) - Real.log ((N : ℝ) + 1)) atTop
      (𝓝 eulerMascheroniConstant) := by
    have := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL1 : Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 + 1 / N)) atTop (𝓝 1) :=
    (Real.tendsto_mul_log_one_add_div_atTop 1).comp hN
  have hL0 : Tendsto (fun N : ℕ => Real.log (1 + 1 / (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)
      rwa [add_zero] at this
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h
    exact h
  have hS : Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq N)) atTop (𝓝 (Real.log (√π))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hcomb := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hH).sub hL0).add
    (tendsto_const_nhds (x := Real.log 2))).add (hS.const_mul 2) |>.sub (hL1.const_mul 2)
  have hval : 1 - eulerMascheroniConstant - 0 + Real.log 2 + 2 * Real.log (√π) - 2 * 1 =
      Real.log (2 * π) - eulerMascheroniConstant - 1 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_ne_zero]; ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hfac : Real.log (N.factorial) = Real.log (Stirling.stirlingSeq N) + Real.log 2 / 2 +
      Real.log N / 2 + N * (Real.log N - 1) := by
    have hdef : (N.factorial : ℝ) = Stirling.stirlingSeq N * (√(2 * N) * (N / Real.exp 1) ^ N) := by
      unfold Stirling.stirlingSeq
      rw [div_mul_cancel₀]
      positivity
    rw [hdef, Real.log_mul (by unfold Stirling.stirlingSeq; positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_mul (by norm_num) hNpos.ne', Real.log_pow, Real.log_div hNpos.ne' (by positivity),
      Real.log_exp]
    ring
  have hlog1 : Real.log (1 + 1 / (N : ℝ)) = Real.log ((N : ℝ) + 1) - Real.log N := by
    rw [show 1 + 1 / (N : ℝ) = ((N : ℝ) + 1) / N by field_simp, Real.log_div (by positivity) hNpos.ne']
  simp only [hfac, hlog1]
  ring

lemma high_integral : ∫ t in Ioi (1 : ℝ), f t = Real.log (2 * π) - eulerMascheroniConstant - 1 := by
  have hlim := intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop)
    (b := fun N : ℕ => (N : ℝ) + 1) 1 integrableOn_f_high
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simp only [partial_integral, partialSum] at hlim
  exact tendsto_nhds_unique hlim partial_limit

/-- **The diagonal:** ⟨tick₁, tick₁⟩ = ∫₀^∞ {1/x}² dx = log(2π) − γ. -/
theorem diagonal : ∫ x in Ioi (0 : ℝ), Int.fract (1 / x) ^ 2 = Real.log (2 * π) - eulerMascheroniConstant := by
  rw [← integral_comp_rpow_Ioi (fun y : ℝ => Int.fract (1 / y) ^ 2) (show (-1 : ℝ) ≠ 0 by norm_num)]
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • Int.fract (1 / x ^ (-1 : ℝ)) ^ 2 = f x := by
    intro x hx
    rw [Real.rpow_neg_one, one_div, inv_inv, abs_neg, abs_one, one_mul, smul_eq_mul,
      show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (le_of_lt hx), Real.rpow_two]
    unfold f; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi integrableOn_f_low integrableOn_f_high,
    low_integral, high_integral]
  ring

#print axioms diagonal

end
end N.Vasyunin
