import Mellin

/-! **117, stage 2: the rebuilt home and its Mellin transform.**
g(x) = [x ≤ 1] − Σ_{k∈K} c_k {1/(kx)} has transform 1/s + (ζ(s)/s)·Σ c_k k^(−s) on 1/10 < Re s < 1. -/

namespace N.RebuildHome

open MeasureTheory Set Complex

noncomputable section

/-- The rebuilt home: home minus a combination of the births' ticks. -/
def g (K : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  (if x ≤ 1 then 1 else 0) - ∑ k ∈ K, c k * Int.fract (1 / ((k : ℝ) * x))

lemma meas_tick (k : ℝ) (s : ℂ) :
    Measurable (fun x : ℝ => ((Int.fract (1 / (k * x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) :=
  (measurable_ofReal.comp (measurable_fract.comp (measurable_const.div
    (measurable_const.mul measurable_id)))).mul (measurable_ofReal.pow_const _)

lemma integrable_tick {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun y : ℝ => ((Int.fract (1 / y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) (Ioi 0) := by
  have hm : Measurable (fun y : ℝ => ((Int.fract (1 / y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) := by
    simpa using meas_tick 1 s
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hint : IntegrableOn (fun x : ℝ => x ^ (s.re - 1)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
    refine hint.mono' hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, norm_cpow_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg _)]
    have : (s - 1).re = s.re - 1 := by simp
    rw [this]
    calc Int.fract (1 / x) * x ^ (s.re - 1) ≤ 1 * x ^ (s.re - 1) :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (Real.rpow_nonneg hx.1.le _)
      _ = x ^ (s.re - 1) := one_mul _
  · refine (integrableOn_Ioi_rpow_of_lt (a := s.re - 2) (by linarith) zero_lt_one).mono'
      hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, norm_cpow_pos hx0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg _)]
    have hf : Int.fract (1 / x) = 1 / x :=
      Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hx0).mpr hx⟩
    have : (s - 1).re = s.re - 1 := by simp
    rw [this, hf]
    have e1 : x ^ (s.re - 1) = x ^ s.re * x⁻¹ := by
      rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
    have e2 : x ^ (s.re - 2) = x ^ s.re * (x⁻¹) ^ 2 := by
      rw [Real.rpow_sub hx0, Real.rpow_two, div_eq_mul_inv, inv_pow]
    rw [e1, e2]; apply le_of_eq; ring

/-- Each tick, scaled by k: ∫₀^∞ {1/(kx)} x^(s−1) dx = k^(−s)·(−ζ(s)/s). -/
lemma mellin_tick_k {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs0 : 1 / 10 < s.re) (hs1 : s.re < 1) :
    ∫ x in Ioi (0 : ℝ), ((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (k : ℂ) ^ (-s) * (-riemannZeta s / s) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (k : ℂ) ^ (1 - s) * (((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) * (((k : ℝ) * x : ℝ) : ℂ) ^ (s - 1)) := by
    intro x hx
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hkpos.le (le_of_lt hx)]
    have : (k : ℂ) ^ (1 - s) * (k : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hkC]; simp
    calc _ = ((k : ℂ) ^ (1 - s) * (k : ℂ) ^ (s - 1)) * (((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) *
          (x : ℂ) ^ (s - 1)) := by rw [this, one_mul]
      _ = _ := by push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hsc := integral_comp_mul_left_Ioi
    (fun y : ℝ => ((Int.fract (1 / y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) 0 hkpos
  simp only [mul_zero] at hsc
  rw [hsc, mellin_tick hs0 hs1, Complex.real_smul]
  have h1 : (k : ℂ) ^ (1 - s) = (k : ℂ) * (k : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hkC, Complex.cpow_one]
  rw [h1]
  push_cast
  field_simp

lemma integrable_tick_k {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun x : ℝ => ((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have h := (integrable_tick hs0 hs1)
  have hs : IntegrableOn (fun x : ℝ => ((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) *
      (((k : ℝ) * x : ℝ) : ℂ) ^ (s - 1)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => ((Int.fract (1 / y) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) 0 hkpos).mpr
    simpa using this (by simpa using h)
  have hs2 : IntegrableOn (fun x : ℝ => (k : ℂ) ^ (1 - s) * (((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) *
      (((k : ℝ) * x : ℝ) : ℂ) ^ (s - 1))) (Ioi 0) := hs.const_mul _
  refine hs2.congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hkpos.le (le_of_lt hx)]
  have : (k : ℂ) ^ (1 - s) * (k : ℂ) ^ (s - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hkC]; simp
  calc _ = ((k : ℂ) ^ (1 - s) * (k : ℂ) ^ (s - 1)) * (((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) *
        (x : ℂ) ^ (s - 1)) := by push_cast; ring
    _ = _ := by rw [this, one_mul]

lemma home_part {s : ℂ} (hs0 : 0 < s.re) :
    ∫ x in Ioi (0 : ℝ), (if x ≤ 1 then (x : ℂ) ^ (s - 1) else 0) = 1 / s := by
  have hne : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
  have : (fun x : ℝ => if x ≤ 1 then (x : ℂ) ^ (s - 1) else 0) =
      (Iic (1 : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ (s - 1)) := by
    funext x; simp [Set.indicator_apply, Set.mem_Iic]
  rw [this, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simp; linarith))]
  rw [sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hne, Complex.ofReal_one,
    Complex.one_cpow, sub_zero]

lemma integrable_home {s : ℂ} (hs0 : 0 < s.re) :
    IntegrableOn (fun x : ℝ => if x ≤ 1 then (x : ℂ) ^ (s - 1) else 0) (Ioi 0) := by
  have : (fun x : ℝ => if x ≤ 1 then (x : ℂ) ^ (s - 1) else 0) =
      (Iic (1 : ℝ)).indicator (fun x : ℝ => (x : ℂ) ^ (s - 1)) := by
    funext x; simp [Set.indicator_apply, Set.mem_Iic]
  rw [this, integrableOn_indicator_iff measurableSet_Iic, Set.inter_comm, Ioi_inter_Iic]
  have := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) (r := s - 1) (by simp; linarith))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this

/-- **The rebuilt home's transform:** 1/s + (ζ(s)/s)·Σ c_k k^(−s). -/
theorem mellin_g (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) {s : ℂ}
    (hs0 : 1 / 10 < s.re) (hs1 : s.re < 1) :
    ∫ x in Ioi (0 : ℝ), ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      1 / s + riemannZeta s / s * ∑ k ∈ K, (c k : ℂ) * (k : ℂ) ^ (-s) := by
  have hs0' : 0 < s.re := by linarith
  have hpt : ∀ x, ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      (if x ≤ 1 then (x : ℂ) ^ (s - 1) else 0) -
        ∑ k ∈ K, (c k : ℂ) * (((Int.fract (1 / ((k : ℝ) * x)) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
    intro x
    unfold g
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k _ => ?_; ring
  simp_rw [hpt]
  rw [integral_sub (integrable_home hs0') (integrable_finsetSum _ fun k hk =>
    (integrable_tick_k (hK k hk) hs0' hs1).const_mul _), home_part hs0',
    integral_finsetSum _ fun k hk => (integrable_tick_k (hK k hk) hs0' hs1).const_mul _]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [mellin_tick_k (hK k hk) hs0 hs1]]
  rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

#print axioms mellin_g

end
end N.RebuildHome
