import StrongPNT.Erdos970.PNT3_RiemannZeta

/-! **117, stage 1: the births' tick has ζ as its Mellin transform.**
For 1/10 < Re s < 1:  ∫₀^∞ {1/y} y^(s−1) dy = −ζ(s)/s. -/

namespace N.RebuildHome

open MeasureTheory Set Complex

noncomputable section

lemma cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ w = cexp (Real.log x * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]

lemma norm_cpow_pos {x : ℝ} (hx : 0 < x) (w : ℂ) : ‖(x : ℂ) ^ w‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

/-- The integrand after y = 1/x. -/
lemma subst_integrand {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (((Int.fract (1 / x ^ (-1 : ℝ) : ℝ) : ℝ) : ℂ) * ((x ^ (-1 : ℝ) : ℝ) : ℂ) ^ (s - 1)) =
      ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hxinv : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
  rw [hxinv, one_div, inv_inv, abs_neg, abs_one, one_mul, Complex.real_smul]
  rw [show ((x ^ ((-1 : ℝ) - 1) : ℝ) : ℂ) = (x : ℂ) ^ ((-2 : ℂ)) by
    rw [Complex.ofReal_cpow hx.le]; norm_num]
  rw [cpow_ofReal_pos hx, cpow_ofReal_pos (inv_pos.mpr hx), cpow_ofReal_pos hx, Real.log_inv]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

lemma fract_le_self {x : ℝ} (hx : 0 ≤ x) : Int.fract x ≤ x := by
  rw [Int.fract, sub_le_self_iff]; exact_mod_cast Int.floor_nonneg.mpr hx

lemma integrableOn_low {s : ℂ} (hs : s.re < 1) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioc 0 1) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-s.re)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -s.re) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
  refine hint.mono' ?_ ?_
  · exact ((measurable_ofReal.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [norm_mul, norm_cpow_pos hx.1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg x)]
    have h1 : Int.fract x ≤ x := fract_le_self hx.1.le
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc Int.fract x * x ^ (-s.re - 1) ≤ x * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.1.le _)
      _ = x ^ (-s.re) := by
          rw [Real.rpow_sub hx.1, Real.rpow_one, mul_div_cancel₀ _ hx.1.ne']

lemma integrableOn_high {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) zero_lt_one).mono' ?_ ?_
  · exact ((measurable_ofReal.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    exact Erdos970.lem_integrandBound x (le_of_lt hx) s

/-- ∫₀¹ {x} x^(−s−1) dx = 1/(1 − s). -/
lemma low_part {s : ℂ} (hs : s.re < 1) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) = 1 / (1 - s) := by
  rw [integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) =
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (-s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
    simp only [hf]
    rw [cpow_ofReal_pos hx.1, cpow_ofReal_pos hx.1]
    nth_rewrite 1 [show (x : ℂ) = cexp (Real.log x * 1) by
      rw [mul_one, ← Complex.ofReal_exp, Real.exp_log hx.1]]
    rw [← Complex.exp_add]; congr 1; ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith))]
  have h1 : (1 : ℂ) - s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [show -s + 1 = 1 - s by ring, Complex.ofReal_zero, Complex.zero_cpow h1, Complex.ofReal_one,
    Complex.one_cpow, sub_zero]

/-- **The births' tick has ζ as its Mellin transform:** ∫₀^∞ {1/y} y^(s−1) dy = −ζ(s)/s. -/
theorem mellin_tick {s : ℂ} (hs0 : 1 / 10 < s.re) (hs1 : s.re < 1) :
    ∫ y in Ioi (0 : ℝ), ((Int.fract (1 / y : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ (s - 1) = -riemannZeta s / s := by
  have hne1 : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have hne0 : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0; linarith
  rw [← integral_comp_rpow_Ioi _ (show (-1 : ℝ) ≠ 0 by norm_num)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => subst_integrand hx s)]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_low hs1) (integrableOn_high (by linarith)), low_part hs1]
  have hzeta := Erdos970.lem_zetaAnalyticContinuation s ⟨hne1, hs0⟩
  have hI : ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      (1 + 1 / (s - 1) - riemannZeta s) / s := by
    rw [eq_div_iff hne0]; rw [hzeta]; ring
  rw [hI]
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  field_simp
  ring

#print axioms mellin_tick

end
end N.RebuildHome
