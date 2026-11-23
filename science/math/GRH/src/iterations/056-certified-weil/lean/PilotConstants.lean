import LeanCert.Tactic.IntervalAuto

set_option leancert.trust "kernel"

namespace CertifiedWeil

theorem log_pi_upper : Real.log Real.pi ≤ 23 / 20 := by
  interval_auto

/-- `√2 · log 2 = 0.9802…`; proved from Mathlib's `log_two_lt_d9` and a rational
square-root lower bound (the interval tactic rejects the constant `/√2` form). -/
theorem prime_two_weight_upper : 2 * Real.log 2 / Real.sqrt 2 ≤ 99 / 100 := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsl : (1.414213562 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.414213562:ℝ) = Real.sqrt (1.414213562^2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl0 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcancel : 2 * Real.log 2 / Real.sqrt 2 * Real.sqrt 2 = 2 * Real.log 2 :=
    div_mul_cancel₀ _ (ne_of_gt hs2)
  have hq0 : (0:ℝ) ≤ 2 * Real.log 2 / Real.sqrt 2 :=
    div_nonneg (by linarith) hs2.le
  nlinarith [hcancel, hsl, hl, hl0, hq0, hs2]

/-- `log(10/π) − 1/20 − √2 log 2 ≥ 1/10`, from `e < 2.7182818286`, `π < 3.15`
and the previous bound. The margin is ≈ 0.0276. -/
theorem pilot_beta_lower :
    (1 : ℝ) / 10 ≤ Real.log (20 / (2 * Real.pi)) - 1 / 20 -
      2 * Real.log 2 / Real.sqrt 2 := by
  have hπ := Real.pi_pos
  have hπu : Real.pi < 3.15 := Real.pi_lt_d2
  have hx : (0:ℝ) < 20 / (2 * Real.pi) := by positivity
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he10 : (0:ℝ) < Real.exp 1 := Real.exp_pos _
  have hb : (0.859:ℝ) ≤ Real.exp (-0.141) := by
    have := Real.add_one_le_exp (-0.141 : ℝ)
    linarith
  have ha0 : (0:ℝ) < Real.exp (0.141) := Real.exp_pos _
  have hab : Real.exp (0.141) * Real.exp (-0.141) = 1 := by
    rw [← Real.exp_add]; norm_num
  have ha : Real.exp (0.141) ≤ 1 / 0.859 := by nlinarith [hab, hb, ha0]
  have hsum : Real.exp (1.141) = Real.exp 1 * Real.exp 0.141 := by
    rw [← Real.exp_add]; norm_num
  have hexp : Real.exp (1.141) ≤ 2.7182818286 / 0.859 := by
    rw [hsum]; nlinarith [he1, ha, ha0, he10]
  have hdm : 20 / (2 * Real.pi) * (2 * Real.pi) = 20 :=
    div_mul_cancel₀ _ (by positivity)
  have h20 : Real.exp 1.141 * (2 * Real.pi) ≤ 20 := by nlinarith [hexp, hπ, hπu]
  have hlog : (1.141:ℝ) ≤ Real.log (20 / (2 * Real.pi)) := by
    rw [Real.le_log_iff_exp_le hx]
    nlinarith [h20, hπ, hdm]
  have hw : 2 * Real.log 2 / Real.sqrt 2 ≤ 99 / 100 := prime_two_weight_upper
  linarith

theorem prime_two_weight_nonneg : 0 ≤ 2 * Real.log 2 / Real.sqrt 2 := by
  positivity

theorem pilot_symbol_lower_of_digamma {d t : ℝ} (hd : 56 / 25 ≤ d) :
    (1 : ℝ) / 10 ≤ d - Real.log Real.pi -
      2 * Real.log 2 / Real.sqrt 2 * Real.cos (t * Real.log 2) := by
  have hc := Real.cos_le_one (t * Real.log 2)
  have hw := mul_le_mul_of_nonneg_left hc prime_two_weight_nonneg
  have hl := log_pi_upper
  have hp := prime_two_weight_upper
  nlinarith

#print axioms log_pi_upper
#print axioms prime_two_weight_upper
#print axioms pilot_beta_lower
#print axioms pilot_symbol_lower_of_digamma

end CertifiedWeil
