import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace Landau

private theorem real_exp_series (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t

private theorem complex_exp_series (t : ℂ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℂ)) (Complex.exp t) := by
  simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp t

private theorem integrable_positive_series {μ : Measure ℝ} {u : ℕ → ℝ → ℝ}
    {v : ℝ → ℝ} (hu : ∀ n, Integrable (u n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ u n x)
    (hv : AEStronglyMeasurable v μ)
    (hs : ∀ᵐ x ∂μ, HasSum (fun n => u n x) (v x))
    (hi : Summable (fun n => ∫ x, u n x ∂μ)) : Integrable v μ := by
  have hn' : ∀ᵐ x ∂μ, ∀ n, 0 ≤ u n x := ae_all_iff.mpr hn
  have hvn : ∀ᵐ x ∂μ, 0 ≤ v x := by
    filter_upwards [hn', hs] with x hx hxs
    rw [← hxs.tsum_eq]
    exact tsum_nonneg hx
  refine ⟨hv, (hasFiniteIntegral_iff_ofReal hvn).mpr ?_⟩
  have heq : (fun x => ENNReal.ofReal (v x)) =ᵐ[μ]
      fun x => ∑' n, ENNReal.ofReal (u n x) := by
    filter_upwards [hn', hs] with x hx hxs
    rw [← hxs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hx hxs.summable]
  rw [lintegral_congr_ae heq, lintegral_tsum (fun n => (hu n).1.aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hu _) (hn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (hn n)) hi]
  exact ENNReal.ofReal_lt_top

private def moment (a : ℝ → ℂ) (b : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  a x * (b x : ℂ) ^ n / (n.factorial : ℂ)

private def majorant (a : ℝ → ℂ) (b : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ‖a x‖ * |b x| ^ n / (n.factorial : ℝ)

private theorem moment_norm (a : ℝ → ℂ) (b : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ‖moment a b n x‖ = majorant a b n x := by
  simp [moment, majorant, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]

private theorem majorant_nonneg (a : ℝ → ℂ) (b : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ majorant a b n x := by
  unfold majorant
  positivity

private theorem majorant_sum (a : ℝ → ℂ) (b : ℝ → ℝ) (x : ℝ) :
    HasSum (fun n => majorant a b n x) (‖a x‖ * Real.exp |b x|) := by
  simpa only [majorant, mul_div_assoc] using (real_exp_series |b x|).mul_left ‖a x‖

private theorem majorant_integrable {μ : Measure ℝ} {a : ℝ → ℂ} {b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x => ‖a x‖ * Real.exp |b x|) μ) (n : ℕ) :
    Integrable (majorant a b n) μ := by
  apply hi.mono' (show Measurable (majorant a b n) by
    unfold majorant
    fun_prop).aestronglyMeasurable
  filter_upwards [] with x
  change ‖majorant a b n x‖ ≤ _
  rw [Real.norm_of_nonneg (majorant_nonneg a b n x)]
  simpa only [majorant, mul_div_assoc] using
    mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp |b x| (abs_nonneg (b x)) n)
      (norm_nonneg (a x))

private theorem moment_integrable {μ : Measure ℝ} {a : ℝ → ℂ} {b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x => ‖a x‖ * Real.exp |b x|) μ) (n : ℕ) :
    Integrable (moment a b n) μ := by
  apply (majorant_integrable ha hb hi n).mono'
    ((ha.mul (Complex.measurable_ofReal.comp hb |>.pow_const n)).div_const _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => (moment_norm a b n x).le

private theorem majorant_integrals_summable {μ : Measure ℝ} {a : ℝ → ℂ} {b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x => ‖a x‖ * Real.exp |b x|) μ) :
    Summable (fun n => ∫ x, majorant a b n x ∂μ) := by
  apply HasSum.summable (a := ∫ x, ‖a x‖ * Real.exp |b x| ∂μ)
  apply hasSum_integral_of_dominated_convergence (majorant a b)
  · intro n
    exact (majorant_integrable ha hb hi n).1
  · intro n
    exact .of_forall fun x => (Real.norm_of_nonneg (majorant_nonneg a b n x)).le
  · exact .of_forall fun x => (majorant_sum a b x).summable
  · exact hi.congr (.of_forall fun x => (majorant_sum a b x).tsum_eq.symm)
  · exact .of_forall fun x => majorant_sum a b x

private theorem expIntegral_hasSeries {μ : Measure ℝ} {a : ℝ → ℂ} {b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun x => ‖a x‖ * Real.exp |b x|) μ) :
    HasFPowerSeriesOnBall
      (fun z : ℂ => ∫ x, a x * Complex.exp (z * b x) ∂μ)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => ∫ x, moment a b n x ∂μ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => ∫ x, moment a b n x ∂μ)
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable (r := 1)
    simp only [NNReal.coe_one, one_pow, mul_one, p, FormalMultilinearSeries.ofScalars_norm]
    apply (majorant_integrals_summable ha hb hi).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro n
    simpa only [moment_norm] using norm_integral_le_integral_norm (moment a b n)
  refine ⟨hr, by norm_num, ?_⟩
  intro z hz
  have hz' : ‖z‖ < 1 := by
    change z ∈ Metric.eball (0 : ℂ) (↑(1 : ℝ≥0)) at hz
    rw [Metric.eball_coe] at hz
    simpa using hz
  have hs := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => moment a b n x * z ^ n)
    (f := fun x => a x * Complex.exp (z * b x)) (majorant a b)
    (fun n => ((moment_integrable ha hb hi n).mul_const (z ^ n)).1)
    (fun n => Filter.Eventually.of_forall fun x => by
      rw [norm_mul, moment_norm, norm_pow]
      exact mul_le_of_le_one_right (majorant_nonneg a b n x)
        (pow_le_one₀ (norm_nonneg z) hz'.le))
    (Filter.Eventually.of_forall fun x => (majorant_sum a b x).summable)
    (hi.congr (.of_forall fun x => (majorant_sum a b x).tsum_eq.symm))
    (Filter.Eventually.of_forall fun x => by
      convert (complex_exp_series (z * b x)).mul_left (a x) using 1
      ext n
      simp only [moment, mul_pow]
      ring)
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    integral_mul_const, zero_add] using hs

private theorem expIntegral_extend {μ : Measure ℝ} {a b : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (han : ∀ᵐ x ∂μ, 0 ≤ a x) (hbn : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hi : Integrable (fun x => |a x| * Real.exp |b x|) μ)
    {H : ℂ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (Metric.closedBall 0 R))
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      (∫ x, (a x : ℂ) * Complex.exp (z * b x) ∂μ) = H z)
    {t : ℝ} (ht : 0 ≤ t) (htR : t < R) :
    Integrable (fun x => a x * Real.exp (t * b x)) μ := by
  have ha' : Measurable (fun x => (a x : ℂ)) := Complex.measurable_ofReal.comp ha
  have hi' : Integrable (fun x => ‖(a x : ℂ)‖ * Real.exp |b x|) μ := by
    simpa using hi
  have hp := expIntegral_hasSeries ha' hb hi'
  have hq := hH.hasFPowerSeriesOnBall hR
  have hpq := (hp.hasFPowerSeriesAt.congr heq).eq_formalMultilinearSeries
    hq.hasFPowerSeriesAt
  have hts : HasSum (fun n =>
      (∫ x, moment (fun x => (a x : ℂ)) b n x ∂μ) * (t : ℂ) ^ n) (H t) := by
    have hm : (t : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] using htR
    have hh := (hpq ▸ hq).hasSum hm
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hh
  let u : ℕ → ℝ → ℝ := fun n x => a x * b x ^ n / (n.factorial : ℝ) * t ^ n
  have hui : ∀ n, Integrable (u n) μ := by
    intro n
    have hh := (moment_integrable ha' hb hi' n).re.mul_const (t ^ n)
    simpa [moment, u, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div] using hh
  have huc : ∀ n, (∫ x, moment (fun x => (a x : ℂ)) b n x ∂μ) * (t : ℂ) ^ n =
      ((∫ x, u n x ∂μ : ℝ) : ℂ) := by
    intro n
    rw [← integral_mul_const, ← integral_complex_ofReal]
    congr 1
    ext x
    simp [moment, u]
  have his : Summable (fun n => ∫ x, u n x ∂μ) := by
    have hh := hts.map Complex.reCLM Complex.continuous_re
    simpa only [Function.comp_def, huc, integral_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re] using hh.summable
  apply integrable_positive_series hui ?_ ?_ ?_ his
  · intro n
    filter_upwards [han, hbn] with x hx hy
    dsimp [u]
    positivity
  · exact (show Measurable (fun x => a x * Real.exp (t * b x)) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with x
    convert (real_exp_series (t * b x)).mul_left (a x) using 1
    ext n
    dsimp [u]
    rw [mul_pow]
    ring

def mellin1 (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)

private def weight (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (f x : ℂ) * Complex.exp ((-s - 1) * (Real.log x : ℂ))

private theorem weight_eq (f : ℝ → ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    weight f s x = (f x : ℂ) * (x : ℂ) ^ (-s - 1) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [← Complex.ofReal_log hx.le]
  simp only [weight, mul_comm ((-s - 1) : ℂ)]

private theorem mellin_shift (f : ℝ → ℝ) (s : ℂ) (d : ℝ) (z : ℂ) :
    mellin1 f (s - (d : ℂ) * z) =
      ∫ x in Ioi 1, weight f s x * Complex.exp (z * (d * Real.log x : ℝ)) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [← weight_eq f _ (lt_trans zero_lt_one hx)]
  dsimp [weight]
  rw [show (-(s - (d : ℂ) * z) - 1) * (Real.log x : ℂ) =
    (-s - 1) * (Real.log x : ℂ) + z * (d * Real.log x : ℝ) by push_cast; ring]
  rw [Complex.exp_add, mul_assoc]

private theorem weight_majorant {f : ℝ → ℝ} (_hmeas : Measurable f)
    (s : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hi : IntegrableOn (fun x => f x * x ^ (-(s.re - d) - 1)) (Ioi 1)) :
    IntegrableOn (fun x => ‖weight f s x‖ * Real.exp |d * Real.log x|) (Ioi 1) := by
  apply hi.norm.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx.le
  dsimp [weight]
  rw [norm_mul, Complex.norm_exp, Complex.mul_re]
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hd hl)]
  rw [mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos hx0, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  congr 1
  congr 1
  ring

private theorem shifted_hasSeries {f : ℝ → ℝ} (hmeas : Measurable f)
    (s : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hi : IntegrableOn (fun x => f x * x ^ (-(s.re - d) - 1)) (Ioi 1)) :
    AnalyticAt ℂ (fun z => mellin1 f (s - (d : ℂ) * z)) 0 := by
  have ha : Measurable (weight f s) := by unfold weight; fun_prop
  have hb : Measurable (fun x => d * Real.log x) := by fun_prop
  have hp := expIntegral_hasSeries ha hb (weight_majorant hmeas s hd hi)
  exact hp.analyticAt.congr (Filter.Eventually.of_forall fun z => (mellin_shift f s d z).symm)

theorem mellin1_differentiableOn (f : ℝ → ℝ) (hmeas : Measurable f) {σ₀ : ℝ}
    (hconv : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Set.Ioi 1)) :
    DifferentiableOn ℂ (fun s : ℂ =>
      ∫ x in Set.Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)) {s | σ₀ < s.re} := by
  intro s hs
  change σ₀ < s.re at hs
  let d : ℝ := (s.re - σ₀) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hi := hconv (s.re - d) (by dsimp [d]; linarith)
  have ha := shifted_hasSeries hmeas s hd.le hi
  have hc : DifferentiableAt ℂ (fun z : ℂ => (s - z) / (d : ℂ)) s :=
    (differentiableAt_const s |>.sub differentiableAt_id).div_const (d : ℂ)
  have hh := (show DifferentiableAt ℂ (fun z => mellin1 f (s - (d : ℂ) * z))
      ((s - s) / (d : ℂ)) by simpa using ha.differentiableAt).comp s hc
  have heq : (fun z : ℂ => mellin1 f (s - (d : ℂ) * ((s - z) / (d : ℂ)))) =
      mellin1 f := by
    funext z
    congr 1
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
    ring
  change DifferentiableAt ℂ (fun z => mellin1 f (s - (d : ℂ) * ((s - z) / (d : ℂ)))) s at hh
  rw [heq] at hh
  exact hh.differentiableWithinAt

theorem landau_extend (f : ℝ → ℝ) (hf : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hmeas : Measurable f) {σc : ℝ}
    (hconv : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Set.Ioi 1))
    (G : ℂ → ℂ) {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (Metric.ball (σc : ℂ) r ∪ {s | σc < s.re}))
    (hFG : ∀ s : ℂ, σc < s.re → G s = mellin1 f s) :
    ∃ σ' < σc, ∀ σ : ℝ, σ' < σ →
      IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Set.Ioi 1) := by
  let d : ℝ := r / 8
  let c : ℝ := σc + r / 4
  let a : ℝ → ℝ := fun x => f x * Real.exp ((-c - 1) * Real.log x)
  let b : ℝ → ℝ := fun x => d * Real.log x
  let H : ℂ → ℂ := fun z => G ((c : ℂ) - (d : ℂ) * z)
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hwa : ∀ x, weight f (c : ℂ) x = (a x : ℂ) := by
    intro x
    simp [weight, a, Complex.ofReal_mul, Complex.ofReal_exp]
  have hi : IntegrableOn (fun x => |a x| * Real.exp |b x|) (Ioi 1) := by
    have hh := weight_majorant hmeas (c : ℂ) hd.le
      (hconv (c - d) (by dsimp [c, d]; linarith))
    simpa only [hwa, Complex.norm_real, Real.norm_eq_abs, b] using hh
  have han : ∀ᵐ x ∂volume.restrict (Ioi 1), 0 ≤ a x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (hf x hx.le) (Real.exp_pos _).le
  have hbn : ∀ᵐ x ∂volume.restrict (Ioi 1), 0 ≤ b x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hd.le (Real.log_nonneg hx.le)
  have hopen : IsOpen (Metric.ball (σc : ℂ) r ∪ {s : ℂ | σc < s.re}) :=
    Metric.isOpen_ball.union (isOpen_lt continuous_const Complex.continuous_re)
  have hH : DifferentiableOn ℂ H (Metric.closedBall 0 (4 : ℝ≥0)) := by
    intro z hz
    have hnz : ‖z‖ ≤ 4 := by simpa using hz
    have hball : (c : ℂ) - (d : ℂ) * z ∈ Metric.ball (σc : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hc : ‖((c : ℂ) - (σc : ℂ))‖ = r / 4 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        dsimp [c]
        rw [show σc + r / 4 - σc = r / 4 by ring, abs_of_pos (by positivity)]
      calc
        ‖((c : ℂ) - (d : ℂ) * z) - (σc : ℂ)‖ =
            ‖((c : ℂ) - (σc : ℂ)) - (d : ℂ) * z‖ := by congr 1; ring
        _ ≤ ‖((c : ℂ) - (σc : ℂ))‖ + ‖(d : ℂ) * z‖ := norm_sub_le _ _
        _ = r / 4 + d * ‖z‖ := by
          rw [hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
        _ < r := by dsimp [d] at *; nlinarith
    exact ((hG.differentiableAt (hopen.mem_nhds (Or.inl hball))).comp z
      ((differentiableAt_const (c : ℂ)).sub
        ((differentiableAt_const (d : ℂ)).mul differentiableAt_id))).differentiableWithinAt
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      (∫ x in Ioi 1, (a x : ℂ) * Complex.exp (z * b x)) = H z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with z hz
    have hnz : ‖z‖ < 1 := by simpa using hz
    have hre : σc < ((c : ℂ) - (d : ℂ) * z).re := by
      have hzre := Complex.re_le_norm z
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp [c, d] at *
      nlinarith
    rw [show H z = mellin1 f ((c : ℂ) - (d : ℂ) * z) from hFG _ hre,
      mellin_shift]
    simp only [hwa, b]
  have hleft := expIntegral_extend ha hb han hbn hi (R := 4) (by norm_num) hH heq
    (t := 3) (by norm_num) (by norm_num)
  have hli : IntegrableOn (fun x => f x * x ^ (-(c - 3 * d) - 1)) (Ioi 1) := by
    apply hleft.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [a, b]
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hx), mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  refine ⟨c - 3 * d, by dsimp [c, d]; linarith, ?_⟩
  intro σ hσ
  apply hli.mono' (show Measurable (fun x => f x * x ^ (-σ - 1)) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (hf x hx.le) (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hx)) _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)) (hf x hx.le)

#print axioms mellin1_differentiableOn
#print axioms landau_extend

end Landau
