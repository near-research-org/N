import GaussianFourier
import GaussianConverse
import KadiriAssembly
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Gaussian specialization of the proved zeta explicit formula. -/
namespace GaussianPrimeFormula
open Complex MeasureTheory Filter Asymptotics Polynomial
open scoped Topology
noncomputable section

lemma monomial_gaussian_decay {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (fun x : ℝ ↦ |x| ^ n * Real.exp (-q * x ^ 2))
      =O[cocompact ℝ] (fun x : ℝ ↦ Real.exp (-|x|)) := by
  have hp : (fun x : ℝ ↦ |x| ^ n * Real.exp (-(q / 2) * x ^ 2))
      =O[cocompact ℝ] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0 < q / 2)
        (n : ℝ)).isBigO_one ℝ
  have he : (fun x : ℝ ↦ Real.exp (-(q / 2) * x ^ 2))
      =O[cocompact ℝ] (fun x : ℝ ↦ Real.exp (-|x|)) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using
      (exp_neg_mul_sq_isLittleO_exp_neg (by positivity : 0 < q / 2)).isBigO.comp_tendsto
        (tendsto_norm_cocompact_atTop (E := ℝ))
  convert hp.mul he using 1
  · funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · simp

lemma complex_monomial_gaussian_decay {q : ℝ} (hq : 0 < q) (c : ℝ) (n : ℕ) :
    (fun x : ℝ ↦ (x : ℂ) ^ n * exp (-(q : ℂ) * (x : ℂ) ^ 2 - I * c * x))
      =O[cocompact ℝ] (fun x : ℝ ↦ Real.exp (-|x|)) := by
  apply IsBigO.of_norm_left
  convert monomial_gaussian_decay hq n using 1
  funext x
  simp [norm_pow, Complex.norm_exp, ← ofReal_pow, mul_re, sub_re]

lemma polynomial_gaussian_decay {q : ℝ} (hq : 0 < q) (c : ℝ) (P : ℂ[X]) :
    (fun x : ℝ ↦ P.eval (x : ℂ) * exp (-(q : ℂ) * (x : ℂ) ^ 2 - I * c * x))
      =O[cocompact ℝ] (fun x : ℝ ↦ Real.exp (-|x|)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simpa only [eval_add, add_mul] using hp.add hq'
  | monomial n b =>
    simpa only [eval_monomial, mul_assoc] using
      (complex_monomial_gaussian_decay hq c n).const_mul_left b

lemma contDiff_tiltedKernel {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ContDiff ℝ 1 (GaussianFourier.tiltedKernel a c) := by
  have heq : GaussianFourier.tiltedKernel a c = fun u : ℝ ↦
      (((1 / 2 - u ^ 2 / (4 * a ^ 2)) / (2 * a * Real.sqrt Real.pi) *
        Real.exp (-u ^ 2 / (4 * a ^ 2)) : ℝ) : ℂ) *
        exp (-I * c * u) * exp (-(u : ℂ) / 2) := by
    funext u
    rw [GaussianFourier.tiltedKernel, GaussianFourier.kernel_eq ha]
  rw [heq]
  have hof : ContDiff ℝ 1 (fun x : ℝ ↦ (x : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop

lemma tiltedKernel_zero_sum_summable {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun ρ : Kadiri.NontrivialZeros ↦
      (∫ u : ℝ, GaussianFourier.tiltedKernel a c u * exp ((ρ : ℂ) * u)) *
        (riemannZeta.order (ρ : ℂ) : ℂ)) := by
  simp_rw [GaussianFourier.tiltedKernel_transform ha]
  exact WeilZetaProved.summable_zeroSide a c

/-- Complex polynomial coefficient of the inverse Fourier Gaussian kernel. -/
def kernelPolynomial (a : ℝ) : ℂ[X] :=
  C (((2 * a * Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
    (C (1 / 2) - C (((4 * a ^ 2)⁻¹ : ℝ) : ℂ) * X ^ 2)

lemma tiltedKernel_eq_polynomial {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    GaussianFourier.tiltedKernel a c u =
      (kernelPolynomial a).eval (u : ℂ) *
        exp (-(((4 * a ^ 2)⁻¹ : ℝ) : ℂ) * (u : ℂ)^2 + (-I * c - 1 / 2) * u) := by
  rw [GaussianFourier.tiltedKernel, GaussianFourier.kernel_eq ha]
  simp only [kernelPolynomial, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
  push_cast
  rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 1
  · ring
  · congr 1
    ring

lemma polynomialGaussian_hasDerivAt (P : ℂ[X]) (q : ℝ) (b : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ P.eval (u : ℂ) * exp (-(q : ℂ) * (u : ℂ)^2 + b * u))
      ((P.derivative + P * (C (-(2 : ℂ) * q) * X + C b)).eval (x : ℂ) *
        exp (-(q : ℂ) * (x : ℂ)^2 + b * x)) x := by
  have h : HasDerivAt (fun u : ℂ ↦ P.eval u * exp (-(q : ℂ) * u^2 + b * u))
      ((P.derivative + P * (C (-(2 : ℂ) * q) * X + C b)).eval (x : ℂ) *
        exp (-(q : ℂ) * (x : ℂ)^2 + b * x)) (x : ℂ) := by
    convert (P.hasDerivAt (x : ℂ)).mul
      (((((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-(q : ℂ))).add
        ((hasDerivAt_id (x : ℂ)).const_mul b)).cexp) using 1
    · rfl
    · simp only [eval_add, eval_mul, eval_C, eval_X, id_eq, Pi.pow_apply, Pi.add_apply]
      ring
  exact h.comp_ofReal

lemma tiltedKernel_decay {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (fun u : ℝ ↦ GaussianFourier.tiltedKernel a c u * exp ((u : ℂ) / 2))
      =O[cocompact ℝ] (fun u : ℝ ↦ Real.exp (-|u|)) := by
  convert polynomial_gaussian_decay (by positivity : 0 < (4 * a ^ 2)⁻¹)
    c (kernelPolynomial a) using 1
  funext u
  rw [tiltedKernel_eq_polynomial ha, mul_assoc, ← exp_add]
  congr 2
  ring

lemma deriv_tiltedKernel_decay {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (fun u : ℝ ↦ deriv (GaussianFourier.tiltedKernel a c) u * exp ((u : ℂ) / 2))
      =O[cocompact ℝ] (fun u : ℝ ↦ Real.exp (-|u|)) := by
  let P := kernelPolynomial a
  let q : ℝ := (4 * a ^ 2)⁻¹
  let b : ℂ := -I * c - 1 / 2
  have heq : GaussianFourier.tiltedKernel a c = fun u : ℝ ↦
      P.eval (u : ℂ) * exp (-(q : ℂ) * (u : ℂ)^2 + b * u) := by
    funext u
    exact tiltedKernel_eq_polynomial ha c u
  rw [heq]
  simp_rw [(polynomialGaussian_hasDerivAt P q b _).deriv]
  convert polynomial_gaussian_decay (by positivity : 0 < q)
    c (P.derivative + P * (C (-(2 : ℂ) * q) * X + C b)) using 1
  funext u
  rw [mul_assoc, ← exp_add]
  congr 2
  dsimp [b]
  ring

lemma integrable_abs_pow_gaussian {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n * Real.exp (-q * x ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hq
    (show (-1 : ℝ) < (n : ℝ) by have := Nat.cast_nonneg (α := ℝ) n; linarith)).norm
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp] using h

lemma probe_real_norm (a c t : ℝ) :
    ‖WeilZetaProved.probe (a * ((t : ℂ) - c))‖ =
      a ^ 2 * |t - c| ^ 2 * Real.exp (-a ^ 2 * (t - c) ^ 2) := by
  have heq : (a : ℂ) * ((t : ℂ) - c) = ((a * (t - c) : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, WeilZetaProved.probe_norm]
  simp only [ofReal_re, ofReal_im, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_sub,
    mul_pow, sq_abs, neg_mul]

lemma gamma_integrable {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ ↦
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        WeilZetaProved.probe (a * ((t : ℂ) - c))) := by
  obtain ⟨C, hC, hbound⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 1 / 2) (b := 1 / 2) (by norm_num)
  have hd : Continuous (fun t : ℝ ↦ digamma ((1 / 2 + (t : ℂ) * I) / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Complex.differentiableAt_digamma_of_re_pos ?_).continuousAt.comp
    · fun_prop
    · norm_num [div_ofNat_re, mul_re]
  have hcont : Continuous (fun t : ℝ ↦
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        WeilZetaProved.probe (a * ((t : ℂ) - c))) := by
    unfold WeilZetaProved.probe
    fun_prop
  have h2 := integrable_abs_pow_gaussian (sq_pos_of_pos ha) 2
  have h3 := integrable_abs_pow_gaussian (sq_pos_of_pos ha) 3
  have hi := ((h3.add (h2.const_mul (|c| + 2))).const_mul (C * a ^ 2)).comp_sub_right c
  refine hi.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, probe_real_norm]
  have hd1 : |(digamma ((1 / 2 + (t : ℂ) * I) / 2)).re| ≤ C * (|t| + 2) := by
    refine (Complex.abs_re_le_norm _).trans ((hbound (1 / 2 + (t : ℂ) * I)
      (by norm_num) (by norm_num)).trans ?_)
    simp only [add_im, div_ofNat_im, one_im, ofReal_im, mul_im, ofReal_re, I_im,
      I_re, mul_one, mul_zero, add_zero, zero_div, zero_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < |t| + 2)
    linarith
  have ht : |t| ≤ |t - c| + |c| := by simpa using abs_add_le (t - c) c
  have hd2 : |(digamma ((1 / 2 + (t : ℂ) * I) / 2)).re| ≤
      C * (|t - c| + |c| + 2) := hd1.trans (by gcongr)
  calc
    _ ≤ (C * (|t - c| + |c| + 2)) *
        (a ^ 2 * |t - c| ^ 2 * Real.exp (-a ^ 2 * (t - c) ^ 2)) :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    _ = _ := by dsimp; ring

lemma gamma_integrable_tiltedKernel {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun t : ℝ ↦
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        ∫ u : ℝ, GaussianFourier.tiltedKernel a c u * exp ((1 / 2 + (t : ℂ) * I) * u)) := by
  simp_rw [GaussianFourier.tiltedKernel_transform ha]
  have heq (t : ℝ) : WeilZetaProved.freq (1 / 2 + (t : ℂ) * I) = t := by
    simp only [WeilZetaProved.freq, add_sub_cancel_left]
    ring_nf
    simp [I_sq]
  simp_rw [heq]
  exact gamma_integrable ha c

/-- The prime and archimedean expression for the Gaussian probe. This definition has no zero sum. -/
def primeSide (a c : ℝ) : ℂ :=
  WeilZetaProved.probe (a * (-I / 2 - c)) +
    WeilZetaProved.probe (a * (I / 2 - c)) -
    GaussianFourier.tiltedKernel a c 0 * (Real.log Real.pi : ℂ) -
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      GaussianFourier.tiltedKernel a c (Real.log n)) -
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)) *
      GaussianFourier.tiltedKernel a c (-Real.log n)) +
    (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
      ((digamma ((1 / 2 + (t : ℂ) * I) / 2)).re : ℂ) *
        WeilZetaProved.probe (a * ((t : ℂ) - c))

/-- The unconditional Gaussian explicit formula, for the actual Mathlib zeta zeros. -/
theorem zeroSide_eq_primeSide {a : ℝ} (ha : 0 < a) (c : ℝ) :
    WeilZetaProved.zeroSide a c = primeSide a c := by
  have h := Kadiri.kadiri_thm_3_1_q1_proved
    (contDiff_tiltedKernel ha c) (b := 1 / 2) (by norm_num)
    (by simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, neg_one_mul] using tiltedKernel_decay ha c)
    (by simpa only [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, neg_one_mul] using deriv_tiltedKernel_decay ha c)
    (tiltedKernel_zero_sum_summable ha c) (gamma_integrable_tiltedKernel ha c)
  dsimp only at h
  simp only [neg_neg, neg_zero] at h
  simp_rw [GaussianFourier.tiltedKernel_transform ha] at h
  have hf1 : WeilZetaProved.freq 1 = -I / 2 := by unfold WeilZetaProved.freq; ring
  have hf0 : WeilZetaProved.freq 0 = I / 2 := by unfold WeilZetaProved.freq; ring
  have hft (t : ℝ) : WeilZetaProved.freq (1 / 2 + (t : ℂ) * I) = t := by
    simp only [WeilZetaProved.freq, add_sub_cancel_left]
    ring_nf
    simp [I_sq]
  simp_rw [hf1, hf0, hft] at h
  unfold primeSide WeilZetaProved.zeroSide
  linear_combination h

/-- Positivity of this exact prime expression is equivalent to Mathlib's Riemann hypothesis.
The unconditional positivity inequality remains a separate mathematical obligation. -/
theorem RH_iff_primeSide_nonneg :
    RiemannHypothesis ↔ ∀ a c : ℝ, 0 < a → 0 ≤ (primeSide a c).re := by
  rw [GaussianConverse.RH_iff_zeroSide_nonneg]
  constructor
  · intro h a c ha
    rw [← zeroSide_eq_primeSide ha c]
    exact h a c ha
  · intro h a c ha
    rw [zeroSide_eq_primeSide ha c]
    exact h a c ha

end
end GaussianPrimeFormula
