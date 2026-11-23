import WeilZeroSideProved
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The exact inverse Fourier kernel of the Gaussian probe, including complex frequencies. -/
namespace GaussianFourier
open Complex MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

lemma gaussian_first_moment (v : ℝ≥0) (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) * exp (z * x) ∂gaussianReal 0 v) =
      (v : ℂ) * z * exp ((v : ℂ) * z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  have h1 := hasDerivAt_complexMGF hz
  have h2 : HasDerivAt (fun w : ℂ ↦ exp ((v : ℂ) * w ^ 2 / 2))
      ((v : ℂ) * z * exp ((v : ℂ) * z ^ 2 / 2)) z := by
    convert (((hasDerivAt_id z).pow 2).const_mul (v : ℂ) |>.div_const 2).cexp using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply]
      ring
  have heq : complexMGF id (gaussianReal 0 v) =
      fun w : ℂ ↦ exp ((v : ℂ) * w ^ 2 / 2) := by
    funext w
    simp [complexMGF_id_gaussianReal]
  rw [heq] at h1
  exact h1.unique h2

lemma gaussian_second_moment (v : ℝ≥0) (z : ℂ) :
    (∫ x : ℝ, (x : ℂ) ^ 2 * exp (z * x) ∂gaussianReal 0 v) =
      ((v : ℂ) + (v : ℂ) ^ 2 * z ^ 2) * exp ((v : ℂ) * z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  have h1 := hasDerivAt_integral_pow_mul_exp hz 1
  simp only [id_eq, pow_one, Nat.reduceAdd] at h1
  simp_rw [gaussian_first_moment] at h1
  have h2 : HasDerivAt (fun w : ℂ ↦ (v : ℂ) * w * exp ((v : ℂ) * w ^ 2 / 2))
      (((v : ℂ) + (v : ℂ) ^ 2 * z ^ 2) * exp ((v : ℂ) * z ^ 2 / 2)) z := by
    convert ((hasDerivAt_id z).const_mul (v : ℂ)).mul
      ((((hasDerivAt_id z).pow 2).const_mul (v : ℂ) |>.div_const 2).cexp) using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply]
      ring
  exact h1.unique h2

lemma gaussian_weighted_moment (v : ℝ≥0) (hv : v ≠ 0) (z : ℂ) :
    (∫ x : ℝ, ((1 / 2 : ℂ) - (x : ℂ) ^ 2 / (2 * v)) * exp (z * x)
      ∂gaussianReal 0 v) =
      (-((v : ℂ) * z ^ 2) / 2) * exp ((v : ℂ) * z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  have h0 : Integrable (fun x : ℝ ↦ exp (z * x)) (gaussianReal 0 v) := by
    simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz 0
  have h2 : Integrable (fun x : ℝ ↦ (x : ℂ)^2 * exp (z * x)) (gaussianReal 0 v) := by
    simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz 2
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  calc
    _ = (1 / 2 : ℂ) * (∫ x : ℝ, exp (z * x) ∂gaussianReal 0 v) -
        (2 * (v : ℂ))⁻¹ * (∫ x : ℝ, (x : ℂ)^2 * exp (z * x) ∂gaussianReal 0 v) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h0.const_mul _) (h2.const_mul _)]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      rw [gaussian_second_moment]
      have hmgf : (∫ x : ℝ, exp (z * x) ∂gaussianReal 0 v) =
          exp ((v : ℂ) * z ^ 2 / 2) := by
        simpa [complexMGF] using (complexMGF_id_gaussianReal (μ := 0) (v := v) z)
      rw [hmgf]
      field_simp
      ring

/-- Variance whose normal density is the inverse Fourier transform of `exp (-(a*z)^2)`. -/
def variance (a : ℝ) : ℝ≥0 := ⟨2 * a ^ 2, by positivity⟩

@[simp] lemma variance_coe (a : ℝ) : (variance a : ℝ) = 2 * a ^ 2 := rfl

@[simp] lemma variance_coe_complex (a : ℝ) : (variance a : ℂ) = 2 * (a : ℂ) ^ 2 := by
  change ((2 * a ^ 2 : ℝ) : ℂ) = _
  push_cast
  rfl

lemma variance_ne_zero {a : ℝ} (ha : 0 < a) : variance a ≠ 0 := by
  apply ne_of_gt
  change 0 < 2 * a ^ 2
  positivity

/-- The unshifted real polynomial times Gaussian part, modulated by the center `c`. -/
def kernel (a c u : ℝ) : ℂ :=
  (gaussianPDFReal 0 (variance a) u : ℂ) *
    ((1 / 2 : ℂ) - (u : ℂ) ^ 2 / (2 * (variance a : ℂ))) * exp (-I * c * u)

/-- The constants and modulation sign in the inverse Fourier kernel, in closed form. -/
theorem kernel_eq {a : ℝ} (ha : 0 < a) (c u : ℝ) :
    kernel a c u =
      (((1 / 2 - u ^ 2 / (4 * a ^ 2)) / (2 * a * Real.sqrt Real.pi) *
        Real.exp (-u ^ 2 / (4 * a ^ 2)) : ℝ) : ℂ) * exp (-I * c * u) := by
  have hs : Real.sqrt (2 * Real.pi * (2 * a ^ 2)) = 2 * a * Real.sqrt Real.pi := by
    rw [show 2 * Real.pi * (2 * a ^ 2) = (2 * a) ^ 2 * Real.pi by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  unfold kernel gaussianPDFReal
  simp only [variance_coe, sub_zero, hs]
  push_cast
  congr 1
  ring_nf

/-- The paper Fourier convention is `∫ k(u) exp(i*z*u) du`, with arbitrary complex `z`. -/
theorem transform_kernel {a : ℝ} (ha : 0 < a) (c : ℝ) (z : ℂ) :
    (∫ u : ℝ, kernel a c u * exp (I * z * u)) =
      WeilZetaProved.probe (a * (z - c)) := by
  calc
    _ = ∫ u : ℝ, ((1 / 2 : ℂ) - (u : ℂ) ^ 2 / (2 * (variance a : ℂ))) *
        exp ((I * (z - c)) * u) ∂gaussianReal 0 (variance a) := by
      rw [integral_gaussianReal_eq_integral_smul (variance_ne_zero ha)]
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [kernel, Complex.real_smul]
      rw [mul_assoc, mul_assoc, ← exp_add]
      congr 3
      ring
    _ = (-((variance a : ℂ) * (I * (z - c)) ^ 2) / 2) *
        exp ((variance a : ℂ) * (I * (z - c)) ^ 2 / 2) :=
      gaussian_weighted_moment (variance a) (variance_ne_zero ha) (I * (z - c))
    _ = _ := by
      unfold WeilZetaProved.probe
      rw [variance_coe_complex]
      simp only [mul_pow, I_sq]
      congr 1
      · ring
      · congr 1
        ring

/-- The exponential tilt appropriate for the bilateral Laplace transform in Kadiri's formula. -/
def tiltedKernel (a c u : ℝ) : ℂ := kernel a c u * exp (-(u : ℂ) / 2)

/-- The tilted bilateral Laplace transform at `-ρ` is the exact Gaussian zeta-zero probe. -/
theorem tiltedKernel_transform {a : ℝ} (ha : 0 < a) (c : ℝ) (ρ : ℂ) :
    (∫ u : ℝ, tiltedKernel a c u * exp (ρ * u)) =
      WeilZetaProved.probe (a * (WeilZetaProved.freq ρ - c)) := by
  rw [← transform_kernel ha c (WeilZetaProved.freq ρ)]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [tiltedKernel, mul_assoc, ← exp_add, WeilZetaProved.freq]
  congr 2
  ring_nf
  simp only [I_sq]
  ring

end
end GaussianFourier
