import HBridgeZeros
import Zeta23.Poisson.PaperFT

/-! **Fourier bounds on the strip and pole-value correctors (108, hbridge step 2).**

For a compactly supported `C¹` function `F` and `|Im z| ≤ 1/2`,
`‖paperFT F z‖ · (1 + |Re z|) ≤ ∫ (‖F‖ + ‖F'‖) e^{|u|/2}`: a bound that does not depend on the
size of the support, only on an exponentially weighted norm. Translation multiplies the
transform by an exponential, and every pair of values at `±i/2` is attained by a compactly
supported smooth function. -/

namespace N.HBridge

open Complex Zeta23 Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section

/-- The exponentially weighted `W^{1,1}` norm controlling transforms on the strip `|Im z| ≤ 1/2`. -/
def wnorm (F : ℝ → ℂ) : ℝ := ∫ u, (‖F u‖ + ‖deriv F u‖) * Real.exp (|u| / 2)

lemma norm_cexp_le_weight {z : ℂ} (hz : |z.im| ≤ 1 / 2) (u : ℝ) :
    ‖cexp (I * z * u)‖ ≤ Real.exp (|u| / 2) := by
  rw [norm_cexp_I_mul, Real.exp_le_exp]
  have h1 : -(z.im * u) ≤ |z.im| * |u| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h2 : |z.im| * |u| ≤ 1 / 2 * |u| := mul_le_mul_of_nonneg_right hz (abs_nonneg u)
  linarith

lemma integrable_weighted {F : ℝ → ℂ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (fun u => ‖F u‖ * Real.exp (|u| / 2)) :=
  (hF.norm.mul (by fun_prop)).integrable_of_hasCompactSupport hc.norm.mul_right

/-- Zeroth-order strip bound, uniform in the support. -/
theorem norm_paperFT_le_weighted {F : ℝ → ℂ} (hF : Continuous F) (hc : HasCompactSupport F)
    {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖paperFT F z‖ ≤ ∫ u, ‖F u‖ * Real.exp (|u| / 2) := by
  rw [paperFT_def]
  refine norm_integral_le_of_norm_le (integrable_weighted hF hc) (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_cexp_le_weight hz u) (norm_nonneg _)

/-- First-order strip bound: `‖z‖ ‖h_F(z)‖ ≤ ∫ ‖F'‖ e^{|u|/2}`. -/
theorem norm_mul_paperFT_le_weighted {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖z‖ * ‖paperFT F z‖ ≤ ∫ u, ‖deriv F u‖ * Real.exp (|u| / 2) := by
  have h := norm_paperFT_le_weighted (hF.continuous_deriv le_rfl) hc.deriv hz
  rw [paperFT_deriv hF hc, norm_mul, norm_neg, norm_mul, norm_I, one_mul] at h
  exact h

/-- The combined strip bound used for dominated convergence over the zeros. -/
theorem norm_paperFT_mul_le_wnorm {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    ‖paperFT F z‖ * (1 + |z.re|) ≤ wnorm F := by
  have h0 := norm_paperFT_le_weighted hF.continuous hc hz
  have h1 := norm_mul_paperFT_le_weighted hF hc hz
  have hre : |z.re| ≤ ‖z‖ := abs_re_le_norm z
  have hsplit : wnorm F = (∫ u, ‖F u‖ * Real.exp (|u| / 2)) +
      ∫ u, ‖deriv F u‖ * Real.exp (|u| / 2) := by
    rw [wnorm, ← integral_add (integrable_weighted hF.continuous hc)
      (integrable_weighted (hF.continuous_deriv le_rfl) hc.deriv)]
    congr 1; funext u; ring
  rw [hsplit]
  nlinarith [norm_nonneg (paperFT F z)]

lemma wnorm_nonneg (F : ℝ → ℂ) : 0 ≤ wnorm F :=
  integral_nonneg fun u => mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.exp_pos _).le

/-- Translation: `h_{F(· + s)}(z) = e^{-izs} h_F(z)`. -/
theorem paperFT_comp_add (F : ℝ → ℂ) (s : ℝ) (z : ℂ) :
    paperFT (fun u => F (u + s)) z = cexp (-(I * z * s)) * paperFT F z := by
  rw [paperFT_def, paperFT_def, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun u : ℝ => cexp (-(I * z * s)) * (F u * cexp (I * z * u))) s]
  congr 1
  funext u
  rw [show cexp (-(I * z * s)) * (F (u + s) * cexp (I * z * ((u + s : ℝ) : ℂ))) =
    F (u + s) * (cexp (-(I * z * s)) * cexp (I * z * ((u + s : ℝ) : ℂ))) by ring, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- Linearity on compactly supported continuous functions. -/
theorem paperFT_lincomb {p q : ℝ → ℂ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hq : Continuous q) (hqc : HasCompactSupport q) (x y z : ℂ) :
    paperFT (fun u => x * p u + y * q u) z = x * paperFT p z + y * paperFT q z := by
  have ip : Integrable (fun u : ℝ => p u * cexp (I * z * u)) :=
    (hp.mul (by fun_prop)).integrable_of_hasCompactSupport hpc.mul_right
  have iq : Integrable (fun u : ℝ => q u * cexp (I * z * u)) :=
    (hq.mul (by fun_prop)).integrable_of_hasCompactSupport hqc.mul_right
  rw [paperFT_def, paperFT_def, paperFT_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ip.const_mul x) (iq.const_mul y)]
  congr 1; funext u; ring

/-- A fixed smooth bump (real-valued, `[0,1]`, equal to 1 on `[-1,1]`, supported in `[-2,2]`). -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bump_contDiff : ContDiff ℝ 2 (fun u : ℝ => ((bump u : ℝ) : ℂ)) :=
  ofRealCLM.contDiff.comp (bump.contDiff (n := 2))

lemma bump_hasCompactSupport : HasCompactSupport (fun u : ℝ => ((bump u : ℝ) : ℂ)) :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The transform of the bump at `±i/2` is a positive real number, in particular nonzero. -/
lemma paperFT_bump_ne_zero (σ : ℝ) :
    paperFT (fun u : ℝ => ((bump u : ℝ) : ℂ)) (σ * I) ≠ 0 := by
  have heq : paperFT (fun u : ℝ => ((bump u : ℝ) : ℂ)) (σ * I) =
      (((∫ u : ℝ, bump u * Real.exp (-(σ * u))) : ℝ) : ℂ) := by
    rw [paperFT_def, ← integral_complex_ofReal]
    congr 1; funext u
    push_cast
    congr 1
    congr 1
    ring_nf; rw [I_sq]; ring
  rw [heq, Complex.ofReal_ne_zero]
  apply ne_of_gt
  have hc : Continuous (fun u : ℝ => bump u * Real.exp (-(σ * u))) := by
    have := bump.continuous; fun_prop
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact bump.hasCompactSupport.mul_right
  · intro u; exact mul_nonneg bump.nonneg (Real.exp_pos _).le
  · rw [bump.one_of_mem_closedBall (by simp [bump])]; simp

/-- Every pair of values at `i/2` and `-i/2` is attained by a compactly supported smooth function. -/
theorem exists_poleValues (α β : ℂ) : ∃ ψ : ℝ → ℂ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
    paperFT ψ (I / 2) = α ∧ paperFT ψ (-I / 2) = β := by
  set p : ℝ → ℂ := fun u => ((bump u : ℝ) : ℂ) with hp
  set q : ℝ → ℂ := fun u => p (u + (-1)) with hq
  have hpd : ContDiff ℝ 2 p := bump_contDiff
  have hpc : HasCompactSupport p := bump_hasCompactSupport
  have hqd : ContDiff ℝ 2 q := hpd.comp (contDiff_id.add contDiff_const)
  have hqc : HasCompactSupport q := hpc.comp_homeomorph (Homeomorph.addRight (-1))
  set A := paperFT p (I / 2) with hA
  set B := paperFT p (-I / 2) with hB
  have hA0 : A ≠ 0 := by
    have := paperFT_bump_ne_zero (1 / 2)
    rw [hA]; convert this using 2; push_cast; ring
  have hB0 : B ≠ 0 := by
    have := paperFT_bump_ne_zero (-1 / 2)
    rw [hB]; convert this using 2; push_cast; ring
  set e1 : ℂ := cexp (-(I * (I / 2) * ((-1 : ℝ) : ℂ))) with he1
  set e2 : ℂ := cexp (-(I * (-I / 2) * ((-1 : ℝ) : ℂ))) with he2
  have hqA : paperFT q (I / 2) = e1 * A := paperFT_comp_add p (-1) (I / 2)
  have hqB : paperFT q (-I / 2) = e2 * B := paperFT_comp_add p (-1) (-I / 2)
  have he : e2 - e1 ≠ 0 := by
    have h1 : e1 = ((Real.exp (-1 / 2) : ℝ) : ℂ) := by
      rw [he1, Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    have h2 : e2 = ((Real.exp (1 / 2) : ℝ) : ℂ) := by
      rw [he2, Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
    rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
    intro h
    have := Real.exp_injective h
    norm_num at this
  set y : ℂ := (β / B - α / A) / (e2 - e1)
  set x : ℂ := α / A - y * e1
  refine ⟨fun u => x * p u + y * q u, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul hpd).add (contDiff_const.mul hqd)
  · exact hpc.mul_left.add hqc.mul_left
  · rw [paperFT_lincomb hpd.continuous hpc hqd.continuous hqc, hqA, ← hA]
    simp only [x]
    field_simp
    ring
  · rw [paperFT_lincomb hpd.continuous hpc hqd.continuous hqc, hqB, ← hB]
    simp only [x, y]
    field_simp
    ring

#print axioms norm_paperFT_mul_le_wnorm
#print axioms paperFT_comp_add
#print axioms exists_poleValues

end
end N.HBridge
