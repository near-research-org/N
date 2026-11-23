import HBridgeFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! **The Gaussian target and its weighted bounds (108, hbridge step 3).**

With `β = 1/(2a²)`, the function `gauss a c u = u · e^{-βu² - icu}` has transform
`i a² S (z - c) e^{-a²(z-c)²/2}` on the strip `|Im z| ≤ 1/2` (`S = (π/β)^{1/2}`), so a normalized
multiple `gaussN a c` has transform `a (z - c) e^{-a²(z-c)²/2}`. Its square is the Gaussian probe
`WeilZetaProved.probe (a (z - c))`. The function and its derivative are dominated by the integrable
weight `(1 + |u| + u²) e^{-βu² + |u|/2}` (dominating the factor `e^{|u|/2}` of the strip). -/

namespace N.HBridge

open Complex Zeta23 Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section

/-- The integrable weight. -/
def omega (β : ℝ) (u : ℝ) : ℝ := (1 + |u| + u ^ 2) * Real.exp (-β * u ^ 2 + |u| / 2)

lemma omega_nonneg (β u : ℝ) : 0 ≤ omega β u := by
  unfold omega; positivity

lemma omega_le (β : ℝ) (hβ : 0 < β) (u : ℝ) :
    omega β u ≤ ((2 + 8 / β) * Real.exp (1 / (4 * β))) * Real.exp (-(β / 2) * u ^ 2) := by
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have h1 : |u| / 2 ≤ β * u ^ 2 / 4 + 1 / (4 * β) := by
    have hq := sq_nonneg (β * |u| - 1)
    have hid : (β * |u|) ^ 2 = β ^ 2 * u ^ 2 := by rw [mul_pow, hu2]
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg u]
  have h2 : 1 + |u| + u ^ 2 ≤ (2 + 8 / β) * Real.exp (β * u ^ 2 / 4) := by
    have he := Real.add_one_le_exp (β * u ^ 2 / 4)
    have hab : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1)]
    have h8 : 0 ≤ 8 / β := by positivity
    have hexp : 0 ≤ Real.exp (β * u ^ 2 / 4) := (Real.exp_pos _).le
    have : 2 + 2 * u ^ 2 ≤ (2 + 8 / β) * (β * u ^ 2 / 4 + 1) := by
      have : 8 / β * (β * u ^ 2 / 4) = 2 * u ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg u, mul_nonneg h8 (sq_nonneg u)]
    calc 1 + |u| + u ^ 2 ≤ 2 + 2 * u ^ 2 := by linarith
      _ ≤ (2 + 8 / β) * (β * u ^ 2 / 4 + 1) := this
      _ ≤ (2 + 8 / β) * Real.exp (β * u ^ 2 / 4) := by gcongr
  unfold omega
  calc (1 + |u| + u ^ 2) * Real.exp (-β * u ^ 2 + |u| / 2)
      ≤ ((2 + 8 / β) * Real.exp (β * u ^ 2 / 4)) *
          Real.exp (-β * u ^ 2 + (β * u ^ 2 / 4 + 1 / (4 * β))) := by
        gcongr
    _ = ((2 + 8 / β) * Real.exp (1 / (4 * β))) * Real.exp (-(β / 2) * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring

lemma continuous_omega (β : ℝ) : Continuous (omega β) := by
  unfold omega; fun_prop

theorem integrable_omega {β : ℝ} (hβ : 0 < β) : Integrable (omega β) := by
  refine Integrable.mono'
    ((integrable_exp_neg_mul_sq (half_pos hβ)).const_mul ((2 + 8 / β) * Real.exp (1 / (4 * β))))
    (continuous_omega β).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (omega_nonneg β u)]
  exact omega_le β hβ u

/-! ### The Gaussian test function -/

/-- `β = 1/(2a²)`. -/
def beta (a : ℝ) : ℝ := (2 * a ^ 2)⁻¹

lemma beta_pos {a : ℝ} (ha : 0 < a) : 0 < beta a := by unfold beta; positivity

/-- The Gaussian exponential `e^{-βu² - icu}`. -/
def gE (a c : ℝ) (u : ℝ) : ℂ := cexp (-(beta a : ℂ) * (u : ℂ) ^ 2 - I * c * u)

/-- `u · e^{-βu² - icu}`. -/
def gauss (a c : ℝ) (u : ℝ) : ℂ := (u : ℂ) * gE a c u

/-- Its derivative `(1 - 2βu² - icu) e^{-βu² - icu}`. -/
def gaussD (a c : ℝ) (u : ℝ) : ℂ := (1 - 2 * (beta a : ℂ) * (u : ℂ) ^ 2 - I * c * u) * gE a c u

lemma norm_gE (a c u : ℝ) : ‖gE a c u‖ = Real.exp (-beta a * u ^ 2) := by
  rw [gE, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, pow_two]

lemma hasDerivAt_gE (a c u : ℝ) :
    HasDerivAt (gE a c) ((-2 * (beta a : ℂ) * u - I * c) * gE a c u) u := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have hp : HasDerivAt (fun x : ℝ => -(beta a : ℂ) * (x : ℂ) ^ 2 - I * c * x)
      (-(beta a : ℂ) * (2 * (u : ℂ) ^ 1 * 1) - I * c * 1) u :=
    ((hx.pow 2).const_mul _).sub (hx.const_mul _)
  have := hp.cexp
  unfold gE
  convert this using 1
  ring

lemma hasDerivAt_gauss (a c u : ℝ) : HasDerivAt (gauss a c) (gaussD a c u) u := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have := hx.mul (hasDerivAt_gE a c u)
  unfold gauss gaussD
  convert this using 1
  ring

lemma contDiff_gE (a c : ℝ) : ContDiff ℝ ⊤ (gE a c) := by
  unfold gE
  have : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  fun_prop

lemma contDiff_gauss (a c : ℝ) : ContDiff ℝ ⊤ (gauss a c) := by
  unfold gauss
  have : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  exact this.mul (contDiff_gE a c)

lemma continuous_gaussD (a c : ℝ) : Continuous (gaussD a c) := by
  unfold gaussD
  have := (contDiff_gE a c).continuous
  fun_prop

lemma norm_gauss_mul_le (a c u : ℝ) :
    ‖gauss a c u‖ * Real.exp (|u| / 2) ≤ omega (beta a) u := by
  rw [gauss, norm_mul, norm_gE, Complex.norm_real, Real.norm_eq_abs, omega,
    Real.exp_add, ← mul_assoc]
  gcongr
  nlinarith [sq_nonneg u]

lemma norm_gaussD_mul_le (a c u : ℝ) :
    ‖gaussD a c u‖ * Real.exp (|u| / 2) ≤ (1 + 2 * beta a + |c|) * omega (beta a) u := by
  have hb : 0 ≤ beta a := by unfold beta; positivity
  have hn : ‖(1 - 2 * (beta a : ℂ) * (u : ℂ) ^ 2 - I * c * u)‖ ≤ 1 + 2 * beta a * u ^ 2 + |c| * |u| := by
    calc ‖(1 - 2 * (beta a : ℂ) * (u : ℂ) ^ 2 - I * c * u)‖
        ≤ ‖(1 : ℂ) - 2 * (beta a : ℂ) * (u : ℂ) ^ 2‖ + ‖I * c * u‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖2 * (beta a : ℂ) * (u : ℂ) ^ 2‖) + ‖I * c * u‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 1 + 2 * beta a * u ^ 2 + |c| * |u| := by
          simp only [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_I,
            Complex.norm_ofNat, one_mul, sq_abs, abs_of_nonneg hb]
  rw [gaussD, norm_mul, norm_gE, omega, Real.exp_add]
  have hpoly : 1 + 2 * beta a * u ^ 2 + |c| * |u| ≤ (1 + 2 * beta a + |c|) * (1 + |u| + u ^ 2) := by
    nlinarith [abs_nonneg c, abs_nonneg u, sq_nonneg u, mul_nonneg (abs_nonneg c) (sq_nonneg u),
      mul_nonneg hb (abs_nonneg u), mul_nonneg (abs_nonneg c) (abs_nonneg u)]
  calc ‖(1 - 2 * (beta a : ℂ) * (u : ℂ) ^ 2 - I * c * u)‖ * Real.exp (-beta a * u ^ 2) *
        Real.exp (|u| / 2)
      ≤ (1 + 2 * beta a * u ^ 2 + |c| * |u|) * Real.exp (-beta a * u ^ 2) * Real.exp (|u| / 2) := by
        gcongr
    _ ≤ ((1 + 2 * beta a + |c|) * (1 + |u| + u ^ 2)) * Real.exp (-beta a * u ^ 2) *
        Real.exp (|u| / 2) := by gcongr
    _ = _ := by ring

/-! ### The transform of `gauss` on the strip -/

/-- `S = (π/β)^{1/2}`, the Gaussian integral. -/
def gS (a : ℝ) : ℂ := ((Real.pi : ℂ) / (beta a : ℂ)) ^ (1 / 2 : ℂ)

lemma gS_ne_zero {a : ℝ} (ha : 0 < a) : gS a ≠ 0 := by
  rw [gS, Ne, Complex.cpow_eq_zero_iff]
  intro h
  have hb : (beta a : ℂ) ≠ 0 := by exact_mod_cast (beta_pos ha).ne'
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hb h.1

theorem paperFT_gauss {a : ℝ} (ha : 0 < a) (c : ℝ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    paperFT (gauss a c) z =
      I * a ^ 2 * gS a * (z - c) * cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2) := by
  set w : ℂ := z - c with hw
  set b : ℂ := -(beta a : ℂ) with hbdef
  have hbre : b.re < 0 := by simp [hbdef, beta_pos ha]
  set Q : ℝ → ℂ := fun u => cexp (b * (u : ℂ) ^ 2 + (I * w) * u + 0) with hQ
  have hint : ∀ u : ℝ, gauss a c u * cexp (I * z * u) = (u : ℂ) * Q u := by
    intro u
    simp only [gauss, gE, hQ, mul_assoc, ← Complex.exp_add, hbdef, hw]
    congr 2; ring
  have hQi : Integrable Q := integrable_cexp_quadratic' hbre (I * w) 0
  have hnQ : ∀ u : ℝ, ‖Q u‖ ≤ Real.exp (-beta a * u ^ 2 + |u| / 2) := by
    intro u
    rw [hQ, Complex.norm_exp, Real.exp_le_exp]
    have hwim : w.im = z.im := by simp [hw]
    have h1 : -(z.im * u) ≤ |u| / 2 := by
      have := mul_le_mul_of_nonneg_right hz (abs_nonneg u)
      have h2 : -(z.im * u) ≤ |z.im| * |u| := by rw [← abs_mul]; exact neg_le_abs _
      linarith
    simp [hbdef, Complex.add_re, Complex.mul_re, pow_two, hwim]
    nlinarith [h1]
  have huQi : Integrable (fun u : ℝ => (u : ℂ) * Q u) := by
    refine Integrable.mono' (integrable_omega (beta_pos ha))
      ((continuous_ofReal.mul (by simp only [hQ]; fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, omega]
    have := hnQ u
    have : |u| ≤ 1 + |u| + u ^ 2 := by nlinarith [sq_nonneg u]
    gcongr
  have hderiv : ∀ u : ℝ, HasDerivAt Q ((2 * b * u + I * w) * Q u) u := by
    intro u
    have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have hp := (((hx.pow 2).const_mul b).add (hx.const_mul (I * w))).add_const 0
    convert hp.cexp using 1
    simp [hQ]; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (((huQi.const_mul (2 * b)).add (hQi.const_mul (I * w))).congr
      (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)) hQi
  have hsplit : ∫ u : ℝ, (2 * b * u + I * w) * Q u =
      2 * b * (∫ u : ℝ, (u : ℂ) * Q u) + I * w * ∫ u : ℝ, Q u := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (huQi.const_mul _)
      (hQi.const_mul _)]
    congr 1; funext u; ring
  have hgauss := integral_cexp_quadratic hbre (I * w) 0
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hbre; simp at hbre
  have hmain : ∫ u : ℝ, (u : ℂ) * Q u = -(I * w) / (2 * b) * ∫ u : ℝ, Q u := by
    rw [hsplit] at hzero
    field_simp
    linear_combination hzero
  rw [paperFT_def]
  simp_rw [hint]
  rw [hmain]
  simp only [hQ] at hgauss ⊢
  rw [hgauss]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbval : b = -(1 / (2 * (a : ℂ) ^ 2)) := by
    rw [hbdef, beta]; push_cast; ring
  have hS : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) = gS a := by
    rw [gS, hbdef, neg_neg]
  rw [hS]
  have hexp : (0 : ℂ) - (I * w) ^ 2 / (4 * b) = -((a : ℂ) ^ 2 * w ^ 2) / 2 := by
    rw [hbval]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hexp, hbval]
  field_simp

/-! ### The normalized target `gaussN`, with transform `a (z - c) e^{-a²(z-c)²/2}` -/

/-- The normalizing constant `κ = (i a S)⁻¹`. -/
def kappa (a : ℝ) : ℂ := (I * a * gS a)⁻¹

def gaussN (a c : ℝ) (u : ℝ) : ℂ := kappa a * gauss a c u

/-- The target transform. -/
def Htarget (a c : ℝ) (z : ℂ) : ℂ := a * (z - c) * cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2)

lemma paperFT_const_mul (k : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    paperFT (fun u => k * f u) z = k * paperFT f z := by
  rw [paperFT_def, paperFT_def, ← integral_const_mul]
  congr 1; funext u; ring

theorem paperFT_gaussN {a : ℝ} (ha : 0 < a) (c : ℝ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    paperFT (gaussN a c) z = Htarget a c z := by
  have hS := gS_ne_zero ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold gaussN
  rw [paperFT_const_mul, paperFT_gauss ha c hz, kappa, Htarget]
  field_simp

/-- The target transform is real on the real line: `conj (H (conj z)) = H z`; and its square is the
Gaussian probe of `WeilZetaProved`. -/
theorem Htarget_pair (a c : ℝ) (z : ℂ) :
    Htarget a c z * conj (Htarget a c (conj z)) = WeilZetaProved.probe (a * (z - c)) := by
  have hconj : conj (Htarget a c (conj z)) = Htarget a c z := by
    simp only [Htarget, map_mul, map_sub, map_div₀, map_neg, map_pow, Complex.conj_ofReal,
      Complex.conj_conj, ← Complex.exp_conj, map_ofNat]
  rw [hconj, WeilZetaProved.probe, Htarget]
  rw [show (a : ℂ) * (z - c) * cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2) *
      ((a : ℂ) * (z - c) * cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2)) =
      ((a : ℂ) * (z - c)) ^ 2 * (cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2) *
        cexp (-((a : ℂ) ^ 2 * (z - c) ^ 2) / 2)) by ring, ← Complex.exp_add]
  congr 2
  ring

#print axioms integrable_omega
#print axioms paperFT_gauss
#print axioms paperFT_gaussN
#print axioms Htarget_pair

end
end N.HBridge
