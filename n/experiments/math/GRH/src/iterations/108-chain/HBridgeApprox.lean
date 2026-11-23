import HBridgeGauss
import Mathlib.Analysis.Normed.Group.Tannery

/-! **The bridge: pole-free Weil positivity gives the Gaussian zero sums (108, hbridge step 4).**

For `a > 0` and real `c`, put `s = n + 1` and
* `F_n(u) = χ(u/s) · gaussN a c u` (smooth truncation of the Gaussian target),
* `P_n = F_n - h_{F_n}(i/2) · e^{-s/2} ψ₊(· + s) - h_{F_n}(-i/2) · e^{-s/2} ψ₋(· - s)`,
where `ψ₊, ψ₋` are fixed compactly supported smooth functions with `h_{ψ₊}(±i/2) = (1, 0)` and
`h_{ψ₋}(±i/2) = (0, 1)`. Each `P_n` is `C²`, compactly supported, and has `h(±i/2) = 0` (it is
pole-free). On the strip `|Im z| < 1/2`, which contains every `γ_ρ`, the transforms
`h_{P_n}(z)` are bounded by `K / (1 + |Re z|)` uniformly in `n`, and converge to
`a (z - c) e^{-a²(z-c)²/2}`; the translated correctors die because `e^{-s(1/2 ∓ Im z)} → 0`.
Dominated convergence over the zeros (majorant `order ρ / (1 + (Im ρ)²)`) gives
`W(P_n, P_n) → zeroSide a c`, so positivity passes to the limit. -/

namespace N.HBridge

open Complex Zeta23 Filter MeasureTheory Kadiri
open scoped ComplexConjugate Topology

noncomputable section

/-! ### Dominated convergence over the zeros -/

/-- If the transforms are bounded by `K/(1 + |Re z|)` on the strip and converge pointwise there,
Weil's form converges to the zero sum of the limit. -/
theorem W_tendsto {P : ℕ → ℝ → ℂ} {H : ℂ → ℂ} {K : ℝ}
    (hbound : ∀ n (z : ℂ), |z.im| < 1 / 2 → ‖paperFT (P n) z‖ * (1 + |z.re|) ≤ K)
    (hconv : ∀ z : ℂ, |z.im| < 1 / 2 → Tendsto (fun n => paperFT (P n) z) atTop (𝓝 (H z))) :
    Tendsto (fun n => zetaZeroConfig.W (P n) (P n)) atTop
      (𝓝 (∑' ρ : NontrivialZeros, (H (gammaOf ρ) * conj (H (conj (gammaOf ρ)))) *
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ))) := by
  simp_rw [W_eq_sum]
  have hconjim : ∀ ρ : NontrivialZeros, |(conj (gammaOf (ρ : ℂ))).im| < 1 / 2 := by
    intro ρ; rw [Complex.conj_im, abs_neg]; exact abs_im_gammaOf_lt ρ
  refine tendsto_tsum_of_dominated_convergence (summable_order_div.mul_left (K ^ 2))
    (fun ρ => ?_) (Eventually.of_forall fun n ρ => ?_)
  · have h1 := hconv _ (abs_im_gammaOf_lt ρ)
    have h2 := hconv _ (hconjim ρ)
    exact (h1.mul ((Complex.continuous_conj.tendsto _).comp h2)).mul_const _
  · have e1 := hbound n _ (abs_im_gammaOf_lt ρ)
    have e2 := hbound n _ (hconjim ρ)
    rw [Complex.conj_re] at e2
    have hx : (gammaOf (ρ : ℂ)).re = (ρ : ℂ).im := gammaOf_re _
    rw [hx] at e1 e2
    have hord : (0 : ℝ) ≤ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
      exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_intCast, abs_of_nonneg hord]
    set A := ‖paperFT (P n) (gammaOf (ρ : ℂ))‖
    set B := ‖paperFT (P n) (conj (gammaOf (ρ : ℂ)))‖
    set x := (ρ : ℂ).im
    have hA : 0 ≤ A := norm_nonneg _
    have hB : 0 ≤ B := norm_nonneg _
    have hK : 0 ≤ K := le_trans (by positivity) e1
    have hprod : (A * (1 + |x|)) * (B * (1 + |x|)) ≤ K * K :=
      mul_le_mul e1 e2 (by positivity) hK
    have hsq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    have key : A * B ≤ K ^ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hA hB]
    calc A * B * ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ)
        ≤ K ^ 2 * (1 + x ^ 2)⁻¹ * ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_right key hord
      _ = K ^ 2 * (((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * (1 + x ^ 2)⁻¹) := by ring

/-! ### The truncated Gaussians -/

def sN (n : ℕ) : ℝ := n + 1

lemma sN_pos (n : ℕ) : 0 < sN n := by unfold sN; positivity

lemma one_le_sN (n : ℕ) : 1 ≤ sN n := by unfold sN; have := n.cast_nonneg (α := ℝ); linarith

def chiN (n : ℕ) (u : ℝ) : ℂ := ((bump (u / sN n) : ℝ) : ℂ)

def Ftr (a c : ℝ) (n : ℕ) (u : ℝ) : ℂ := chiN n u * gaussN a c u

lemma contDiff_gaussN (a c : ℝ) : ContDiff ℝ ⊤ (gaussN a c) :=
  contDiff_const.mul (contDiff_gauss a c)

lemma contDiff_Ftr (a c : ℝ) (n : ℕ) : ContDiff ℝ 2 (Ftr a c n) := by
  have h1 : ContDiff ℝ 2 (chiN n) := bump_contDiff.comp (contDiff_id.div_const _)
  exact h1.mul ((contDiff_gaussN a c).of_le le_top)

lemma hasCompactSupport_chiN (n : ℕ) : HasCompactSupport (chiN n) := by
  have := bump_hasCompactSupport.comp_smul (inv_ne_zero (sN_pos n).ne')
  convert this using 1
  funext u
  simp [chiN, smul_eq_mul, div_eq_inv_mul]

lemma hasCompactSupport_Ftr (a c : ℝ) (n : ℕ) : HasCompactSupport (Ftr a c n) :=
  (hasCompactSupport_chiN n).mul_right

lemma norm_chiN_le (n : ℕ) (u : ℝ) : ‖chiN n u‖ ≤ 1 := by
  rw [chiN, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
  exact bump.le_one

lemma exists_deriv_bump_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖deriv (fun x : ℝ => bump x) y‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((bump.contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
    bump.hasCompactSupport.deriv
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

lemma hasDerivAt_Ftr (a c : ℝ) (n : ℕ) (u : ℝ) :
    HasDerivAt (Ftr a c n)
      ((((deriv (fun x : ℝ => bump x) (u / sN n)) * (1 / sN n) : ℝ) : ℂ) * gaussN a c u +
        chiN n u * (kappa a * gaussD a c u)) u := by
  have hb : HasDerivAt (fun x : ℝ => bump x) (deriv (fun x : ℝ => bump x) (u / sN n)) (u / sN n) :=
    ((bump.contDiff (n := 1)).differentiable (by norm_num) (u / sN n)).hasDerivAt
  have hc := (hb.comp u ((hasDerivAt_id u).div_const (sN n))).ofReal_comp
  have hg := (hasDerivAt_gauss a c u).const_mul (kappa a)
  have := hc.mul hg
  convert this using 1
  · funext y; simp [Ftr, chiN, gaussN, div_eq_mul_inv]
  · simp [gaussN, chiN]

/-- The truncations have uniformly bounded weighted norm. -/
theorem wnorm_Ftr_le {a : ℝ} (ha : 0 < a) (c : ℝ) : ∃ K : ℝ, ∀ n, wnorm (Ftr a c n) ≤ K := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bump_bound
  set Kc := ‖kappa a‖ * ((1 + M) + (1 + 2 * beta a + |c|))
  refine ⟨Kc * ∫ u, omega (beta a) u, fun n => ?_⟩
  rw [wnorm, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun u => by positivity)
    ((integrable_omega (beta_pos ha)).const_mul _) (Eventually.of_forall fun u => ?_)
  simp only
  rw [(hasDerivAt_Ftr a c n u).deriv]
  have hs1 : 1 / sN n ≤ 1 := by rw [div_le_one (sN_pos n)]; exact one_le_sN n
  have hs0 : 0 ≤ 1 / sN n := by have := sN_pos n; positivity
  have hd : ‖(((deriv (fun x : ℝ => bump x) (u / sN n)) * (1 / sN n) : ℝ) : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, norm_mul, Real.norm_eq_abs (1 / sN n), abs_of_nonneg hs0]
    calc ‖deriv (fun x : ℝ => bump x) (u / sN n)‖ * (1 / sN n) ≤ M * 1 :=
          mul_le_mul (hM _) hs1 hs0 hM0
      _ = M := mul_one M
  have hχ := norm_chiN_le n u
  have hG := norm_gauss_mul_le a c u
  have hGD := norm_gaussD_mul_le a c u
  have hk : 0 ≤ ‖kappa a‖ := norm_nonneg _
  have hgn : ‖gaussN a c u‖ = ‖kappa a‖ * ‖gauss a c u‖ := by rw [gaussN, norm_mul]
  have hF : ‖Ftr a c n u‖ ≤ ‖gaussN a c u‖ := by
    rw [Ftr, norm_mul]
    calc ‖chiN n u‖ * ‖gaussN a c u‖ ≤ 1 * ‖gaussN a c u‖ := by gcongr
      _ = _ := one_mul _
  have hD : ‖(((deriv (fun x : ℝ => bump x) (u / sN n)) * (1 / sN n) : ℝ) : ℂ) * gaussN a c u +
      chiN n u * (kappa a * gaussD a c u)‖ ≤ M * ‖gaussN a c u‖ + ‖kappa a‖ * ‖gaussD a c u‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) ?_
    calc ‖chiN n u‖ * (‖kappa a‖ * ‖gaussD a c u‖) ≤ 1 * (‖kappa a‖ * ‖gaussD a c u‖) := by
          gcongr
      _ = _ := one_mul _
  have he := Real.exp_pos (|u| / 2)
  have hom := omega_nonneg (beta a) u
  calc (‖Ftr a c n u‖ + ‖(((deriv (fun x : ℝ => bump x) (u / sN n)) * (1 / sN n) : ℝ) : ℂ) *
        gaussN a c u + chiN n u * (kappa a * gaussD a c u)‖) * Real.exp (|u| / 2)
      ≤ (‖gaussN a c u‖ + (M * ‖gaussN a c u‖ + ‖kappa a‖ * ‖gaussD a c u‖)) *
          Real.exp (|u| / 2) := by gcongr
    _ = ‖kappa a‖ * ((1 + M) * (‖gauss a c u‖ * Real.exp (|u| / 2)) +
          ‖gaussD a c u‖ * Real.exp (|u| / 2)) := by rw [hgn]; ring
    _ ≤ ‖kappa a‖ * ((1 + M) * omega (beta a) u + (1 + 2 * beta a + |c|) * omega (beta a) u) := by
        gcongr
    _ = Kc * omega (beta a) u := by ring

/-- Pointwise convergence of the truncated transforms to the Gaussian target on the strip. -/
theorem tendsto_paperFT_Ftr {a : ℝ} (ha : 0 < a) (c : ℝ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    Tendsto (fun n => paperFT (Ftr a c n) z) atTop (𝓝 (Htarget a c z)) := by
  rw [← paperFT_gaussN ha c hz]
  simp only [paperFT_def]
  refine tendsto_integral_of_dominated_convergence (fun u => ‖kappa a‖ * omega (beta a) u)
    (fun n => ?_) ((integrable_omega (beta_pos ha)).const_mul _) (fun n => ?_) ?_
  · exact (((contDiff_Ftr a c n).continuous.mul (by fun_prop))).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Ftr, norm_mul, gaussN, norm_mul]
    have hχ := norm_chiN_le n u
    have hG := norm_gauss_mul_le a c u
    have hc := norm_cexp_le_weight hz u
    calc ‖chiN n u‖ * (‖kappa a‖ * ‖gauss a c u‖) * ‖cexp (I * z * u)‖
        ≤ 1 * (‖kappa a‖ * ‖gauss a c u‖) * Real.exp (|u| / 2) := by gcongr
      _ = ‖kappa a‖ * (‖gauss a c u‖ * Real.exp (|u| / 2)) := by ring
      _ ≤ ‖kappa a‖ * omega (beta a) u := by gcongr
  · refine Eventually.of_forall fun u => ?_
    have hdiv : Tendsto (fun n : ℕ => u / sN n) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u
      rw [mul_zero] at this
      convert this using 2 with n
      simp [sN, div_eq_mul_inv]
    have hχ : Tendsto (fun n => chiN n u) atTop (𝓝 1) := by
      have h0 : bump (0 : ℝ) = 1 := bump.one_of_mem_closedBall (by simp [bump])
      have := (continuous_ofReal.comp bump.continuous).tendsto 0 |>.comp hdiv
      simpa [chiN, Function.comp_def, h0] using this
    have := (hχ.mul_const (gaussN a c u)).mul_const (cexp (I * z * u))
    simpa [Ftr] using this

/-! ### Pole correctors -/

def psiP : ℝ → ℂ := Classical.choose (exists_poleValues 1 0)
def psiM : ℝ → ℂ := Classical.choose (exists_poleValues 0 1)

lemma psiP_spec : ContDiff ℝ 2 psiP ∧ HasCompactSupport psiP ∧
    paperFT psiP (I / 2) = 1 ∧ paperFT psiP (-I / 2) = 0 :=
  Classical.choose_spec (exists_poleValues 1 0)

lemma psiM_spec : ContDiff ℝ 2 psiM ∧ HasCompactSupport psiM ∧
    paperFT psiM (I / 2) = 0 ∧ paperFT psiM (-I / 2) = 1 :=
  Classical.choose_spec (exists_poleValues 0 1)

def phiP (n : ℕ) (u : ℝ) : ℂ := (Real.exp (-sN n / 2) : ℂ) * psiP (u + sN n)
def phiM (n : ℕ) (u : ℝ) : ℂ := (Real.exp (-sN n / 2) : ℂ) * psiM (u + -sN n)

/-- The factor in front of `h_{ψ₊}`. -/
def eP (n : ℕ) (z : ℂ) : ℂ := (Real.exp (-sN n / 2) : ℂ) * cexp (-(I * z * ((sN n : ℝ) : ℂ)))
/-- The factor in front of `h_{ψ₋}`. -/
def eM (n : ℕ) (z : ℂ) : ℂ := (Real.exp (-sN n / 2) : ℂ) * cexp (-(I * z * ((-sN n : ℝ) : ℂ)))

lemma paperFT_phiP (n : ℕ) (z : ℂ) : paperFT (phiP n) z = eP n z * paperFT psiP z := by
  unfold phiP eP
  rw [paperFT_const_mul, paperFT_comp_add]; ring

lemma paperFT_phiM (n : ℕ) (z : ℂ) : paperFT (phiM n) z = eM n z * paperFT psiM z := by
  unfold phiM eM
  rw [paperFT_const_mul, paperFT_comp_add]; ring

lemma norm_eP (n : ℕ) (z : ℂ) : ‖eP n z‖ = Real.exp (-(sN n * (1 / 2 - z.im))) := by
  rw [eP, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma norm_eM (n : ℕ) (z : ℂ) : ‖eM n z‖ = Real.exp (-(sN n * (1 / 2 + z.im))) := by
  rw [eM, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma eP_half (n : ℕ) : eP n (I / 2) = 1 := by
  rw [eP, Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_one_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma eM_neg_half (n : ℕ) : eM n (-I / 2) = 1 := by
  rw [eM, Complex.ofReal_exp, ← Complex.exp_add, Complex.exp_eq_one_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma norm_eP_le (n : ℕ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) : ‖eP n z‖ ≤ 1 := by
  rw [norm_eP, Real.exp_le_one_iff, neg_nonpos]
  have := (abs_le.mp hz).2
  exact mul_nonneg (sN_pos n).le (by linarith)

lemma norm_eM_le (n : ℕ) {z : ℂ} (hz : |z.im| ≤ 1 / 2) : ‖eM n z‖ ≤ 1 := by
  rw [norm_eM, Real.exp_le_one_iff, neg_nonpos]
  have := (abs_le.mp hz).1
  exact mul_nonneg (sN_pos n).le (by linarith)

lemma tendsto_exp_sN {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => Real.exp (-(sN n * δ))) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  rw [tendsto_neg_atBot_iff]
  apply Tendsto.atTop_mul_const hδ
  unfold sN
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma tendsto_eP {z : ℂ} (hz : |z.im| < 1 / 2) : Tendsto (fun n => eP n z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_eP]
  exact tendsto_exp_sN (by linarith [(abs_lt.mp hz).2])

lemma tendsto_eM {z : ℂ} (hz : |z.im| < 1 / 2) : Tendsto (fun n => eM n z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_eM]
  exact tendsto_exp_sN (by linarith [(abs_lt.mp hz).1])

lemma contDiff_phiP (n : ℕ) : ContDiff ℝ 2 (phiP n) :=
  contDiff_const.mul (psiP_spec.1.comp (contDiff_id.add contDiff_const))

lemma contDiff_phiM (n : ℕ) : ContDiff ℝ 2 (phiM n) :=
  contDiff_const.mul (psiM_spec.1.comp (contDiff_id.add contDiff_const))

lemma hasCompactSupport_phiP (n : ℕ) : HasCompactSupport (phiP n) :=
  (psiP_spec.2.1.comp_homeomorph (Homeomorph.addRight (sN n))).mul_left

lemma hasCompactSupport_phiM (n : ℕ) : HasCompactSupport (phiM n) :=
  (psiM_spec.2.1.comp_homeomorph (Homeomorph.addRight (-sN n))).mul_left

/-! ### The pole-free approximants -/

def alphaN (a c : ℝ) (n : ℕ) : ℂ := paperFT (Ftr a c n) (I / 2)
def betaN (a c : ℝ) (n : ℕ) : ℂ := paperFT (Ftr a c n) (-I / 2)

def Papprox (a c : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  Ftr a c n u - alphaN a c n * phiP n u - betaN a c n * phiM n u

theorem paperFT_comb3 {F p q : ℝ → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (hp : Continuous p) (hpc : HasCompactSupport p) (hq : Continuous q) (hqc : HasCompactSupport q)
    (x y z : ℂ) :
    paperFT (fun u => F u - x * p u - y * q u) z = paperFT F z - x * paperFT p z - y * paperFT q z := by
  have iF : Integrable (fun u : ℝ => F u * cexp (I * z * u)) :=
    (hF.mul (by fun_prop)).integrable_of_hasCompactSupport hFc.mul_right
  have ip : Integrable (fun u : ℝ => p u * cexp (I * z * u)) :=
    (hp.mul (by fun_prop)).integrable_of_hasCompactSupport hpc.mul_right
  have iq : Integrable (fun u : ℝ => q u * cexp (I * z * u)) :=
    (hq.mul (by fun_prop)).integrable_of_hasCompactSupport hqc.mul_right
  simp only [paperFT_def]
  calc ∫ u : ℝ, (F u - x * p u - y * q u) * cexp (I * z * u)
      = ∫ u : ℝ, ((F u * cexp (I * z * u) - x * (p u * cexp (I * z * u))) -
          y * (q u * cexp (I * z * u))) := by congr 1; funext u; ring
    _ = (∫ u : ℝ, (F u * cexp (I * z * u) - x * (p u * cexp (I * z * u)))) -
          ∫ u : ℝ, y * (q u * cexp (I * z * u)) :=
        integral_sub (iF.sub (ip.const_mul x)) (iq.const_mul y)
    _ = ((∫ u : ℝ, F u * cexp (I * z * u)) - ∫ u : ℝ, x * (p u * cexp (I * z * u))) -
          ∫ u : ℝ, y * (q u * cexp (I * z * u)) := by
        rw [integral_sub iF (ip.const_mul x)]
    _ = _ := by rw [integral_const_mul, integral_const_mul]

lemma paperFT_Papprox (a c : ℝ) (n : ℕ) (z : ℂ) :
    paperFT (Papprox a c n) z = paperFT (Ftr a c n) z -
      alphaN a c n * (eP n z * paperFT psiP z) - betaN a c n * (eM n z * paperFT psiM z) := by
  unfold Papprox
  rw [paperFT_comb3 (contDiff_Ftr a c n).continuous (hasCompactSupport_Ftr a c n)
    (contDiff_phiP n).continuous (hasCompactSupport_phiP n)
    (contDiff_phiM n).continuous (hasCompactSupport_phiM n), paperFT_phiP, paperFT_phiM]

theorem Papprox_poleFree (a c : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (Papprox a c n) ∧ HasCompactSupport (Papprox a c n) ∧
      paperFT (Papprox a c n) (I / 2) = 0 ∧ paperFT (Papprox a c n) (-I / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((contDiff_Ftr a c n).sub (contDiff_const.mul (contDiff_phiP n))).sub
      (contDiff_const.mul (contDiff_phiM n))
  · exact ((hasCompactSupport_Ftr a c n).sub (hasCompactSupport_phiP n).mul_left).sub
      (hasCompactSupport_phiM n).mul_left
  · rw [paperFT_Papprox, eP_half, psiP_spec.2.2.1, psiM_spec.2.2.1, alphaN]; ring
  · rw [paperFT_Papprox, eM_neg_half, psiP_spec.2.2.2, psiM_spec.2.2.2, betaN]; ring

theorem Papprox_bound {a : ℝ} (ha : 0 < a) (c : ℝ) : ∃ K : ℝ, ∀ n (z : ℂ), |z.im| < 1 / 2 →
    ‖paperFT (Papprox a c n) z‖ * (1 + |z.re|) ≤ K := by
  obtain ⟨K0, hK0⟩ := wnorm_Ftr_le ha c
  set wP := wnorm psiP
  set wM := wnorm psiM
  refine ⟨K0 + K0 * wP + K0 * wM, fun n z hz => ?_⟩
  have hz' : |z.im| ≤ 1 / 2 := hz.le
  have hF := (norm_paperFT_mul_le_wnorm ((contDiff_Ftr a c n).of_le (by norm_num))
    (hasCompactSupport_Ftr a c n) hz').trans (hK0 n)
  have hP := norm_paperFT_mul_le_wnorm (psiP_spec.1.of_le (by norm_num)) psiP_spec.2.1 hz'
  have hM := norm_paperFT_mul_le_wnorm (psiM_spec.1.of_le (by norm_num)) psiM_spec.2.1 hz'
  have hhalf : ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 / 2 → ‖paperFT (Ftr a c n) w‖ ≤ K0 := by
    intro w hre hw
    have := (norm_paperFT_mul_le_wnorm ((contDiff_Ftr a c n).of_le (by norm_num))
      (hasCompactSupport_Ftr a c n) hw).trans (hK0 n)
    rwa [hre, abs_zero, add_zero, mul_one] at this
  have hα : ‖alphaN a c n‖ ≤ K0 := hhalf _ (by simp) (by simp)
  have hβ : ‖betaN a c n‖ ≤ K0 := hhalf _ (by simp) (by simp; norm_num)
  have heP := norm_eP_le n hz'
  have heM := norm_eM_le n hz'
  have hr : 0 ≤ 1 + |z.re| := by positivity
  have hK0' : 0 ≤ K0 := (wnorm_nonneg _).trans (hK0 n)
  rw [paperFT_Papprox]
  calc ‖paperFT (Ftr a c n) z - alphaN a c n * (eP n z * paperFT psiP z) -
        betaN a c n * (eM n z * paperFT psiM z)‖ * (1 + |z.re|)
      ≤ (‖paperFT (Ftr a c n) z‖ + ‖alphaN a c n‖ * (‖eP n z‖ * ‖paperFT psiP z‖) +
          ‖betaN a c n‖ * (‖eM n z‖ * ‖paperFT psiM z‖)) * (1 + |z.re|) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (‖paperFT (Ftr a c n) z‖ + K0 * (1 * ‖paperFT psiP z‖) +
          K0 * (1 * ‖paperFT psiM z‖)) * (1 + |z.re|) := by gcongr
    _ = ‖paperFT (Ftr a c n) z‖ * (1 + |z.re|) + K0 * (‖paperFT psiP z‖ * (1 + |z.re|)) +
          K0 * (‖paperFT psiM z‖ * (1 + |z.re|)) := by ring
    _ ≤ K0 + K0 * wP + K0 * wM := by gcongr

theorem Papprox_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) {z : ℂ} (hz : |z.im| < 1 / 2) :
    Tendsto (fun n => paperFT (Papprox a c n) z) atTop (𝓝 (Htarget a c z)) := by
  obtain ⟨K0, hK0⟩ := wnorm_Ftr_le ha c
  have hK0' : 0 ≤ K0 := (wnorm_nonneg _).trans (hK0 0)
  have hhalf : ∀ n, ∀ w : ℂ, w.re = 0 → |w.im| ≤ 1 / 2 → ‖paperFT (Ftr a c n) w‖ ≤ K0 := by
    intro n w hre hw
    have := (norm_paperFT_mul_le_wnorm ((contDiff_Ftr a c n).of_le (by norm_num))
      (hasCompactSupport_Ftr a c n) hw).trans (hK0 n)
    rwa [hre, abs_zero, add_zero, mul_one] at this
  simp_rw [paperFT_Papprox]
  rw [show Htarget a c z = Htarget a c z - 0 - 0 by ring]
  refine ((tendsto_paperFT_Ftr ha c hz.le).sub ?_).sub ?_
  · have hl := ((tendsto_eP hz).norm.const_mul K0).mul_const ‖paperFT psiP z‖
    rw [norm_zero, mul_zero, zero_mul] at hl
    refine squeeze_zero_norm (fun n => ?_) hl
    rw [norm_mul, norm_mul, ← mul_assoc]
    gcongr
    exact hhalf n _ (by simp) (by simp)
  · have hl := ((tendsto_eM hz).norm.const_mul K0).mul_const ‖paperFT psiM z‖
    rw [norm_zero, mul_zero, zero_mul] at hl
    refine squeeze_zero_norm (fun n => ?_) hl
    rw [norm_mul, norm_mul, ← mul_assoc]
    gcongr
    exact hhalf n _ (by simp) (by simp; norm_num)

/-! ### The bridge -/

/-- The Gaussian zero sum is the zero sum of the target transform. -/
theorem zeroSide_eq_target (a c : ℝ) :
    WeilZetaProved.zeroSide a c = ∑' ρ : NontrivialZeros,
      (Htarget a c (gammaOf ρ) * conj (Htarget a c (conj (gammaOf ρ)))) *
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ) := by
  unfold WeilZetaProved.zeroSide riemannZeta.zeroes_sum
  congr 1
  funext ρ
  rw [Htarget_pair, gammaOf_eq_freq]

/-- Weil's form of the pole-free approximants converges to the Gaussian zero sum. -/
theorem W_Papprox_tendsto {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun n => zetaZeroConfig.W (Papprox a c n) (Papprox a c n)) atTop
      (𝓝 (WeilZetaProved.zeroSide a c)) := by
  obtain ⟨K, hK⟩ := Papprox_bound ha c
  rw [zeroSide_eq_target]
  exact W_tendsto hK (fun z hz => Papprox_tendsto ha c hz)

/-- **hbridge.** Positivity of Weil's form on compactly supported `C²` test functions whose
transform vanishes at `±i/2` implies positivity of every Gaussian zero sum. -/
theorem hbridge
    (h : ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f → paperFT f (I / 2) = 0 →
      paperFT f (-I / 2) = 0 → 0 ≤ (zetaZeroConfig.W f f).re)
    (a c : ℝ) (ha : 0 < a) : 0 ≤ (WeilZetaProved.zeroSide a c).re := by
  have hlim := (Complex.continuous_re.tendsto _).comp (W_Papprox_tendsto ha c)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := Papprox_poleFree a c n
  exact h _ h1 h2 h3 h4

#print axioms W_tendsto
#print axioms wnorm_Ftr_le
#print axioms tendsto_paperFT_Ftr
#print axioms Papprox_poleFree
#print axioms Papprox_bound
#print axioms Papprox_tendsto
#print axioms W_Papprox_tendsto
#print axioms hbridge

end
end N.HBridge
