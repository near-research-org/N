import Places
import Zeta23.GammaFacts.Mu
import Zeta23.GammaFacts.StirlingVert
import Zeta23.ExplicitFormula.Bridge

/-! **123: space alone is positive on very short pole-free curves.**

For a pole-free `f` (C², compact support, `F(±i/2) = 0` where `F = paperFT f`) supported in
`[-L/2, L/2]` with `L` tiny, `∫ |F(r)|² · gammaBracket(r) dr ≥ 0`.

* `gammaBracket_gt`        : `gammaBracket r > -2π` for all `r` (monotonicity of Re ψ on the 1/4-line);
* `one_le_gammaBracket`    : `gammaBracket r ≥ 1` for `|r| ≥ 120` (Stirling);
* `plancherel_paperFT`     : `∫ |F|² = 2π ∫ |f|²` (Plancherel in the paper normalization);
* `norm_paperFT_le_of_poleFree` : the two vanishing moments make `|F(r)| ≤ (L/2)² (r² + (1/2+|r|)/2) ‖f‖₁`;
* `sq_integral_norm_le`    : `‖f‖₁² ≤ L ‖f‖₂²`;
* `space_alone_positive`, and through `N.Reflection.short_reach`, `reflection_positive_short`. -/

namespace N.ShortReach

open Complex MeasureTheory Set Zeta23 N.Chain
open scoped FourierTransform ComplexConjugate

noncomputable section

/-! ### The Gamma bracket -/

lemma gammaBracket_eq_mu (r : ℝ) : EF.gammaBracket r = 2 * Real.pi * Zeta23.mu r := by
  unfold EF.gammaBracket Zeta23.mu
  field_simp

/-- The Gamma bracket is bounded below by `-2π` (it is `2π μ(r) ≥ 2π μ(0) > -2π`). -/
theorem gammaBracket_gt (r : ℝ) : -(2 * Real.pi) < EF.gammaBracket r := by
  rw [gammaBracket_eq_mu]
  have h0 := MuFields.mu_zero_le r
  have h1 := MuFields.neg_one_lt_mu_zero
  nlinarith [Real.pi_pos]

/-- The Gamma bracket is at least `1` for `|r| ≥ 120`. -/
theorem one_le_gammaBracket {r : ℝ} (hr : 120 ≤ |r|) : 1 ≤ EF.gammaBracket r := by
  have ht : (60 : ℝ) ≤ |r / 2| := by rw [abs_div]; norm_num; linarith
  have hst := StirlingVert.re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := r / 2) (by linarith)
  have heq : EF.gammaBracket r =
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - Real.log Real.pi := by
    unfold EF.gammaBracket
    congr 3
    push_cast
    ring
  have hlog : 4 ≤ Real.log |r / 2| := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have he := Real.exp_one_lt_d9
    have : Real.exp 1 ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
    rw [h4]
    nlinarith
  have hpi : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have ht2 : 5 / (r / 2) ^ 2 ≤ 5 / 3600 := by
    have : (3600 : ℝ) ≤ (r / 2) ^ 2 := by rw [← sq_abs]; nlinarith
    gcongr
  rw [heq]
  have := (abs_le.mp hst).1
  linarith

/-! ### Plancherel in the paper normalization -/

/-- Plancherel for continuous integrable `f` with integrable Mathlib transform. -/
theorem plancherel_fun {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hF
  simp only [coe_innerSL_apply, RCLike.inner_apply, flip_innerₗ] at h1
  have e1 : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) f = 𝓕 f := rfl
  have e2 : VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) (𝓕 f) = 𝓕⁻ (𝓕 f) := by
    ext w; rfl
  rw [e1, e2, hc.fourierInv_fourier_eq hf hF] at h1
  apply Complex.ofRealLI.injective
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  simpa [← LinearIsometry.integral_comp_comm] using h1

/-- **Plancherel, paper normalization:** `∫ |paperFT f r|² dr = 2π ∫ |f|²`. -/
theorem plancherel_paperFT {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) :
    ∫ r : ℝ, ‖paperFT f r‖ ^ 2 = 2 * Real.pi * ∫ x, ‖f x‖ ^ 2 := by
  have hfun : (fun r : ℝ => ‖paperFT f r‖ ^ 2)
      = fun r => (fun ξ => ‖𝓕 f ξ‖ ^ 2) ((-(2 * Real.pi)⁻¹) * r) := by
    funext r
    rw [paperFT_ofReal_eq_fourier]
    congr 3
    field_simp
  have h := Measure.integral_comp_mul_left (fun ξ => ‖𝓕 f ξ‖ ^ 2) (-(2 * Real.pi)⁻¹)
  rw [hfun]
  rw [h, plancherel_fun hc hf hF, smul_eq_mul]
  congr 1
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]

/-! ### Short pole-free curves: the moment bound -/

lemma norm_cexp_I_mul_real (r u : ℝ) : ‖cexp (I * r * u)‖ = 1 := by
  rw [show I * (r : ℂ) * u = ((r * u : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- On the real line `|F(r)| ≤ ‖f‖₁`. -/
lemma norm_paperFT_real_le (f : ℝ → ℂ) (r : ℝ) : ‖paperFT f r‖ ≤ ∫ u, ‖f u‖ := by
  rw [paperFT_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1 with u
  rw [norm_mul, norm_cexp_I_mul_real, mul_one]

/-- `|F|²` is integrable when `f` and `𝓕 f` are. -/
lemma integrable_sq_paperFT {f : ℝ → ℂ} (hF : Integrable (𝓕 f)) :
    Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2) := by
  have hFi := EF.integrable_paperFT_ofReal hF
  refine (hFi.norm.const_mul (∫ u, ‖f u‖)).mono' (hFi.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (norm_paperFT_real_le f r) (norm_nonneg _)

/-- **The moment bound.** A pole-free `f` supported in `[-L/2, L/2]` has
`|F(r)| ≤ (L/2)² (r² + (1/2+|r|)/2) ‖f‖₁` whenever `|r| L/2 ≤ 1` and `L/2 ≤ 2`:
`F(r) = ∫ f(u) (e^{iru} − (1/2+ir) e^{u/2} − (1/2−ir) e^{−u/2}) du` and the bracket is a sum of
three second-order Taylor remainders. -/
theorem norm_paperFT_le_of_poleFree {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ}
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hL : L / 2 ≤ 2) {r : ℝ}
    (hr : |r| * (L / 2) ≤ 1) :
    ‖paperFT f r‖ ≤ (L / 2) ^ 2 * (r ^ 2 + (1 / 2 + |r|) / 2) * ∫ u, ‖f u‖ := by
  obtain ⟨hC2, hcs, hp1, hp2⟩ := hf
  have hc : Continuous f := hC2.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hcs
  have hint : ∀ c : ℂ, Integrable (fun u : ℝ => f u * cexp (c * u)) := fun c =>
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have h1 : ∫ u : ℝ, f u * cexp ((-(1 / 2) : ℂ) * u) = 0 := by
    rw [← hp1, paperFT_def]
    congr 1 with u
    congr 2
    rw [show I * (I / 2) = I * I / 2 by ring, I_mul_I]
    ring
  have h2 : ∫ u : ℝ, f u * cexp ((1 / 2 : ℂ) * u) = 0 := by
    rw [← hp2, paperFT_def]
    congr 1 with u
    congr 2
    rw [show I * (-I / 2) = -(I * I) / 2 by ring, I_mul_I]
    ring
  set A : ℂ := 1 / 2 + I * r with hA
  set B : ℂ := 1 / 2 - I * r with hB
  have key : paperFT f r = ∫ u : ℝ, f u * (cexp (I * r * u) - A * cexp ((1 / 2 : ℂ) * u)
      - B * cexp ((-(1 / 2) : ℂ) * u)) := by
    have hsplit : (fun u : ℝ => f u * (cexp (I * r * u) - A * cexp ((1 / 2 : ℂ) * u)
        - B * cexp ((-(1 / 2) : ℂ) * u))) = fun u => f u * cexp ((I * r) * u)
          - A * (f u * cexp ((1 / 2 : ℂ) * u)) - B * (f u * cexp ((-(1 / 2) : ℂ) * u)) := by
      funext u; ring
    rw [hsplit, integral_sub, integral_sub, integral_const_mul, integral_const_mul, h1, h2,
      paperFT_def]
    all_goals first
      | exact hint _
      | exact (hint _).const_mul _
      | exact (hint _).sub ((hint _).const_mul _)
      | simp
  have hAn : ‖A‖ ≤ 1 / 2 + |r| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hBn : ‖B‖ ≤ 1 / 2 + |r| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [key, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : f u = 0
  · simp only [hu, zero_mul, norm_zero]; positivity
  have hus : |u| ≤ L / 2 := abs_le.mpr (hfs (subset_tsupport f hu))
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  set z1 : ℂ := I * r * u
  set z2 : ℂ := (1 / 2 : ℂ) * u
  set z3 : ℂ := (-(1 / 2) : ℂ) * u
  have hbr : cexp z1 - A * cexp z2 - B * cexp z3 =
      (cexp z1 - 1 - z1) - A * (cexp z2 - 1 - z2) - B * (cexp z3 - 1 - z3) := by
    simp only [hA, hB, z1, z2, z3]; ring
  have hz1 : ‖z1‖ = |r| * |u| := by
    simp only [z1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz2 : ‖z2‖ = |u| / 2 := by
    simp only [z2, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
  have hz3 : ‖z3‖ = |u| / 2 := by
    simp only [z3, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hz1l : ‖z1‖ ≤ 1 := by rw [hz1]; nlinarith
  have hz2l : ‖z2‖ ≤ 1 := by rw [hz2]; linarith
  have hz3l : ‖z3‖ ≤ 1 := by rw [hz3]; linarith
  have e1 := Complex.norm_exp_sub_one_sub_id_le hz1l
  have e2 := Complex.norm_exp_sub_one_sub_id_le hz2l
  have e3 := Complex.norm_exp_sub_one_sub_id_le hz3l
  rw [hbr]
  calc ‖(cexp z1 - 1 - z1) - A * (cexp z2 - 1 - z2) - B * (cexp z3 - 1 - z3)‖
      ≤ ‖cexp z1 - 1 - z1‖ + ‖A‖ * ‖cexp z2 - 1 - z2‖ + ‖B‖ * ‖cexp z3 - 1 - z3‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul (B), add_le_add_iff_right]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ ‖z1‖ ^ 2 + (1 / 2 + |r|) * ‖z2‖ ^ 2 + (1 / 2 + |r|) * ‖z3‖ ^ 2 := by
        gcongr
    _ = |u| ^ 2 * (r ^ 2 + (1 / 2 + |r|) / 2) := by
        rw [hz1, hz2, hz3, ← sq_abs r]; ring
    _ ≤ (L / 2) ^ 2 * (r ^ 2 + (1 / 2 + |r|) / 2) := by
        gcongr

/-- Cauchy–Schwarz on the support: `‖f‖₁² ≤ L ‖f‖₂²`. -/
theorem sq_integral_norm_le {f : ℝ → ℂ} (hc : Continuous f) {L : ℝ} (hL : 0 < L)
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) :
    (∫ u, ‖f u‖) ^ 2 ≤ L * ∫ u, ‖f u‖ ^ 2 := by
  set S := Icc (-(L / 2)) (L / 2)
  have hoff : ∀ u, u ∉ S → f u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun h => hu (hfs h))
  have ha : ∫ u in S, ‖f u‖ = ∫ u, ‖f u‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hoff u hu])
  have hb : ∫ u in S, ‖f u‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [hoff u hu])
  set a := ∫ u, ‖f u‖
  set b := ∫ u, ‖f u‖ ^ 2
  have hvol : volume.real S = L := by
    simp only [S, Real.volume_real_Icc]; rw [max_eq_left (by linarith)]; ring
  set t := a / L
  have i1 : IntegrableOn (fun u => ‖f u‖ ^ 2) S := (hc.norm.pow 2).integrableOn_Icc
  have i2 : IntegrableOn (fun u => 2 * t * ‖f u‖) S := (continuous_const.mul hc.norm).integrableOn_Icc
  have i3 : IntegrableOn (fun _ : ℝ => t ^ 2) S := continuous_const.integrableOn_Icc
  have h0 : 0 ≤ ∫ u in S, (‖f u‖ - t) ^ 2 := setIntegral_nonneg measurableSet_Icc (fun u _ => sq_nonneg _)
  have hexp : (fun u => (‖f u‖ - t) ^ 2) = fun u => ‖f u‖ ^ 2 - 2 * t * ‖f u‖ + t ^ 2 := by
    funext u; ring
  have i12 : IntegrableOn (fun u => ‖f u‖ ^ 2 - 2 * t * ‖f u‖) S := i1.sub i2
  rw [hexp, integral_add i12 i3, integral_sub i1 i2] at h0
  rw [integral_const_mul, setIntegral_const, ha, hb, hvol, smul_eq_mul] at h0
  have hL0 : L ≠ 0 := hL.ne'
  have : b - 2 * t * a + L * t ^ 2 = b - a ^ 2 / L := by simp only [t]; field_simp; ring
  rw [this, sub_nonneg, div_le_iff₀ hL] at h0
  linarith

/-! ### Assembly -/

/-- The constant `K = 120² + (1/2 + 120)/2` bounding `r² + (1/2+|r|)/2` on `|r| ≤ 120`. -/
def K0 : ℝ := 120 ^ 2 + (1 / 2 + 120) / 2

/-- The reach: `L₀ = 1 / (120 K²)`. -/
def L0 : ℝ := 1 / (120 * K0 ^ 2)

lemma K0_ge_one : 1 ≤ K0 := by norm_num [K0]

lemma L0_pos : 0 < L0 := by unfold L0; have := K0_ge_one; positivity

lemma L0_le : L0 ≤ 1 / 120 := by
  unfold L0
  have h := K0_ge_one
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma L0_mul_K0 : L0 * K0 ^ 2 = 1 / 120 := by
  unfold L0; have := K0_ge_one; field_simp

/-- **Space alone is positive at very short reach.** -/
theorem space_alone_positive : ∃ L₀ > 0, ∀ f : ℝ → ℂ, N.Chain.PoleFree f → ∀ L, 0 < L → L ≤ L₀ →
    tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) →
    0 ≤ ∫ r : ℝ, ‖Zeta23.paperFT f r‖ ^ 2 * Zeta23.EF.gammaBracket r := by
  refine ⟨L0, L0_pos, fun f hf L hL hLL hfs => ?_⟩
  set G : ℝ → ℝ := fun r => ‖paperFT f r‖ ^ 2 with hGdef
  by_cases hint : Integrable (fun r => G r * EF.gammaBracket r)
  swap
  · simp only [hGdef] at hint; rw [integral_undef hint]
  have hc : Continuous f := hf.1.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hf.2.1
  have hF : Integrable (𝓕 f) := EF.integrable_fourier_of_contDiff_two hf.1 hf.2.1
  have hG : Integrable G := integrable_sq_paperFT hF
  set a := ∫ u, ‖f u‖ with ha
  set b := ∫ u, ‖f u‖ ^ 2 with hb
  have ha0 : 0 ≤ a := integral_nonneg fun u => norm_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun u => by positivity
  have hPl : ∫ r, G r = 2 * Real.pi * b := plancherel_paperFT hc hfi hF
  have hCS : a ^ 2 ≤ L * b := sq_integral_norm_le hc hL hfs
  have hL120 : L ≤ 1 / 120 := hLL.trans L0_le
  set M : ℝ := (L / 2) ^ 4 * K0 ^ 2 * (L * b) with hM
  have hpt : ∀ r ∈ Ioo (-120 : ℝ) 120, G r ≤ M := by
    intro r hr
    have hr' : |r| < 120 := abs_lt.mpr hr
    have hr0 : 0 ≤ |r| := abs_nonneg r
    have hrL : |r| * (L / 2) ≤ 1 := by nlinarith
    have hbd := norm_paperFT_le_of_poleFree hf hfs (by linarith) hrL
    have hK : r ^ 2 + (1 / 2 + |r|) / 2 ≤ K0 := by
      have : r ^ 2 ≤ 120 ^ 2 := by rw [← sq_abs]; nlinarith
      unfold K0; linarith
    have hbd' : ‖paperFT f r‖ ≤ (L / 2) ^ 2 * K0 * a := by
      refine hbd.trans ?_
      gcongr
    have hsq : G r ≤ ((L / 2) ^ 2 * K0 * a) ^ 2 := by
      simp only [hGdef]; gcongr
    refine hsq.trans ?_
    rw [hM, show ((L / 2) ^ 2 * K0 * a) ^ 2 = (L / 2) ^ 4 * K0 ^ 2 * a ^ 2 by ring]
    gcongr
  have hlow : ∫ r in Ioo (-120 : ℝ) 120, G r ≤ 240 * M := by
    have := setIntegral_mono_on hG.integrableOn
      (integrableOn_const (C := M) (by simp)) measurableSet_Ioo hpt
    rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at this
    norm_num at this
    linarith
  have hGi : Integrable (fun r => (1 + 2 * Real.pi) * (Ioo (-120 : ℝ) 120).indicator G r) :=
    (hG.indicator measurableSet_Ioo).const_mul _
  have hmono : ∫ r, (G r - (1 + 2 * Real.pi) * (Ioo (-120 : ℝ) 120).indicator G r)
      ≤ ∫ r, G r * EF.gammaBracket r := by
    refine integral_mono (hG.sub hGi) hint (fun r => ?_)
    have hG0 : 0 ≤ G r := by simp only [hGdef]; positivity
    by_cases hr : r ∈ Ioo (-120 : ℝ) 120
    · simp only [indicator_of_mem hr]
      have := gammaBracket_gt r
      nlinarith
    · simp only [indicator_of_notMem hr, mul_zero, sub_zero]
      have hr' : 120 ≤ |r| := by
        by_contra h
        exact hr (abs_lt.mp (not_le.mp h))
      have := one_le_gammaBracket hr'
      nlinarith
  rw [integral_sub hG hGi, integral_const_mul, integral_indicator measurableSet_Ioo, hPl] at hmono
  have hL4 : L ^ 4 ≤ 1 := pow_le_one₀ hL.le (by linarith)
  have hLK : L * K0 ^ 2 ≤ 1 / 120 := by
    rw [← L0_mul_K0]; exact mul_le_mul_of_nonneg_right hLL (by positivity)
  have hfin : (1 + 2 * Real.pi) * (240 * M) ≤ 2 * Real.pi * b := by
    calc (1 + 2 * Real.pi) * (240 * M)
        = (1 + 2 * Real.pi) * 15 * L ^ 4 * (L * K0 ^ 2) * b := by rw [hM]; ring
      _ ≤ (1 + 2 * Real.pi) * 15 * 1 * (1 / 120) * b := by
          have : 0 ≤ 1 + 2 * Real.pi := by positivity
          gcongr
      _ ≤ 2 * Real.pi * b := by
          refine mul_le_mul_of_nonneg_right ?_ hb0
          linarith [Real.pi_gt_three]
  have : (1 + 2 * Real.pi) * ∫ r in Ioo (-120 : ℝ) 120, G r ≤ (1 + 2 * Real.pi) * (240 * M) :=
    mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

/-- **Reflection positivity at very short reach**: through `N.Reflection.short_reach`, every
pole-free curve reaching at most `L₀/2` from home, paired with its mirror, has non-negative
universe weight. -/
theorem reflection_positive_short : ∃ L₀ > 0, ∀ f : ℝ → ℂ, N.Chain.PoleFree f → ∀ L, 0 < L →
    L ≤ L₀ → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) →
    0 ≤ (N.Reflection.universeWeight (N.Reflection.pairWithMirror f f)).re := by
  obtain ⟨L₀, hL₀, h⟩ := space_alone_positive
  refine ⟨min L₀ (1 / 2), lt_min hL₀ (by norm_num), fun f hf L hL hLL hfs => ?_⟩
  have hlog : L < Real.log 2 := by
    have := Real.log_two_gt_d9
    have : L ≤ 1 / 2 := hLL.trans (min_le_right _ _)
    linarith
  exact (N.Reflection.short_reach hf hlog hfs).mpr
    (h f hf L hL (hLL.trans (min_le_left _ _)) hfs)

end

#print axioms gammaBracket_gt
#print axioms one_le_gammaBracket
#print axioms plancherel_paperFT
#print axioms norm_paperFT_le_of_poleFree
#print axioms sq_integral_norm_le
#print axioms space_alone_positive
#print axioms reflection_positive_short

end N.ShortReach
