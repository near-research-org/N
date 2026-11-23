import ThetaSmoothedPerron
import PrimeNumberTheoremAnd.Erdos970.ResidueCalcOnRectangles
import PrimeNumberTheoremAnd.Erdos970.SmoothExistence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# G2: shifting the smoothed Perron integral from `Re s = σ ∈ (1, 2]` to `Re s = σ₁ ∈ (θ, 1]`

* `perronIntegrand ν ε X s = zetaInv s · 𝓜(Smooth1 ν ε)(s) · X^s`, holomorphic on `Re s > θ`.
* `norm_perronIntegrand_le` : on `σ₁ ≤ Re s ≤ 2`, `‖f s‖ ≤ K (3 + |Im s|)^(1/2) / ‖s‖²`
  (`zetaInv_subpower` with exponent `1/2`, PNT+ `MellinOfSmooth1b`).
* `integrable_perronIntegrand` : integrable on every vertical line `σ₁ ≤ σ₀ ≤ 2`.
* `perron_shift` : `∫ f(σ + it) dt = ∫ f(σ₁ + it) dt` (rectangle theorem + horizontal edges → 0;
  the limit argument is PNT+'s `RectangleIntegral_tendsTo_VerticalIntegral` /
  `verticalIntegral_eq_verticalIntegral`, restated here on the prebuilt `Erdos970` definitions).
* `mertens_near_shifted_integral` : G1 + unsmoothing + G2.
* `smooth_witness` : an actual `ν` (PNT+ `Erdos970.SmoothExistence`).
-/

open Complex MeasureTheory Set Filter Real
open NoPriors (M)
open scoped Interval Topology

local notation "𝓜" => mellin

namespace Littlewood

/-- The smoothed Perron integrand. -/
noncomputable def perronIntegrand (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  zetaInv s * 𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s * (X : ℂ) ^ s

theorem differentiableOn_perronIntegrand {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) :
    DifferentiableOn ℂ (perronIntegrand ν ε X) {s : ℂ | θ < s.re} := by
  intro s hs
  have hs' : θ < s.re := hs
  have h1 := differentiableOn_zetaInv hnz s hs
  have h2 : DifferentiableAt ℂ (𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ))) s :=
    Erdos970.Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩ νnonneg mass_one
      (by linarith)
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast X_pos.ne'
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hX0)
  exact (h1.mul h2.differentiableWithinAt).mul h3.differentiableWithinAt

/-- Pointwise bound on the strip `σ₁ ≤ Re s ≤ 2`. -/
theorem norm_perronIntegrand_le {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ : ℝ} (hσ₁ : θ < σ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 →
      ‖perronIntegrand ν ε X s‖ ≤ K * (3 + |s.im|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2 := by
  obtain ⟨D, hD, hzeta⟩ := zetaInv_subpower hθ hθ1 hnz hσ₁ (ε := 1 / 2) (by norm_num)
  obtain ⟨C, hC, hmel⟩ := Erdos970.MellinOfSmooth1b diffν suppν
  refine ⟨D * (C / ε) * (X ^ σ₁ + X ^ (2 : ℝ)), by positivity, ?_⟩
  intro s hs1 hs2
  have hspos : 0 < ‖s‖ := by
    have := Complex.abs_re_le_norm s
    have : 0 < s.re := by linarith
    linarith [abs_of_pos this]
  have hz := hzeta s hs1
  have hm := hmel σ₁ (by linarith) s hs1 hs2 ε εpos ε_lt_one
  have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ σ₁ + X ^ (2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos X_pos]
    rcases le_or_gt 1 X with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_le h1 hs2
      linarith [Real.rpow_nonneg X_pos.le σ₁]
    · have := Real.rpow_le_rpow_of_exponent_ge X_pos h1.le hs1
      linarith [Real.rpow_nonneg X_pos.le (2 : ℝ)]
  rw [perronIntegrand, norm_mul, norm_mul]
  have hm' : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ (C / ε) / ‖s‖ ^ 2 := by
    calc _ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := hm
      _ = (C / ε) / ‖s‖ ^ 2 := by field_simp
  calc ‖zetaInv s‖ * ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ * ‖(X : ℂ) ^ s‖
      ≤ (D * (3 + |s.im|) ^ (1 / 2 : ℝ)) * ((C / ε) / ‖s‖ ^ 2) * (X ^ σ₁ + X ^ (2 : ℝ)) := by
        gcongr
    _ = D * (C / ε) * (X ^ σ₁ + X ^ (2 : ℝ)) * (3 + |s.im|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2 := by ring

/-- `(3 + |t|)^(1/2) / (σ₀² + t²) ≤ (2√3/σ₁²)·(1 + |t|)^(-3/2)` for `0 < σ₁ ≤ σ₀`, `σ₁ ≤ 1`. -/
theorem decay_aux {σ₁ σ₀ t : ℝ} (hσ₁ : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₀ : σ₁ ≤ σ₀) :
    (3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2) ≤
      (2 * Real.sqrt 3 / σ₁ ^ 2) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by have := abs_nonneg t; linarith
  have hupos : 0 < u := by linarith
  have h3 : (3 + |t|) ^ (1 / 2 : ℝ) ≤ Real.sqrt 3 * u ^ (1 / 2 : ℝ) := by
    have : 3 + |t| ≤ 3 * u := by rw [hu]; have := abs_nonneg t; linarith
    calc (3 + |t|) ^ (1 / 2 : ℝ) ≤ (3 * u) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) this (by norm_num)
      _ = Real.sqrt 3 * u ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hupos.le, Real.sqrt_eq_rpow]
  have hden : σ₁ ^ 2 * u ^ 2 / 2 ≤ σ₀ ^ 2 + t ^ 2 := by
    have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hσ : σ₁ ^ 2 ≤ σ₀ ^ 2 := by nlinarith
    have hσ1 : σ₁ ^ 2 ≤ 1 := by nlinarith
    rw [hu, ht2]
    have := abs_nonneg t
    nlinarith [sq_nonneg (|t| - 1)]
  have hdenpos : 0 < σ₁ ^ 2 * u ^ 2 / 2 := by positivity
  have hpow : u ^ (1 / 2 : ℝ) / u ^ 2 = u ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hupos]
    norm_num
  calc (3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2)
      ≤ (Real.sqrt 3 * u ^ (1 / 2 : ℝ)) / (σ₁ ^ 2 * u ^ 2 / 2) :=
        div_le_div₀ (by positivity) h3 hdenpos hden
    _ = (2 * Real.sqrt 3 / σ₁ ^ 2) * (u ^ (1 / 2 : ℝ) / u ^ 2) := by
        field_simp
    _ = (2 * Real.sqrt 3 / σ₁ ^ 2) * u ^ (-(3 / 2 : ℝ)) := by rw [hpow]

/-- The Perron integrand is integrable on every vertical line `σ₁ ≤ σ₀ ≤ 2`. -/
theorem integrable_perronIntegrand {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ₀ : ℝ} (hσ₁ : θ < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₀ : σ₁ ≤ σ₀)
    (hσ₀2 : σ₀ ≤ 2) :
    Integrable (fun t : ℝ => perronIntegrand ν ε X (σ₀ + t * I)) := by
  obtain ⟨K, hK, hbound⟩ := norm_perronIntegrand_le hθ hθ1 hnz diffν suppν εpos ε_lt_one X_pos hσ₁
  have hcont : Continuous (fun t : ℝ => perronIntegrand ν ε X (σ₀ + t * I)) := by
    have hd := differentiableOn_perronIntegrand hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    have hline : Continuous (fun t : ℝ => (σ₀ : ℂ) + t * I) := by fun_prop
    refine (hd.continuousOn.comp_continuous hline fun t => ?_)
    show θ < ((σ₀ : ℂ) + t * I).re
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith
  have hint : Integrable (fun t : ℝ => K * ((2 * Real.sqrt 3 / σ₁ ^ 2) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)))) :=
    ((integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).const_mul _).const_mul K
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hre : ((σ₀ : ℂ) + t * I).re = σ₀ := by simp
  have him : ((σ₀ : ℂ) + t * I).im = t := by simp
  have hb := hbound (σ₀ + t * I) (by rw [hre]; exact hσ₀) (by rw [hre]; exact hσ₀2)
  rw [him] at hb
  have hnorm2 : ‖(σ₀ : ℂ) + t * I‖ ^ 2 = σ₀ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hnorm2] at hb
  calc ‖perronIntegrand ν ε X (σ₀ + t * I)‖ ≤ K * (3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2) := hb
    _ = K * ((3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2)) := by ring
    _ ≤ K * ((2 * Real.sqrt 3 / σ₁ ^ 2) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) := by
        gcongr
        exact decay_aux (by linarith) hσ₁1 hσ₀

/-- Horizontal edges vanish: `∫_{σ₁}^{σ} f(x + iy) dx → 0` as `|y| → ∞`. -/
theorem horizontal_tendsto {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ : ℝ} (hσ₁ : θ < σ₁) (hσ₁σ : σ₁ ≤ σ) (hσ2 : σ ≤ 2)
    (l : Filter ℝ) (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun y : ℝ => ∫ x in σ₁..σ, perronIntegrand ν ε X (x + y * I)) l (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := norm_perronIntegrand_le hθ hθ1 hnz diffν suppν εpos ε_lt_one X_pos hσ₁
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ => |σ - σ₁| * (4 * K) / |y|) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
  filter_upwards [hl.eventually (eventually_ge_atTop (1 : ℝ))] with y hy
  have hbd : ∀ x ∈ Ι σ₁ σ, ‖perronIntegrand ν ε X (x + y * I)‖ ≤ 4 * K / |y| := by
    intro x hx
    rw [Set.uIoc_of_le hσ₁σ] at hx
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hb := hbound (x + y * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; linarith [hx.2])
    rw [him] at hb
    have hn : |y| ^ 2 ≤ ‖(x : ℂ) + y * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((x : ℂ) + y * I)
      rw [him] at this
      exact pow_le_pow_left₀ (abs_nonneg y) this 2
    have hy0 : 0 < |y| := by linarith
    have h3 : (3 + |y|) ^ (1 / 2 : ℝ) ≤ 4 * |y| := by
      have hle1 : 1 ≤ 3 + |y| := by linarith
      calc (3 + |y|) ^ (1 / 2 : ℝ) ≤ (3 + |y|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hle1 (by norm_num)
        _ = 3 + |y| := Real.rpow_one _
        _ ≤ 4 * |y| := by linarith
    calc ‖perronIntegrand ν ε X (x + y * I)‖ ≤ K * (3 + |y|) ^ (1 / 2 : ℝ) / ‖(x : ℂ) + y * I‖ ^ 2 := hb
      _ ≤ K * (4 * |y|) / |y| ^ 2 := by
          gcongr
      _ = 4 * K / |y| := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc ‖∫ x in σ₁..σ, perronIntegrand ν ε X (x + y * I)‖ ≤ 4 * K / |y| * |σ - σ₁| := this
    _ = |σ - σ₁| * (4 * K) / |y| := by ring

/-- PNT+ `RectangleIntegral_tendsTo_VerticalIntegral`, on the prebuilt `Erdos970` definitions. -/
theorem rectangle_tendsto_vertical {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ Erdos970.RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (Erdos970.VerticalIntegral f σ' - Erdos970.VerticalIntegral f σ)) := by
  simp only [Erdos970.RectangleIntegral, Erdos970.HIntegral, Erdos970.VIntegral,
    Erdos970.VerticalIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    add_im]
  apply Tendsto.sub
  · rewrite [← zero_add (I • ∫ (t : ℝ), f (σ' + t * I)), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

/-- **G2.** For `θ < σ₁ ≤ 1`, `σ₁ ≤ σ ≤ 2`: the vertical integrals agree. -/
theorem perron_shift {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ : ℝ} (hσ₁ : θ < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₁σ : σ₁ ≤ σ)
    (hσ2 : σ ≤ 2) :
    ∫ t : ℝ, perronIntegrand ν ε X (σ + t * I) = ∫ t : ℝ, perronIntegrand ν ε X (σ₁ + t * I) := by
  set f := perronIntegrand ν ε X with hf
  have hleft := integrable_perronIntegrand hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    hσ₁ hσ₁1 le_rfl (by linarith)
  have hright := integrable_perronIntegrand hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    hσ₁ hσ₁1 hσ₁σ hσ2
  have hbot := horizontal_tendsto hθ hθ1 hnz diffν suppν εpos ε_lt_one X_pos hσ₁ hσ₁σ hσ2 atBot
    tendsto_abs_atBot_atTop
  have htop := horizontal_tendsto hθ hθ1 hnz diffν suppν εpos ε_lt_one X_pos hσ₁ hσ₁σ hσ2 atTop
    tendsto_abs_atTop_atTop
  have hlim := rectangle_tendsto_vertical hbot htop hleft hright
  have hzero : ∀ T : ℝ, Erdos970.RectangleIntegral f (σ₁ - I * T) (σ + I * T) = 0 := by
    intro T
    have hd := differentiableOn_perronIntegrand hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    apply integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    refine hd.mono fun z hz => ?_
    have hz1 := hz.1
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      sub_zero, add_re, add_zero] at hz1
    show θ < z.re
    rw [Set.uIcc_of_le hσ₁σ] at hz1
    linarith [hz1.1]
  have hEq : Erdos970.VerticalIntegral f σ - Erdos970.VerticalIntegral f σ₁ = 0 := by
    have h0 : Tendsto (fun (T : ℝ) ↦ Erdos970.RectangleIntegral f (σ₁ - I * T) (σ + I * T)) atTop
        (𝓝 0) := by
      simp only [hzero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim h0
  have hV : Erdos970.VerticalIntegral f σ = Erdos970.VerticalIntegral f σ₁ := sub_eq_zero.mp hEq
  simp only [Erdos970.VerticalIntegral] at hV
  exact smul_right_injective ℂ I_ne_zero hV

/-- **G1 + unsmoothing + G2.** For `X ≥ 1`, `0 < ε ≤ 1/2`, `θ < σ₁ ≤ 1`:
`‖M(⌊X⌋) − (1/2π)∫ f(σ₁ + it) dt‖ ≤ 3 log 2·εX + 1`. -/
theorem mertens_near_shifted_integral {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (hX : 1 ≤ X)
    {ε : ℝ} (εpos : 0 < ε) (hε2 : ε ≤ 1 / 2) {σ₁ : ℝ} (hσ₁ : θ < σ₁) (hσ₁1 : σ₁ ≤ 1) :
    ‖((M ⌊X⌋₊ : ℤ) : ℂ) - (1 / (2 * π) : ℂ) *
        ∫ t : ℝ, perronIntegrand ν ε X (σ₁ + t * I)‖ ≤ 3 * Real.log 2 * ε * X + 1 := by
  have X_pos : 0 < X := by linarith
  have hshift := perron_shift hθ hθ1 hnz diffν νnonneg suppν mass_one εpos (by linarith) X_pos
    (σ := 3 / 2) hσ₁ hσ₁1 (by linarith) (by norm_num)
  rw [← hshift]
  exact mertens_near_vertical_integral diffν νnonneg suppν mass_one hX εpos hε2
    (σ := 3 / 2) (by norm_num) (by norm_num)

/-- An actual smoothing function satisfying all hypotheses (PNT+ `Erdos970.SmoothExistence`). -/
theorem smooth_witness : ∃ ν : ℝ → ℝ, ContDiff ℝ 1 ν ∧ (∀ x > 0, 0 ≤ ν x) ∧
    Function.support ν ⊆ Icc (1 / 2) 2 ∧ ∫ (x : ℝ) in Ioi 0, ν x / x = 1 := by
  obtain ⟨ν, hdiff, hnonneg, hsupp, hmass⟩ := Erdos970.SmoothExistence
  refine ⟨ν, hdiff.of_le (by exact_mod_cast le_top), fun x _ => hnonneg x, hsupp, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi]
  exact hmass

end Littlewood

#print axioms Littlewood.perron_shift
