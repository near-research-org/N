import ThetaEnvelope
import SmoothedIntegral

open Complex MeasureTheory Set Filter Real
open NoPriors (M)

namespace Littlewood

noncomputable def smoothedMertensIntegral (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ, perronIntegrand ν ε X (((3 / 2 : ℝ) : ℂ) + t * I)

theorem continuous_perronIntegrand_line {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ : ℝ} (hσ : θ < σ) :
    Continuous (fun t : ℝ => perronIntegrand ν ε X (σ + t * I)) := by
  have hd := differentiableOn_perronIntegrand hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + t * I) := by fun_prop
  refine hd.continuousOn.comp_continuous hline fun t => ?_
  show θ < ((σ : ℂ) + t * I).re
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact hσ

theorem mertens_approx {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (hX : 1 ≤ X)
    {ε : ℝ} (εpos : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ‖((M ⌊X⌋₊ : ℤ) : ℂ) - smoothedMertensIntegral ν ε X‖ ≤
      3 * Real.log 2 * ε * X + 1 :=
  mertens_near_vertical_integral diffν νnonneg suppν mass_one hX εpos hε2
    (σ := 3 / 2) (by norm_num) (by norm_num)

theorem smoothedMertensIntegral_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) :
    ∀ σ : ℝ, θ < σ → σ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ‖smoothedMertensIntegral ν ε X‖ ≤ D * X ^ σ * ε ^ (-δ) := by
  intro σ hσ hσ1 δ hδ hδ1
  obtain ⟨A₀, hA₀, henv⟩ := perron_envelopes hθ hθ1 hnz diffν νnonneg suppν mass_one hσ hσ1 hδ hδ1
  have hcδ : 0 ≤ 1 / δ + 1 / (1 - δ) :=
    add_nonneg (one_div_nonneg.mpr hδ.le) (one_div_nonneg.mpr (by linarith))
  have hπ : 0 < 1 / (2 * π) := by positivity
  refine ⟨1 / (2 * π) * (2 * A₀ * (1 / δ + 1 / (1 - δ))),
    mul_nonneg hπ.le (mul_nonneg (by positivity) hcδ), ?_⟩
  intro X hX ε εpos hε2
  have X_pos : 0 < X := by linarith
  have ε_lt_one : ε < 1 := by linarith
  have hshift := perron_shift hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    (σ := 3 / 2) hσ hσ1.le (by linarith) (by norm_num)
  have hcont := continuous_perronIntegrand_line hθ hθ1 hnz diffν νnonneg suppν mass_one εpos ε_lt_one
    X_pos hσ
  have hA : 0 ≤ A₀ * X ^ σ := mul_nonneg hA₀ (Real.rpow_nonneg X_pos.le _)
  have hsb := FTM.SmoothedIntegral.smoothing_bound
    (f := fun t : ℝ => perronIntegrand ν ε X (σ + t * I)) hδ hδ1 εpos hA hcont
    (fun t ht => (henv ε εpos ε_lt_one X X_pos t ht).1)
    (fun t ht => (henv ε εpos ε_lt_one X X_pos t ht).2)
  have hc : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hπ]
  rw [smoothedMertensIntegral, hshift, norm_mul, hc]
  calc 1 / (2 * π) * ‖∫ t : ℝ, perronIntegrand ν ε X (σ + t * I)‖
      ≤ 1 / (2 * π) * ((2 * (A₀ * X ^ σ) * (1 / δ + 1 / (1 - δ))) * ε ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hsb.2 hπ.le
    _ = 1 / (2 * π) * (2 * A₀ * (1 / δ + 1 / (1 - δ))) * X ^ σ * ε ^ (-δ) := by ring

theorem mertens_real {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ α : ℝ, θ < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |((M ⌊X⌋₊ : ℤ) : ℝ)| ≤ C * X ^ α := by
  obtain ⟨ν, diffν, νnonneg, suppν, mass_one⟩ := smooth_witness
  intro α hα
  obtain ⟨C, hC, hb⟩ := FTM.SmoothedIntegral.growth_of_smoothed_family
    (F := fun X : ℝ => ((M ⌊X⌋₊ : ℤ) : ℂ)) (G := smoothedMertensIntegral ν)
    (a := θ) (E := 3 * Real.log 2) (K := 1) (by linarith) hθ1
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) zero_le_one
    (fun X hX ε εpos hε2 => mertens_approx diffν νnonneg suppν mass_one hX εpos hε2)
    (smoothedMertensIntegral_bound hθ hθ1 hnz diffν νnonneg suppν mass_one) α hα
  refine ⟨C, hC, fun X hX => ?_⟩
  have h := hb X hX
  rwa [Complex.norm_intCast] at h

theorem mertens_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ α : ℝ, θ < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |((M N : ℤ) : ℝ)| ≤ C * (N : ℝ) ^ α := by
  intro α hα
  obtain ⟨C, hC, hb⟩ := mertens_real hθ hθ1 hnz α hα
  refine ⟨C, hC, fun N hN => ?_⟩
  have h := hb N (by exact_mod_cast hN)
  rwa [Nat.floor_natCast] at h

theorem mertensTheta_of_zeroFree {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ThetaBound θ M := by
  intro ε hε
  obtain ⟨C, _, hC⟩ := mertens_bound hθ hθ1 hnz (θ + ε) (by linarith)
  exact ⟨C, hC⟩

theorem mertens_bound_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ThetaBound θ M :=
  mertensTheta_of_zeroFree hθ hθ1 hnz

#print axioms mertens_approx
#print axioms smoothedMertensIntegral_bound
#print axioms mertens_real
#print axioms mertens_bound
#print axioms mertensTheta_of_zeroFree
#print axioms mertens_bound_of_zero_free

end Littlewood
