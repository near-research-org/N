import PerronEnvelope
import EnergyRH
import SmoothedIntegral

/-!
# Unconditional baseline: `M(N) = O(N^α)` for every `α > 7/8`

Assembly of the checked pieces (nothing here is assumed):

* `mertens_approx` (G1 + unsmoothing, `mertens_near_vertical_integral` on `Re s = 3/2`):
  `‖M(⌊X⌋) − G ε X‖ ≤ 3 log 2 · ε X + 1`, where `G ε X = (1/2π) ∫ perronIntegrand ν ε X (3/2 + it) dt`.
* `smoothedMertensIntegral_bound` (G2 + envelopes + G3): `perron_shift` moves the line to
  `Re s = σ ∈ (7/8, 1)`, `perron_envelopes` puts the integrand under the two envelopes, and Codex's
  `FTM.SmoothedIntegral.smoothing_bound` integrates them: `‖G ε X‖ ≤ D · X^σ · ε^(−δ)`.
* Codex's `FTM.SmoothedIntegral.growth_of_smoothed_family` (G4, `ε = X^(σ−1)/2`) turns these into
  `‖M(⌊X⌋)‖ ≤ C X^α` for every `α > 7/8`.
* `smooth_witness` (PNT+ `Erdos970.SmoothExistence`) supplies an actual smoothing function `ν`.

Consequences in Codex's `FTM` language: `PowerBound M α` for `α > 7/8`, and
`PowerBound energy β` for `β > 7/4` (via `FTM.RingEnergy.powerBound_iff`). RH is equivalent to the
exponent `1/2` (resp. `1`); `EnergyRH.riemannHypothesis_of_energy` is that direction.
-/

open Complex MeasureTheory Set Filter Real

namespace ZetaReciprocal

/-- The smoothed Möbius sum written as a vertical integral on `Re s = 3/2`. -/
noncomputable def smoothedMertensIntegral (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ, perronIntegrand ν ε X (((3 / 2 : ℝ) : ℂ) + t * I)

theorem continuous_perronIntegrand_line {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ : ℝ} (hσ : 7 / 8 < σ) :
    Continuous (fun t : ℝ => perronIntegrand ν ε X (σ + t * I)) := by
  have hd := differentiableOn_perronIntegrand diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + t * I) := by fun_prop
  refine hd.continuousOn.comp_continuous hline fun t => ?_
  show (7 : ℝ) / 8 < ((σ : ℂ) + t * I).re
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact hσ

/-- `happrox`: G1 + unsmoothing on `Re s = 3/2`. -/
theorem mertens_approx {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (hX : 1 ≤ X)
    {ε : ℝ} (εpos : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ‖((RH.F001Bwd.M ⌊X⌋₊ : ℤ) : ℂ) - smoothedMertensIntegral ν ε X‖ ≤
      3 * Real.log 2 * ε * X + 1 :=
  mertens_near_vertical_integral diffν νnonneg suppν mass_one hX εpos hε2
    (σ := 3 / 2) (by norm_num) (by norm_num)

/-- `hsmoothed`: for `σ ∈ (7/8, 1)`, `δ ∈ (0, 1)`, `‖G ε X‖ ≤ D · X^σ · ε^(−δ)` uniformly in
`X ≥ 1`, `0 < ε ≤ 1/2` (G2 `perron_shift`, `perron_envelopes`, Codex's G3 `smoothing_bound`). -/
theorem smoothedMertensIntegral_bound {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) :
    ∀ σ : ℝ, 7 / 8 < σ → σ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ‖smoothedMertensIntegral ν ε X‖ ≤ D * X ^ σ * ε ^ (-δ) := by
  intro σ hσ hσ1 δ hδ hδ1
  obtain ⟨A₀, hA₀, henv⟩ := perron_envelopes diffν νnonneg suppν mass_one hσ hσ1 hδ hδ1
  have hcδ : 0 ≤ 1 / δ + 1 / (1 - δ) :=
    add_nonneg (one_div_nonneg.mpr hδ.le) (one_div_nonneg.mpr (by linarith))
  have hπ : 0 < 1 / (2 * π) := by positivity
  refine ⟨1 / (2 * π) * (2 * A₀ * (1 / δ + 1 / (1 - δ))),
    mul_nonneg hπ.le (mul_nonneg (by positivity) hcδ), ?_⟩
  intro X hX ε εpos hε2
  have X_pos : 0 < X := by linarith
  have ε_lt_one : ε < 1 := by linarith
  have hshift := perron_shift diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    (σ := 3 / 2) hσ hσ1.le (by linarith) (by norm_num)
  have hcont := continuous_perronIntegrand_line diffν νnonneg suppν mass_one εpos ε_lt_one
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

/-- **Unconditional baseline (real form).** For every `α > 7/8` there is `C ≥ 0` with
`|M(⌊X⌋)| ≤ C · X^α` for all real `X ≥ 1`. -/
theorem mertens_seven_eighths_real :
    ∀ α : ℝ, 7 / 8 < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |((RH.F001Bwd.M ⌊X⌋₊ : ℤ) : ℝ)| ≤ C * X ^ α := by
  obtain ⟨ν, diffν, νnonneg, suppν, mass_one⟩ := smooth_witness
  intro α hα
  obtain ⟨C, hC, hb⟩ := FTM.SmoothedIntegral.growth_of_smoothed_family
    (F := fun X : ℝ => ((RH.F001Bwd.M ⌊X⌋₊ : ℤ) : ℂ)) (G := smoothedMertensIntegral ν)
    (a := 7 / 8) (E := 3 * Real.log 2) (K := 1) (by norm_num) (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) zero_le_one
    (fun X hX ε εpos hε2 => mertens_approx diffν νnonneg suppν mass_one hX εpos hε2)
    (smoothedMertensIntegral_bound diffν νnonneg suppν mass_one) α hα
  refine ⟨C, hC, fun X hX => ?_⟩
  have h := hb X hX
  rwa [Complex.norm_intCast] at h

/-- **Unconditional baseline.** For every `α > 7/8` there is `C ≥ 0` with `|M(N)| ≤ C · N^α`
for all `N ≥ 1`. -/
theorem mertens_seven_eighths :
    ∀ α : ℝ, 7 / 8 < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |((RH.F001Bwd.M N : ℤ) : ℝ)| ≤ C * (N : ℝ) ^ α := by
  intro α hα
  obtain ⟨C, hC, hb⟩ := mertens_seven_eighths_real α hα
  refine ⟨C, hC, fun N hN => ?_⟩
  have h := hb N (by exact_mod_cast hN)
  rwa [Nat.floor_natCast] at h

/-- In Codex's `FTM` language: `PowerBound M α` for every `α > 7/8`. -/
theorem powerBound_M_of_gt {α : ℝ} (hα : 7 / 8 < α) :
    FTM.MertensTransform.PowerBound FTM.MertensTransform.M α := by
  obtain ⟨C, hC, hb⟩ := mertens_seven_eighths α hα
  exact ⟨C, hC, fun N hN => by rw [EnergyRH.M_eq]; exact hb N hN⟩

/-- The ring energy: `PowerBound energy β` for every `β > 7/4` (RH ⇔ every `β > 1`). -/
theorem powerBound_energy_of_gt {β : ℝ} (hβ : 7 / 4 < β) :
    FTM.MertensTransform.PowerBound FTM.RingEnergy.energy β := by
  have h := (FTM.RingEnergy.powerBound_iff (α := β / 2) (by linarith)).mp
    (powerBound_M_of_gt (by linarith))
  rwa [show 2 * (β / 2) = β by ring] at h

#print axioms mertens_approx
#print axioms smoothedMertensIntegral_bound
#print axioms mertens_seven_eighths_real
#print axioms mertens_seven_eighths
#print axioms powerBound_M_of_gt
#print axioms powerBound_energy_of_gt
#check @mertens_seven_eighths
#check @powerBound_energy_of_gt

end ZetaReciprocal
