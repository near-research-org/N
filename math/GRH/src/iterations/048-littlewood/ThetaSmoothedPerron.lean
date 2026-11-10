import ThetaInverse
import PrimeNumberTheoremAnd.Erdos970.MellinCalculus
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.Dirichlet
import ThetaUnsmoothing

/-!
# G1: the smoothed Perron identity for Möbius

For PNT+'s smoothed cutoff `Smooth1 ν ε` and `1 < σ ≤ 2`, `X > 0`:

`(1/2π) ∫ (riemannZeta (σ+it))⁻¹ · 𝓜(Smooth1 ν ε)(σ+it) · X^(σ+it) dt = Σ μ(n) · Smooth1 ν ε (n/X)`,

and the same with the extended reciprocal `zetaInv` (equal to `(riemannZeta s)⁻¹` on `Re s > 1`).

Adapted from PrimeNumberTheoremAnd `MediumPNT.lean` (`SmoothedChebyshevDirichlet_aux_integrable`,
`SmoothedChebyshevDirichlet_aux_tsum_integral`, `SmoothedChebyshevDirichlet`), with
`−ζ'/ζ = Σ Λ(n) n^{-s}` replaced by `1/ζ = Σ μ(n) n^{-s}` (Mathlib
`LSeries_zeta_mul_Lseries_moebius`), using the prebuilt `Erdos970` copy of PNT+'s Mellin calculus.
-/

open Complex MeasureTheory Set Filter Real
open NoPriors (M)

local notation "𝓜" => mellin

namespace Littlewood

/-- `1/ζ(s) = Σ μ(n)/n^s` for `Re s > 1`. -/
theorem inv_riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ s := by
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  rw [inv_eq_of_mul_eq_one_right h, LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  split_ifs with hn
  · simp [hn]
  · rfl

/-- The Mellin transform of the smoothed cutoff is integrable on vertical lines `1 < σ ≤ 2`
(PNT+ `SmoothedChebyshevDirichlet_aux_integrable`). -/
theorem mellin_smooth_integrable {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    Integrable (fun (y : ℝ) ↦ 𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + y * I)) := by
  obtain ⟨c, cpos, hc⟩ := Erdos970.MellinOfSmooth1b diffν suppν
  apply Integrable.mono' (g := (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have := Erdos970.Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
      νnonneg mass_one (s := σ + x * I) (by simp only [add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _ ≤ c / ε * 1 / (σ ^ 2 + t ^ 2) := by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, half_le_self_iff]; linarith)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith) ε εpos ε_lt_one using 1
        simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
        ring_nf
      _ ≤ _ := by
        gcongr; nlinarith

attribute [local fun_prop] Continuous.const_cpow

/-- Interchange of the Möbius sum and the vertical integral
(PNT+ `SmoothedChebyshevDirichlet_aux_tsum_integral`, with `Λ` replaced by `μ`). -/
theorem smoothedMertens_tsum_integral {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (X_pos : 0 < X)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ), ∑' (n : ℕ), (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ), ∫ (t : ℝ), (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + ↑a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re})
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Erdos970.Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
        νnonneg mass_one hz).continuousAt
    · fun_prop
    · intro x _
      simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      linarith
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      fun_prop (disch := simp [i_eq_zero, x_neq_zero])
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_moebius_iff (s := σ) |>.mpr
        (by simp only [ofReal_re]; linarith)).norm with n
      rw [LSeries.term_def]
      split_ifs with h <;> simp [h]
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact mellin_smooth_integrable diffν νnonneg suppν mass_one εpos ε_lt_one σ_gt σ_le
        |>.hasFiniteIntegral

/-- `(n/X)^{-s} = n^{-s} X^s` for `n, X > 0`. -/
theorem div_cpow_neg {n : ℕ} (_hn : 0 < n) {X : ℝ} (hX : 0 < X) (s : ℂ) :
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-s) = 1 / (n : ℂ) ^ s * (X : ℂ) ^ s := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hXi : (0 : ℝ) ≤ X⁻¹ := inv_nonneg.mpr hX.le
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn' hXi,
    Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hX.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg, Complex.cpow_neg, inv_inv, Complex.ofReal_natCast, one_div]

/-- **G1 (smoothed Perron for Möbius).** For `1 < σ ≤ 2`, `X > 0`, `0 < ε < 1`:
`(1/2π) ∫ ζ(σ+it)⁻¹ 𝓜(Smooth1)(σ+it) X^(σ+it) dt = Σ μ(n) Smooth1(n/X)`. -/
theorem smoothedMertens_eq {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (X_pos : 0 < X)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    (1 / (2 * π) : ℂ) * ∫ (t : ℝ), (riemannZeta (σ + t * I))⁻¹ *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
      ∑' (n : ℕ), (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
  have hre : ∀ t : ℝ, 1 < ((σ : ℂ) + t * I).re := by
    intro t
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact σ_gt
  calc (1 / (2 * π) : ℂ) * ∫ (t : ℝ), (riemannZeta (σ + t * I))⁻¹ *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I)
      = (1 / (2 * π) : ℂ) * ∫ (t : ℝ), ∑' (n : ℕ),
          (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [inv_riemannZeta_eq_tsum (hre t), ← tsum_mul_right, ← tsum_mul_right]
    _ = (1 / (2 * π) : ℂ) * ∑' (n : ℕ), ∫ (t : ℝ),
          (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        rw [smoothedMertens_tsum_integral diffν νnonneg suppν mass_one X_pos εpos ε_lt_one
          σ_gt σ_le]
    _ = ∑' (n : ℕ), (1 / (2 * π) : ℂ) * ∫ (t : ℝ),
          (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        rw [← tsum_mul_left]
    _ = ∑' (n : ℕ), (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
        refine tsum_congr fun n => ?_
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp
        · have hx : 0 < (n : ℝ) / X := div_pos (by exact_mod_cast hn) X_pos
          have hconv : MellinConvergent (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ : ℂ) :=
            Erdos970.Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νnonneg mass_one
              (by simp only [ofReal_re]; linarith)
          have hvert : VerticalIntegrable (𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ))) σ :=
            mellin_smooth_integrable diffν νnonneg suppν mass_one εpos ε_lt_one σ_gt σ_le
          have hcont : ContinuousAt (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) ((n : ℝ) / X) :=
            Complex.continuous_ofReal.continuousAt.comp
              (Erdos970.Smooth1ContinuousAt diffν νnonneg suppν εpos hx)
          have hinv := mellinInv_mellin_eq σ (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) hx hconv
            hvert hcont
          rw [mellinInv] at hinv
          simp only [smul_eq_mul] at hinv
          have hpt : ∀ t : ℝ,
              (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (σ + t * I) *
                𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
              (ArithmeticFunction.moebius n : ℂ) *
                ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
                  𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I)) := by
            intro t
            rw [div_cpow_neg hn X_pos]
            ring
          simp_rw [hpt]
          rw [MeasureTheory.integral_const_mul]
          rw [Complex.real_smul] at hinv
          have h2 : ((1 / (2 * π) : ℝ) : ℂ) = 1 / (2 * (π : ℂ)) := by push_cast; ring
          rw [h2] at hinv
          rw [mul_left_comm, hinv]

/-- **G1 with the extended reciprocal.** On `Re s = σ > 1`, `zetaInv = ζ⁻¹`. -/
theorem smoothedMertens_eq_zetaInv {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (X_pos : 0 < X)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    (1 / (2 * π) : ℂ) * ∫ (t : ℝ), zetaInv (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
      ∑' (n : ℕ), (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
  rw [← smoothedMertens_eq diffν νnonneg suppν mass_one X_pos εpos ε_lt_one σ_gt σ_le]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h1 : ((σ : ℂ) + t * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, one_re] at this
    linarith
  simp only
  rw [zetaInv_eq h1]

/-- For `0 < ε ≤ 1/2` the smoothed Möbius sum is the finite sum over `n ≤ 2X`
(`Smooth1` vanishes beyond `1 + 2 log 2 · ε ≤ 2`). -/
theorem tsum_smoothed_eq_sum {ν : ℝ → ℝ} (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) (hε2 : ε ≤ 1 / 2) {X : ℝ} (X_pos : 0 < X) :
    ∑' (n : ℕ), (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
  obtain ⟨c₂, hc₂, hc₂eq, habove⟩ := Erdos970.Smooth1Properties_above suppν
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hbig : ⌊2 * X⌋₊ < n := by omega
    have hreal : 2 * X < n := by
      have := Nat.lt_of_floor_lt hbig
      exact this
    have hS : Erdos970.Smooth1 ν ε (n / X) = 0 := by
      apply habove ε (n / X) hε
      rw [le_div_iff₀ X_pos]
      have hl : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hc : c₂ * ε ≤ 1 := by
        rw [hc₂eq]
        nlinarith [hε.1]
      nlinarith
    rw [hS]
    simp

/-- **G1 + unsmoothing.** For `X ≥ 1`, `0 < ε ≤ 1/2`, `1 < σ ≤ 2`, the sharp Mertens sum is the
vertical integral of `zetaInv · 𝓜(Smooth1) · X^s` on `Re s = σ`, up to `3 log 2 · ε X + 1`. -/
theorem mertens_near_vertical_integral {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (hX : 1 ≤ X)
    {ε : ℝ} (εpos : 0 < ε) (hε2 : ε ≤ 1 / 2) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ‖((M ⌊X⌋₊ : ℤ) : ℂ) - (1 / (2 * π) : ℂ) * ∫ (t : ℝ), zetaInv (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I)‖ ≤
      3 * Real.log 2 * ε * X + 1 := by
  have X_pos : 0 < X := by linarith
  have hε : ε ∈ Ioo 0 1 := ⟨εpos, by linarith⟩
  rw [smoothedMertens_eq_zetaInv diffν νnonneg suppν mass_one X_pos εpos hε.2 σ_gt σ_le,
    tsum_smoothed_eq_sum suppν hε hε2 X_pos]
  have hreal := mertens_sub_smoothed suppν νnonneg mass_one hε hX
  have hcast : ((M ⌊X⌋₊ : ℤ) : ℂ) -
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * Erdos970.Smooth1 ν ε (n / X) =
      (((M ⌊X⌋₊ : ℝ) -
        ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, (ArithmeticFunction.moebius n : ℝ) *
          Erdos970.Smooth1 ν ε (n / X) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  exact hreal

end Littlewood

#print axioms Littlewood.mertens_near_vertical_integral
