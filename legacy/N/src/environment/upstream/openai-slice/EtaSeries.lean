import RHSerialization.EtaIdentity
import RHSerialization.EtaBounds
import RHSerialization.EtaFactor
import RHStrip

open Set Filter Complex
open scoped Topology

namespace RHSerialization

theorem differentiable_pairTerm (n : ℕ) : Differentiable ℂ (fun z => pairTerm z n) := by
  unfold pairTerm
  apply Differentiable.sub
  · apply differentiable_neg.const_cpow
    left
    have h : (0 : ℝ) < 2 * n + 1 := by positivity
    exact ne_zero_of_re_pos (by simpa using h)
  · apply differentiable_neg.const_cpow
    left
    have h : (0 : ℝ) < 2 * n + 2 := by positivity
    exact ne_zero_of_re_pos (by simpa using h)

theorem pairTerm_uniform_bound (δ M : ℝ) (hδ : 0 < δ) (n : ℕ) (z : ℂ)
    (hz : δ < z.re ∧ ‖z‖ < M) :
    ‖pairTerm z n‖ ≤ M * ((n : ℝ) + 1) ^ (-δ - 1) := by
  have hn : (1 : ℝ) ≤ 2 * n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpower : ‖pairTerm z n‖ ≤ ‖z‖ * (2 * (n : ℝ) + 1) ^ (-z.re - 1) := by
    simpa [pairTerm, add_assoc, one_add_one_eq_two] using
      power_step_bound z (2 * (n : ℝ) + 1) (by positivity) (hδ.trans hz.1)
  calc
    ‖pairTerm z n‖ ≤ ‖z‖ * (2 * (n : ℝ) + 1) ^ (-z.re - 1) := hpower
    _ ≤ M * (2 * (n : ℝ) + 1) ^ (-δ - 1) := by
      apply mul_le_mul hz.2.le
      · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      · positivity
      · exact le_trans (norm_nonneg z) hz.2.le
    _ ≤ M * ((n : ℝ) + 1) ^ (-δ - 1) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow_of_nonpos hn0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)
      · exact le_trans (norm_nonneg z) hz.2.le

theorem differentiableOn_pairedEta_box (δ M : ℝ) (hδ : 0 < δ) :
    DifferentiableOn ℂ pairedEta {z : ℂ | δ < z.re ∧ ‖z‖ < M} := by
  have hu : Summable (fun n : ℕ => M * ((n : ℝ) + 1) ^ (-δ - 1)) := by
    apply Summable.mul_left
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (show -δ - 1 < -1 by linarith))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  exact Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n => (differentiable_pairTerm n).differentiableOn)
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const))
    (fun n z hz => pairTerm_uniform_bound δ M hδ n z hz)

theorem differentiableAt_pairedEta {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ pairedEta z := by
  have h := differentiableOn_pairedEta_box (z.re / 2) (‖z‖ + 1) (by positivity)
  apply h.differentiableAt
  apply IsOpen.mem_nhds
  · exact (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  · constructor <;> linarith

theorem analyticOnNhd_pairedEta : AnalyticOnNhd ℂ pairedEta {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd
  · intro z hz
    exact (differentiableAt_pairedEta hz).differentiableWithinAt
  · exact isOpen_lt continuous_const continuous_re

/-- Analytic continuation of the arithmetic series identity, with the pole removed. -/
theorem pairedEta_regularized_eq {z : ℂ} (hz : 0 < z.re) :
    (z - 1) * pairedEta z = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (fun z => (z - 1) * pairedEta z) U :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul analyticOnNhd_pairedEta
  have hg : AnalyticOnNhd ℂ (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    apply Differentiable.differentiableOn
    apply Differentiable.mul _ differentiable_riemannZeta₁
    apply Differentiable.sub (differentiable_const 1)
    exact ((differentiable_const 1).sub differentiable_id).const_cpow (.inl (by norm_num))
  have hconnected : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hnear : (fun z => (z - 1) * pairedEta z) =ᶠ[𝓝 (2 : ℂ)]
      (fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta₁ z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    have hw1 : w ≠ 1 := by
      intro h
      simp [h] at hw
    rw [pairedEta_eq_factor_mul_zeta_of_one_lt_re hw, riemannZeta_eq_inv_sub_mul hw1]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) hnear hz

/-- The paired arithmetic series represents eta in the positive half-plane away from 1. -/
theorem pairedEta_eq_factor_mul_zeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    pairedEta z = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
  have h := pairedEta_regularized_eq hz
  rw [riemannZeta_eq_inv_sub_mul hz1]
  apply (mul_left_cancel₀ (sub_ne_zero.mpr hz1))
  rw [h]
  field_simp

/-- Eta and zeta have exactly the same zeros in the open critical strip. -/
theorem pairedEta_zero_iff_zeta_zero {z : ℂ} (hpos : 0 < z.re) (hlt : z.re < 1) :
    pairedEta z = 0 ↔ riemannZeta z = 0 := by
  have hz1 : z ≠ 1 := by
    intro h
    simp [h] at hlt
  rw [pairedEta_eq_factor_mul_zeta hpos hz1]
  exact mul_eq_zero_iff_left (one_sub_two_cpow_ne_zero hlt)

/-- The full RH statement expressed using the convergent arithmetic paired series. -/
def PairedEtaRiemannHypothesis : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → pairedEta z = 0 → z.re = 1 / 2

/-- An equivalence with mathlib's full RH, without assuming RH or a strip-zero theorem. -/
theorem riemannHypothesis_iff_pairedEta :
    RiemannHypothesis ↔ PairedEtaRiemannHypothesis := by
  rw [riemannHypothesis_iff_strip]
  constructor
  · intro h z hpos hlt heta
    exact h z hpos hlt ((pairedEta_zero_iff_zeta_zero hpos hlt).mp heta)
  · intro h z hpos hlt hzeta
    exact h z hpos hlt ((pairedEta_zero_iff_zeta_zero hpos hlt).mpr hzeta)

/-- The completion is the actual limit of the displayed finite paired sums. -/
theorem pairedEta_partial_sums_tendsto {z : ℂ} (hpos : 0 < z.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, pairTerm z n) atTop
      (𝓝 (pairedEta z)) :=
  (pairedEta_summable hpos).hasSum.tendsto_sum_nat

/-- Any cofinal choice of stages has the same completion, including cofinal prime stages. -/
theorem pairedEta_partial_sums_tendsto_of_cofinal {z : ℂ} (hpos : 0 < z.re)
    (stages : ℕ → ℕ) (hcofinal : Tendsto stages atTop atTop) :
    Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (stages k), pairTerm z n) atTop
      (𝓝 (pairedEta z)) :=
  (pairedEta_partial_sums_tendsto hpos).comp hcofinal

#print axioms riemannHypothesis_iff_pairedEta
#print axioms pairedEta_partial_sums_tendsto

end RHSerialization
