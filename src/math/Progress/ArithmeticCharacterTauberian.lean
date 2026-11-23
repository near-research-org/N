import FTN
import ArithmeticCancellationPNTWiener

/-! A signed bounded-coefficient consequence of the audited Wiener–Ikehara
theorem. The analytic extension hypothesis is a premise of this general
lemma, to be proved separately for each actual FTN character reading. -/
namespace Benchmarks.CharacterTauberian
open Complex Filter Topology Set Finset

noncomputable def zetaRegular (s : ℂ) : ℂ :=
  (riemannZeta s - 1 / (s - 1) / Gammaℝ s) +
    dslope (fun z : ℂ => (Gammaℝ z)⁻¹) 1 s

theorem zetaRegular_continuous : Continuous zetaRegular := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hg : ContinuousAt (dslope (fun z : ℂ => (Gammaℝ z)⁻¹) 1) s := by
    by_cases hs : s = 1
    · subst s
      exact continuousAt_dslope_same.mpr (differentiable_Gammaℝ_inv 1)
    · exact (continuousAt_dslope_of_ne hs).mpr (differentiable_Gammaℝ_inv s).continuousAt
  apply ContinuousAt.add ?_ hg
  by_cases hs : s = 1
  · subst s
    exact (HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div (0 : UnitAddCircle)).continuousAt
  · have hfirst := (differentiableAt_riemannZeta hs).continuousAt
    have hsub : ContinuousAt (fun s : ℂ => (s - 1)⁻¹) s :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs)
    convert hfirst.sub (hsub.mul (differentiable_Gammaℝ_inv s).continuousAt) using 1
    funext z
    simp only [Pi.sub_apply, Pi.mul_apply, div_eq_mul_inv, one_mul]

theorem zetaRegular_eq {s : ℂ} (hs : s ≠ 1) :
    zetaRegular s = riemannZeta s - 1 / (s - 1) := by
  unfold zetaRegular
  rw [dslope_of_ne _ hs]
  simp only [slope_def_field, Gammaℝ_one, inv_one]
  ring

/-- Bounded signed coefficients whose Dirichlet series extends continuously
to Re(s)≥1 have mean zero. Positivity is obtained by shifting by one; it is
not assumed for the signed coefficients. -/
theorem real_cumsum_div_tendsto_zero (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1)
    (G : ℂ → ℂ) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (heq : EqOn G (LSeries (fun n => (f n : ℂ))) {s | 1 < s.re}) :
    Tendsto (fun N : ℕ => Erdos970.cumsum f N / (N : ℝ)) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n => 1 + f n
  have hgpos : 0 ≤ g := by
    intro n
    have h := (abs_le.mp (hf n)).1
    dsimp [g]
    linarith
  have hgnorm (n : ℕ) : ‖(g n : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgpos n)]
    have h := (abs_le.mp (hf n)).2
    dsimp [g]
    linarith
  have hgseries {s : ℂ} (hs : 1 < s.re) :
      LSeriesSummable (fun n => (g n : ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hgnorm n) hs
  have hgsum : ∀ σ : ℝ, 1 < σ →
      Summable (Erdos970.nterm (fun n => (g n : ℂ)) σ) := by
    intro σ hσ
    simpa only [← Erdos970.nterm_eq_norm_term] using
      (hgseries (s := (σ : ℂ)) (by simpa using hσ)).norm
  have hgcheby : Erdos970.cheby (fun n => (g n : ℂ)) := by
    refine ⟨2, fun N => ?_⟩
    calc
      Erdos970.cumsum (fun n => ‖(g n : ℂ)‖) N ≤ ∑ _ ∈ range N, (2 : ℝ) :=
        Finset.sum_le_sum (fun n _ => hgnorm n)
      _ = 2 * N := by simp; ring
  have hbase {s : ℂ} (hs : 1 < s.re) : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
    change LSeries (1 : ℕ → ℂ) s = riemannZeta s
    rw [← ArithmeticFunction.LSeries_zeta_eq]
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hseries {s : ℂ} (hs : 1 < s.re) :
      LSeries (fun n => (g n : ℂ)) s = riemannZeta s + LSeries (fun n => (f n : ℂ)) s := by
    have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp) hs
    have hf1 : LSeriesSummable (fun n => (f n : ℂ)) s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simpa using fun n _ => hf n) hs
    have hfunc : (fun n => (g n : ℂ)) = (fun _ : ℕ => (1 : ℂ)) + (fun n => (f n : ℂ)) := by
      funext n
      simp [g]
    rw [hfunc, LSeries_add h1 hf1, hbase hs]
  have hposExt : ContinuousOn (fun s => zetaRegular s + G s) {s | 1 ≤ s.re} :=
    zetaRegular_continuous.continuousOn.add hG
  have hposEq : EqOn (fun s => zetaRegular s + G s)
      (fun s => LSeries (fun n => (g n : ℂ)) s - (1 : ℂ) / (s - 1)) {s | 1 < s.re} := by
    intro s hs
    dsimp only
    have hs1 : s ≠ 1 := by intro h; simpa [h] using hs
    rw [zetaRegular_eq hs1, heq hs, hseries hs]
    ring
  have ht : Tendsto (fun N : ℕ => Erdos970.cumsum g N / (N : ℝ)) atTop (𝓝 1) :=
    Erdos970.WienerIkeharaTheorem' hgpos hgsum hgcheby hposExt hposEq
  have hsub := ht.sub_const 1
  simp only [sub_self] at hsub
  apply hsub.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [Erdos970.cumsum, g, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp
  ring

end Benchmarks.CharacterTauberian

#print axioms Benchmarks.CharacterTauberian.zetaRegular_continuous
#print axioms Benchmarks.CharacterTauberian.zetaRegular_eq
#print axioms Benchmarks.CharacterTauberian.real_cumsum_div_tendsto_zero
