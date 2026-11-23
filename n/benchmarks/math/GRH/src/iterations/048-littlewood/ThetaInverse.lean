import ThetaReciprocal
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# The holomorphic reciprocal on a zero-free half-plane

Generalized from `rh/iterations/019-generating-notches/formal/ZetaInverse.lean`.
The reciprocal has value zero at the pole and subpower growth uniformly on
closed half-planes to the right of `θ`.
-/

open Complex Metric Set

namespace Littlewood

/-- The analytically extended reciprocal of `ζ`. -/
noncomputable def zetaInv (s : ℂ) : ℂ := (s - 1) * (riemannZeta₁ s)⁻¹

theorem zetaInv_eq {s : ℂ} (hs : s ≠ 1) : zetaInv s = (riemannZeta s)⁻¹ :=
  (inv_riemannZeta_eq_sub_mul_of_ne_one hs).symm

theorem zetaInv_one : zetaInv 1 = 0 := by simp [zetaInv]

theorem riemannZeta₁_ne_zero {θ : ℝ}
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {s : ℂ} (hs : θ < s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, riemannZeta₁_one]
    exact one_ne_zero
  · intro h0
    have hz := riemannZeta_eq_inv_sub_mul h1
    rw [h0, mul_zero] at hz
    exact hnz s hs h1 hz

theorem differentiableOn_zetaInv {θ : ℝ}
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) : DifferentiableOn ℂ zetaInv {s : ℂ | θ < s.re} := by
  intro s hs
  have h1 : DifferentiableAt ℂ (fun s : ℂ => s - 1) s := differentiableAt_id.sub_const 1
  have h2 : DifferentiableAt ℂ (fun s => (riemannZeta₁ s)⁻¹) s :=
    differentiable_riemannZeta₁.differentiableAt.inv (riemannZeta₁_ne_zero hnz hs)
  exact (h1.mul h2).differentiableWithinAt

theorem continuousOn_zetaInv {θ : ℝ}
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) : ContinuousOn zetaInv {s : ℂ | θ < s.re} :=
  (differentiableOn_zetaInv hnz).continuousOn

/-- Right of `3/2`, at every height, `ζ` and `1/ζ` are bounded (Euler logarithm). -/
theorem zeta_bound_right : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 3 / 2 ≤ s.re →
    ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ B := by
  obtain ⟨A, hA1, hAb⟩ := norm_eulerLog_le
  refine ⟨2 * Real.exp A, by positivity, ?_⟩
  intro s hs
  have hE := exp_eulerLog (s := s) (by linarith)
  have hb := hAb s hs
  rw [← hE, ← Complex.exp_neg, Complex.norm_exp, Complex.norm_exp]
  have h1 : (eulerLog s).re ≤ A := (Complex.re_le_norm _).trans hb
  have h2 : (-eulerLog s).re ≤ A := by
    rw [Complex.neg_re]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hb)
  have e1 := Real.exp_le_exp.mpr h1
  have e2 := Real.exp_le_exp.mpr h2
  linarith

/-- The large-height bound on the whole half-plane `Re s ≥ σ₀`. -/
theorem zeta_subpower_halfplane {θ σ₀ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hσ₀ : θ < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → 3 ≤ |s.im| →
      ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
  obtain ⟨D, hD, h⟩ := zeta_subpower hθ hθ1 hnz hσ₀ hε
  obtain ⟨B, hB, hR⟩ := zeta_bound_right
  refine ⟨max D B, lt_max_of_lt_left hD, ?_⟩
  intro s hs ht
  have hpow : 1 ≤ (3 + |s.im|) ^ ε :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  have hmax : 0 ≤ max D B := le_trans hD.le (le_max_left _ _)
  by_cases h2 : s.re ≤ 2
  · exact (h s hs h2 ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · calc ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ B := hR s (by linarith)
      _ ≤ max D B := le_max_right _ _
      _ ≤ max D B * (3 + |s.im|) ^ ε := le_mul_of_one_le_right hmax hpow

/-- On the compact rectangle `σ₀ ≤ Re s ≤ 2`, `|Im s| ≤ 3` (which contains `s = 1`), the extended
reciprocal is bounded. -/
theorem zetaInv_bound_rect {θ σ₀ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hσ₀ : θ < σ₀) :
    ∃ B : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → ‖zetaInv s‖ ≤ B := by
  let K : Set ℂ := {s | σ₀ ≤ s.re} ∩ ({s | s.re ≤ 2} ∩ {s | |s.im| ≤ 3})
  have hclosed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨5, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [Set.mem_ofPred_eq] at h1 h2 h3
    rw [mem_closedBall, dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at hn
    linarith
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont : ContinuousOn zetaInv K :=
    (continuousOn_zetaInv hnz).mono (fun s hs => lt_of_lt_of_le hσ₀ hs.1)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨B, fun s h1 h2 h3 => hB s ⟨h1, h2, h3⟩⟩

/-- **The extended reciprocal grows slower than any power of the height on `Re s ≥ σ₀ > θ`.**
This covers every vertical line and every horizontal segment a Perron contour shift uses. -/
theorem zetaInv_subpower {θ σ₀ : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hnz : ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (hσ₀ : θ < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → ‖zetaInv s‖ ≤ D * (3 + |s.im|) ^ ε := by
  obtain ⟨D, hD, hhigh⟩ := zeta_subpower_halfplane hθ hθ1 hnz hσ₀ hε
  obtain ⟨B, hB, hR⟩ := zeta_bound_right
  obtain ⟨B', hrect⟩ := zetaInv_bound_rect hθ hnz hσ₀
  set K : ℝ := max D (max B B') with hK_def
  have hK : 0 < K := lt_max_of_lt_left hD
  refine ⟨K, hK, ?_⟩
  intro s hs
  have hpow : 1 ≤ (3 + |s.im|) ^ ε :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  have hKD : D ≤ K := le_max_left _ _
  have hKB : B ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKB' : B' ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases ht : 3 ≤ |s.im|
  · have hs1 : s ≠ 1 := by
      intro h
      rw [h] at ht
      simp at ht
      linarith
    rw [zetaInv_eq hs1]
    have h := hhigh s hs ht
    calc ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
          linarith [norm_nonneg (riemannZeta s)]
      _ ≤ K * (3 + |s.im|) ^ ε := mul_le_mul_of_nonneg_right hKD (by positivity)
  · push Not at ht
    by_cases h2 : s.re ≤ 2
    · calc ‖zetaInv s‖ ≤ B' := hrect s hs h2 ht.le
        _ ≤ K := hKB'
        _ ≤ K * (3 + |s.im|) ^ ε := le_mul_of_one_le_right hK.le hpow
    · have hs1 : s ≠ 1 := by
        intro h
        rw [h] at h2
        norm_num at h2
      rw [zetaInv_eq hs1]
      calc ‖(riemannZeta s)⁻¹‖ ≤ B := by
            linarith [hR s (by linarith), norm_nonneg (riemannZeta s)]
        _ ≤ K := hKB
        _ ≤ K * (3 + |s.im|) ^ ε := le_mul_of_one_le_right hK.le hpow

#print axioms differentiableOn_zetaInv
#print axioms zetaInv_subpower

end Littlewood
