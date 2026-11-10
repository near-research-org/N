import Mathlib

/-! **119: Rouché, light version (from the maximum modulus principle).**
If f, g are holomorphic near a closed disk, |f − g| < |g| on its boundary circle and g vanishes
somewhere inside, then f vanishes somewhere in the closed disk. -/

namespace N.Recurrence

open Complex Metric

/-- |w − 1| < |w| forces Re w > 1/2. -/
lemma re_gt_half_of {w : ℂ} (h : ‖w - 1‖ < ‖w‖) : 1 / 2 < w.re := by
  have h1 : ‖w - 1‖ ^ 2 < ‖w‖ ^ 2 := by
    have := norm_nonneg (w - 1); nlinarith
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h1
  simp at h1
  nlinarith

theorem rouche_light {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) (hg : DifferentiableOn ℂ g (closedBall c r))
    (hbd : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖g z‖)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball c r) (hgz : g z₀ = 0) :
    ∃ z ∈ closedBall c r, f z = 0 := by
  by_contra hne
  push Not at hne
  -- φ = g/f is holomorphic on the closed disk
  set φ : ℂ → ℂ := fun z => g z / f z
  have hφ : DifferentiableOn ℂ φ (closedBall c r) := hg.div hf hne
  set ψ : ℂ → ℂ := fun z => cexp (-φ z)
  have hψ : DiffContOnCl ℂ ψ (ball c r) := by
    have hd : DifferentiableOn ℂ ψ (closedBall c r) := (hφ.neg).cexp
    refine ⟨hd.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball c hr.ne']
    exact hd.continuousOn
  -- on the circle, Re φ > 1/2, so |ψ| ≤ e^{-1/2}
  have hbound : ∀ z ∈ frontier (ball c r), ‖ψ z‖ ≤ Real.exp (-(1 / 2)) := by
    intro z hz
    rw [frontier_ball c hr.ne'] at hz
    have hfz : f z ≠ 0 := hne z (sphere_subset_closedBall hz)
    have hrel : ‖φ z - 1‖ < ‖φ z‖ := by
      have : φ z - 1 = -(f z - g z) / f z := by simp only [φ]; field_simp; ring
      rw [this, norm_div, norm_neg]
      show ‖f z - g z‖ / ‖f z‖ < ‖g z / f z‖
      rw [norm_div]
      exact div_lt_div_of_pos_right (hbd z hz) (norm_pos_iff.mpr hfz)
    have hre := re_gt_half_of hrel
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [neg_re]
    linarith
  -- maximum modulus: the same bound inside, in particular at z₀
  have hin := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hψ hbound
    (subset_closure hz₀)
  have hφ0 : φ z₀ = 0 := by simp only [φ, hgz, zero_div]
  simp only [ψ, hφ0, neg_zero, Complex.exp_zero, norm_one] at hin
  have : Real.exp (-(1 / 2)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

#print axioms rouche_light

end N.Recurrence
