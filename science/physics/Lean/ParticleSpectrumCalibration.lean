import FTN

/-! The additive mass offset in spectrum.py can be fitted exactly once the
remaining parameters are fixed. This proves which part of the fitting step is
supplied by observations; it is not an FTN determination of an energy zero. -/
namespace Physics.ParticleSpectrum.Calibration
open Finset

noncomputable def loss {ι : Type*} [Fintype ι] (weight residual : ι → ℝ) (C : ℝ) : ℝ :=
  ∑ i, weight i * (residual i + C)^2

theorem loss_difference {ι : Type*} [Fintype ι]
    (weight residual : ι → ℝ) (C b : ℝ)
    (h : ∑ i, weight i * (residual i + b) = 0) :
    loss weight residual C = loss weight residual b +
      (C-b)^2 * ∑ i, weight i := by
  unfold loss
  calc
    ∑ i, weight i * (residual i + C)^2 =
        ∑ i, (weight i * (residual i+b)^2 +
          2*(C-b)*(weight i*(residual i+b)) + (C-b)^2*weight i) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, weight i*(residual i+b)^2) +
        2*(C-b)*(∑ i, weight i*(residual i+b)) + (C-b)^2*(∑ i, weight i) := by
      simp only [sum_add_distrib, mul_sum]
    _ = _ := by rw [h]; ring

noncomputable def bestOffset {ι : Type*} [Fintype ι]
    (weight residual : ι → ℝ) : ℝ := -(∑ i, weight i*residual i)/(∑ i, weight i)

theorem bestOffset_normal {ι : Type*} [Fintype ι]
    (weight residual : ι → ℝ) (h : (∑ i, weight i) ≠ 0) :
    ∑ i, weight i*(residual i + bestOffset weight residual) = 0 := by
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  unfold bestOffset
  field_simp
  <;> ring

theorem fitted_offset_minimizes {ι : Type*} [Fintype ι]
    (weight residual : ι → ℝ) (h : 0 < ∑ i, weight i) (C : ℝ) :
    loss weight residual (bestOffset weight residual) ≤ loss weight residual C := by
  rw [loss_difference weight residual C _ (bestOffset_normal weight residual (ne_of_gt h))]
  have := mul_nonneg (sq_nonneg (C-bestOffset weight residual)) h.le
  linarith

theorem fitted_offset_unique {ι : Type*} [Fintype ι]
    (weight residual : ι → ℝ) (h : 0 < ∑ i, weight i) (C : ℝ)
    (heq : loss weight residual C = loss weight residual (bestOffset weight residual)) :
    C = bestOffset weight residual := by
  rw [loss_difference weight residual C _ (bestOffset_normal weight residual (ne_of_gt h))] at heq
  have hz : (C-bestOffset weight residual)^2 * (∑ i, weight i) = 0 := by linarith
  have hs : (C-bestOffset weight residual)^2 = 0 :=
    (mul_eq_zero.mp hz).resolve_right (ne_of_gt h)
  nlinarith

/-- These are exactly the relative-error weights and unshifted residuals in
the old fit, ((mass+C-observed)/observed)^2. -/
theorem relative_loss_term (mass observed C : ℝ) :
    ((mass+C-observed)/observed)^2 =
      (1/observed^2) * ((mass-observed)+C)^2 := by
  ring

end Physics.ParticleSpectrum.Calibration

#print axioms Physics.ParticleSpectrum.Calibration.loss_difference
#print axioms Physics.ParticleSpectrum.Calibration.fitted_offset_minimizes
#print axioms Physics.ParticleSpectrum.Calibration.fitted_offset_unique
#print axioms Physics.ParticleSpectrum.Calibration.relative_loss_term
