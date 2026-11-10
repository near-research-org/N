import OAI.NumberTheory.DirichletL.Detector.MellinScaling

namespace FTM.ProbeCentering

open OAI.SevenEighths.ProbePhysical

theorem scale_change (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z ρ : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (x w z : ℂ) :
    sourceMellinWeight W0 W1 (ρ * X) (Y / ρ) Z x w z =
      (ρ : ℂ) ^ (3 / 2 - z - w) * sourceMellinWeight W0 W1 X Y Z x w z := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold sourceMellinWeight
  rw [Complex.ofReal_mul, Complex.ofReal_div,
    Complex.mul_cpow_ofReal_nonneg hρ.le hX,
    Complex.div_cpow_ofReal_nonneg hY hρ.le]
  simp only [div_eq_mul_inv, ← Complex.cpow_neg]
  have hp : (ρ : ℂ) ^ (1 / 2 - z) * (ρ : ℂ) ^ (-(w - 1)) =
      (ρ : ℂ) ^ (3 / 2 - z - w) := by
    rw [← Complex.cpow_add _ _ hρc]
    congr 1
    ring
  calc
    _ = ((ρ : ℂ) ^ (1 / 2 - z) * (ρ : ℂ) ^ (-(w - 1))) *
        ((X : ℂ) ^ (1 / 2 - z) * (Z : ℂ) ^ (x + z - 1) *
          (Y : ℂ) ^ (w - 1) * Complex.exp ((x + z - 1) ^ 2) *
          mellin (OAI.EisensteinSchwartzPoisson.paperRadialFourier W0) z * mellin W1 w) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [hp]; simp only [div_eq_mul_inv]

theorem centered_weight (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z ρ : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (x w z : ℂ) :
    sourceMellinWeight W0 W1 X Y Z x w z -
        (ρ : ℂ) ^ (-(1 / 3 : ℂ)) *
          sourceMellinWeight W0 W1 (ρ * X) (Y / ρ) Z x w z =
      (1 - (ρ : ℂ) ^ (7 / 6 - z - w)) *
        sourceMellinWeight W0 W1 X Y Z x w z := by
  rw [scale_change W0 W1 X Y Z ρ hX hY hρ]
  rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hρ.ne')]
  rw [show -(1 / 3 : ℂ) + (3 / 2 - z - w) = 7 / 6 - z - w by ring]
  ring

theorem principal_weight_cancelled (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z ρ : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (x : ℂ) :
    sourceMellinWeight W0 W1 X Y Z x 1 (1 / 6) -
        (ρ : ℂ) ^ (-(1 / 3 : ℂ)) *
          sourceMellinWeight W0 W1 (ρ * X) (Y / ρ) Z x 1 (1 / 6) = 0 := by
  rw [centered_weight W0 W1 X Y Z ρ hX hY hρ]
  norm_num

#print axioms scale_change
#print axioms centered_weight
#print axioms principal_weight_cancelled

end FTM.ProbeCentering
