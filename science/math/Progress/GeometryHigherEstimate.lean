import GeometryHigherStretching
import GeometryNonlinearEnergyCube

/-! Integrated control of the actual cubic gradient interaction. The required
compression/strain bound remains explicit, not a consequence of kinetic energy. -/
open MeasureTheory ContDiff

namespace Benchmarks.NSHigher
open NSViscous (Space dissipation)
open NSEnergyCube (cube measurableSet_cube continuous_integrableOn_cube)

theorem integral_neg_cubic_le {u : Space → Space} (hu : ContDiff ℝ 1 u)
    {K : ℝ} (hK : ∀ x ∈ cube, CompressionBound (fderiv ℝ u x) K) :
    -(∫ x in cube, cubicStretch u x) ≤ K * ∫ x in cube, dissipation u x := by
  have hc := continuous_integrableOn_cube (cubicStretch_continuous hu)
  have hd := continuous_integrableOn_cube (NSViscous.dissipation_continuous hu)
  have he := setIntegral_mono_on hc.neg (hd.const_mul K) measurableSet_cube
    (fun x hx => neg_cubicStretch_le (hK x hx))
  simpa only [Pi.neg_apply, integral_neg, integral_const_mul] using he

theorem integral_neg_cubic_le_of_strain_norm {u : Space → Space}
    (hu : ContDiff ℝ 1 u) {K : ℝ}
    (hK : ∀ x ∈ cube, ‖strain (fderiv ℝ u x)‖ ≤ K) :
    -(∫ x in cube, cubicStretch u x) ≤ K * ∫ x in cube, dissipation u x :=
  integral_neg_cubic_le hu (fun x hx => compressionBound_of_strain_norm (hK x hx))

/-- Purely skew-adjoint local derivatives contribute no cubic gradient work.
Actual NS fields need not have this property. -/
theorem cubicStretch_eq_zero_of_strain_zero {u : Space → Space} {x : Space}
    (h : strain (fderiv ℝ u x) = 0) : cubicStretch u x = 0 := by
  have hb := cubicStretch_abs_le u x
  rw [h, norm_zero, zero_mul] at hb
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))

end Benchmarks.NSHigher

#print axioms Benchmarks.NSHigher.integral_neg_cubic_le
#print axioms Benchmarks.NSHigher.integral_neg_cubic_le_of_strain_norm
#print axioms Benchmarks.NSHigher.cubicStretch_eq_zero_of_strain_zero
