import GeometryNonlinearEnergyTime
import GeometryNonlinearEnergyCube
import GeometryNonlinearEnergyViscous
import GeometryHigherTimeIntegral
import GeometryHigherTimeMixed

/-! Time differentiation of the actual spatial gradient energy.
All mixed derivatives and derivative/integral interchanges are justified from
the original solution's joint smoothness. No gradient estimate is assumed. -/
open Set Filter MeasureTheory Topology ContDiff InnerProductSpace

namespace Benchmarks.NSHigherTime
open NSViscous (Space basis dissipation)
open NSEnergyCube (cube isCompact_cube)

noncomputable def gradientDensity (v : Space → ℝ → Space) (z : Space × ℝ) : ℝ :=
  (1 / 2 : ℝ) * dissipation (fun y => v y z.2) z.1

noncomputable def gradientEnergy (v : Space → ℝ → Space) (t : ℝ) : ℝ :=
  ∫ x in cube, gradientDensity v (x,t)

theorem gradientEnergy_eq_half_integral (v : Space → ℝ → Space) (t : ℝ) :
    gradientEnergy v t = (1 / 2 : ℝ) * ∫ x in cube, dissipation (fun y => v y t) x := by
  exact integral_const_mul _ _

theorem gradientEnergy_nonneg (v : Space → ℝ → Space) (t : ℝ) :
    0 ≤ gradientEnergy v t := by
  exact integral_nonneg (fun x => mul_nonneg (by norm_num) (NSViscous.dissipation_nonneg _ _))

/-- Spatial periodicity passes to the actual time derivative on an open time
set; this is equality of derivatives of locally equal functions. -/
theorem acceleration_periodic_on {v : Space → ℝ → Space} {S : Set ℝ}
    (hS : IsOpen S) (hp : ∀ t ∈ S, NavierStokes.IsOnePeriodic (fun x => v x t))
    {t : ℝ} (ht : t ∈ S) :
    NavierStokes.IsOnePeriodic (fun x => deriv (v x) t) := by
  intro x i
  have he : (fun s => v (x + EuclideanSpace.single i 1) s) =ᶠ[𝓝 t] (fun s => v x s) := by
    filter_upwards [hS.mem_nhds ht] with s hs
    exact hp s hs x i
  exact he.deriv_eq

/-- Elementary chain rule for the finite sum defining the gradient energy. -/
theorem finite_energy_hasDerivAt {w : Fin 3 → ℝ → Space} {w' : Fin 3 → Space}
    {t : ℝ} (hw : ∀ i, HasDerivAt (w i) (w' i) t) :
    HasDerivAt (fun s => (1/2 : ℝ) * ∑ i : Fin 3, ‖w i s‖ ^ 2)
      (∑ i : Fin 3, inner ℝ (w i t) (w' i)) t := by
  have hh : HasDerivAt (fun s => ∑ i : Fin 3, ‖w i s‖ ^ 2)
      (∑ i : Fin 3, 2 * inner ℝ (w i t) (w' i)) t :=
    HasDerivAt.fun_sum (fun i _ => (hw i).norm_sq)
  have he : (1/2 : ℝ) * (∑ i : Fin 3, 2 * inner ℝ (w i t) (w' i)) =
      ∑ i : Fin 3, inner ℝ (w i t) (w' i) := by
    rw [← Finset.mul_sum]
    ring
  simpa only [he] using hh.const_mul (1/2 : ℝ)

theorem gradientDensity_smooth_on {v : Space → ℝ → Space} {S : Set ℝ}
    (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (fun z : Space × ℝ => v z.1 z.2) (univ ×ˢ S)) :
    ContDiffOn ℝ 1 (gradientDensity v) (univ ×ˢ S) := by
  unfold gradientDensity dissipation
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro i hi
  have hw : ContDiffOn ℝ 1
      (fun z : Space × ℝ => fderiv ℝ (fun y => v y z.2) z.1 (basis i))
      (univ ×ˢ S) :=
    (NSHigherTimeMixed.joint_spatial_derivative_smooth_on hS hv (basis i)).of_le (by simp)
  simpa only [real_inner_self_eq_norm_sq] using hw.inner ℝ hw

/-- The actual gradient energy of a locally smooth field differentiates to
the spatial gradient pairing with its actual time derivative. All assumptions
are local to an arbitrary open time set; no global solution is supplied. -/
theorem gradientEnergy_hasDerivAt_on {v : Space → ℝ → Space} {S : Set ℝ}
    (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (fun z : Space × ℝ => v z.1 z.2) (univ ×ˢ S))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (gradientEnergy v)
      (∫ x in cube, ∑ i : Fin 3,
        inner ℝ (fderiv ℝ (fun y => v y t) x (basis i))
          (fderiv ℝ (fun y => deriv (v y) t) x (basis i))) t := by
  have hF := gradientDensity_smooth_on hS hv
  have hi := integral_hasDerivAt_on hS hF isCompact_cube ht
  have he (x : Space) : NSEnergyTime.partialTime (gradientDensity v) (x,t) =
      ∑ i : Fin 3, inner ℝ (fderiv ℝ (fun y => v y t) x (basis i))
        (fderiv ℝ (fun y => deriv (v y) t) x (basis i)) := by
    have hm := finite_energy_hasDerivAt (fun i : Fin 3 =>
      NSHigherTimeMixed.mixed_hasDerivAt_on hS hv x (basis i) ht)
    change HasDerivAt (fun s => gradientDensity v (x,s)) _ t at hm
    exact (slice_hasDerivAt_on hS hF x ht).unique hm
  have hei : (∫ x in cube, NSEnergyTime.partialTime (gradientDensity v) (x,t)) =
      ∫ x in cube, ∑ i : Fin 3,
        inner ℝ (fderiv ℝ (fun y => v y t) x (basis i))
          (fderiv ℝ (fun y => deriv (v y) t) x (basis i)) :=
    integral_congr_ae (.of_forall he)
  rw [hei] at hi
  exact hi

theorem gradientEnergy_continuousOn {v : Space → ℝ → Space} {S : Set ℝ}
    (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (fun z : Space × ℝ => v z.1 z.2) (univ ×ˢ S)) :
    ContinuousOn (gradientEnergy v) S :=
  fun t ht => (gradientEnergy_hasDerivAt_on hS hv ht).continuousAt.continuousWithinAt

/-- Restriction of the original benchmark's smoothness to positive times
gives the derivative in exactly its one-sided acceleration notation. -/
theorem gradientEnergy_hasDerivAt {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gradientEnergy v)
      (∫ x in cube, ∑ i : Fin 3,
        inner ℝ (fderiv ℝ (fun y => v y t) x (basis i))
          (fderiv ℝ (fun y => derivWithin (v y) (Ici 0) t) x (basis i))) t := by
  have hi := gradientEnergy_hasDerivAt_on isOpen_Ioi
    (NSHigherTimeMixed.joint_smooth h) ht
  have he : (fun y => deriv (v y) t) = (fun y => derivWithin (v y) (Ici 0) t) := by
    funext y
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm
  rw [he] at hi
  exact hi

end Benchmarks.NSHigherTime

#print axioms Benchmarks.NSHigherTime.gradientEnergy_eq_half_integral
#print axioms Benchmarks.NSHigherTime.gradientEnergy_nonneg
#print axioms Benchmarks.NSHigherTime.acceleration_periodic_on
#print axioms Benchmarks.NSHigherTime.finite_energy_hasDerivAt
#print axioms Benchmarks.NSHigherTime.gradientDensity_smooth_on
#print axioms Benchmarks.NSHigherTime.gradientEnergy_hasDerivAt_on
#print axioms Benchmarks.NSHigherTime.gradientEnergy_continuousOn
#print axioms Benchmarks.NSHigherTime.gradientEnergy_hasDerivAt
