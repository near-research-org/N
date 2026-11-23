import GeometryNonlinearPointwise
import GeometryNonlinearEnergyViscous
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual space/time derivative commutation for the benchmark velocity.
All regularity is extracted from the original joint smoothness requirement.
Positive time is used so both derivative directions are interior directions. -/
open Set Filter Topology ContDiff

namespace Benchmarks.NSHigherTimeMixed

abbrev Space := EuclideanSpace ℝ (Fin 3)
def joint (v : Space → ℝ → Space) (z : Space × ℝ) : Space := v z.1 z.2
noncomputable def directional (v : Space → ℝ → Space)
    (w : Space × ℝ) (z : Space × ℝ) : Space := fderiv ℝ (joint v) z w

variable {ν : ℝ} {u₀ : Space → Space} {f v : Space → ℝ → Space}
  {p : Space → ℝ → ℝ}

theorem joint_smooth (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p) :
    ContDiffOn ℝ ∞ (joint v) (univ ×ˢ Ioi 0) :=
  h.velocity_smooth.mono (Set.prod_mono Subset.rfl Ioi_subset_Ici_self)

theorem joint_smoothAt (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x : Space) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ (joint v) (x,t) :=
  (joint_smooth h).contDiffAt (prod_mem_nhds univ_mem (Ioi_mem_nhds ht))

theorem directional_smooth (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (w : Space × ℝ) : ContDiffOn ℝ ∞ (directional v w) (univ ×ˢ Ioi 0) :=
  ((joint_smooth h).fderiv_of_isOpen (isOpen_univ.prod isOpen_Ioi) (by simp)).clm_apply
    contDiffOn_const

theorem space_derivative_eq (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x e : Space) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun y => v y t) x e = directional v (e,0) (x,t) := by
  have hi : HasFDerivAt (fun y : Space => (y,t))
      ((ContinuousLinearMap.id ℝ Space).prod 0) x := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
  have hd := ((joint_smoothAt h x ht).differentiableAt (by simp)).hasFDerivAt.comp x hi
  simpa [joint, directional, Function.comp_def] using congrArg (fun L => L e) hd.fderiv

theorem time_derivative_eq (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x : Space) {t : ℝ} (ht : 0 < t) :
    derivWithin (v x) (Ici 0) t = directional v (0,1) (x,t) := by
  have hd := ((joint_smoothAt h x ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [joint, directional, Function.comp_def] using
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

/-- The actual spatial derivative, not an assumed derivative field, is jointly smooth. -/
theorem joint_spatial_derivative_smooth
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p) (e : Space) :
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => fderiv ℝ (fun y => v y z.2) z.1 e)
      (univ ×ˢ Ioi 0) := by
  apply (directional_smooth h (e,0)).congr
  intro z hz
  exact space_derivative_eq h z.1 e hz.2

theorem directional_fderiv (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x : Space) {t : ℝ} (ht : 0 < t) (w a : Space × ℝ) :
    fderiv ℝ (directional v w) (x,t) a =
      fderiv ℝ (fderiv ℝ (joint v)) (x,t) a w := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (joint v)) (x,t) :=
    (joint_smoothAt h x ht).fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (joint v)) (x,t) :=
    hc.differentiableAt (by norm_num)
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-! The same statements on an arbitrary open time set need no global-solution
premise. This is the form used by estimates on a solution's existence interval. -/

theorem joint_smoothAt_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x : Space) {t : ℝ} (ht : t ∈ S) : ContDiffAt ℝ ∞ (joint v) (x,t) :=
  hv.contDiffAt (prod_mem_nhds univ_mem (hS.mem_nhds ht))

theorem directional_smooth_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S)) (w : Space × ℝ) :
    ContDiffOn ℝ ∞ (directional v w) (univ ×ˢ S) :=
  (hv.fderiv_of_isOpen (isOpen_univ.prod hS) (by simp)).clm_apply contDiffOn_const

theorem space_derivative_eq_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x e : Space) {t : ℝ} (ht : t ∈ S) :
    fderiv ℝ (fun y => v y t) x e = directional v (e,0) (x,t) := by
  have hi : HasFDerivAt (fun y : Space => (y,t))
      ((ContinuousLinearMap.id ℝ Space).prod 0) x := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
  have hd := ((joint_smoothAt_on hS hv x ht).differentiableAt (by simp)).hasFDerivAt.comp x hi
  simpa [joint, directional, Function.comp_def] using congrArg (fun L => L e) hd.fderiv

theorem time_derivative_eq_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x : Space) {t : ℝ} (ht : t ∈ S) :
    deriv (v x) t = directional v (0,1) (x,t) := by
  have hd := ((joint_smoothAt_on hS hv x ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [joint, directional, Function.comp_def] using hd.deriv

theorem joint_spatial_derivative_smooth_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S)) (e : Space) :
    ContDiffOn ℝ ∞ (fun z : Space × ℝ => fderiv ℝ (fun y => v y z.2) z.1 e)
      (univ ×ˢ S) := by
  apply (directional_smooth_on hS hv (e,0)).congr
  intro z hz
  exact space_derivative_eq_on hS hv z.1 e hz.2

theorem time_derivative_space_smooth_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S)) {t : ℝ} (ht : t ∈ S) :
    ContDiff ℝ ∞ (fun x => deriv (v x) t) := by
  have he : (fun x => deriv (v x) t) = (fun x => directional v (0,1) (x,t)) :=
    funext (fun x => time_derivative_eq_on hS hv x ht)
  rw [he]
  apply contDiffOn_univ.mp
  exact (directional_smooth_on hS hv (0,1)).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x hx => ⟨mem_univ _, ht⟩)

theorem directional_fderiv_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x : Space) {t : ℝ} (ht : t ∈ S) (w a : Space × ℝ) :
    fderiv ℝ (directional v w) (x,t) a =
      fderiv ℝ (fderiv ℝ (joint v)) (x,t) a w := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ (joint v)) (x,t) :=
    (joint_smoothAt_on hS hv x ht).fderiv_right (by simp)
  have hd := hc.differentiableAt (by norm_num)
  unfold directional
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem acceleration_space_derivative_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x e : Space) {t : ℝ} (ht : t ∈ S) :
    fderiv ℝ (fun y => deriv (v y) t) x e =
      fderiv ℝ (fderiv ℝ (joint v)) (x,t) (e,0) (0,1) := by
  have he : (fun y => deriv (v y) t) = (fun y => directional v (0,1) (y,t)) :=
    funext (fun y => time_derivative_eq_on hS hv y ht)
  rw [he]
  have hd : DifferentiableAt ℝ (directional v (0,1)) (x,t) :=
    ((directional_smooth_on hS hv (0,1)).contDiffAt
    (prod_mem_nhds univ_mem (hS.mem_nhds ht))).differentiableAt (by simp)
  have hi : HasFDerivAt (fun y : Space => (y,t))
      ((ContinuousLinearMap.id ℝ Space).prod 0) x := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
  have hh := hd.hasFDerivAt.comp x hi
  calc
    fderiv ℝ (fun y => directional v (0,1) (y,t)) x e =
        fderiv ℝ (directional v (0,1)) (x,t) (e,0) := by
      simpa [Function.comp_def] using congrArg (fun L => L e) hh.fderiv
    _ = _ := directional_fderiv_on hS hv x ht _ _

/-- Mixed derivatives commute for the actual spatial and temporal readings,
with no derivative field or commutation identity supplied as a premise. -/
theorem mixed_hasDerivAt_on {S : Set ℝ} (hS : IsOpen S)
    (hv : ContDiffOn ℝ ∞ (joint v) (univ ×ˢ S))
    (x e : Space) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => fderiv ℝ (fun y => v y s) x e)
      (fderiv ℝ (fun y => deriv (v y) t) x e) t := by
  have hd : DifferentiableAt ℝ (directional v (e,0)) (x,t) :=
    ((directional_smooth_on hS hv (e,0)).contDiffAt
    (prod_mem_nhds univ_mem (hS.mem_nhds ht))).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hh' : HasDerivAt (fun s => directional v (e,0) (x,s))
      (fderiv ℝ (directional v (e,0)) (x,t) (0,1)) t := by
    simpa [Function.comp_def] using! hh
  rw [directional_fderiv_on hS hv x ht] at hh'
  have he : (fun s => fderiv ℝ (fun y => v y s) x e) =ᶠ[𝓝 t]
      (fun s => directional v (e,0) (x,s)) := by
    filter_upwards [hS.mem_nhds ht] with s hs
    exact space_derivative_eq_on hS hv x e hs
  have hm := hh'.congr_of_eventuallyEq he
  rw [acceleration_space_derivative_on hS hv x e ht]
  convert hm using 1
  exact ((joint_smoothAt_on hS hv x ht).isSymmSndFDerivAt (by simp)).eq (e,0) (0,1)

theorem mixed_hasDerivAt
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    (x e : Space) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => fderiv ℝ (fun y => v y s) x e)
      (fderiv ℝ (fun y => derivWithin (v y) (Ici 0) t) x e) t := by
  have he : (fun y => derivWithin (v y) (Ici 0) t) = (fun y => deriv (v y) t) := by
    funext y
    rw [time_derivative_eq h y ht, time_derivative_eq_on isOpen_Ioi (joint_smooth h) y ht]
  rw [he]
  exact mixed_hasDerivAt_on isOpen_Ioi (joint_smooth h) x e ht

end Benchmarks.NSHigherTimeMixed

#print axioms Benchmarks.NSHigherTimeMixed.space_derivative_eq
#print axioms Benchmarks.NSHigherTimeMixed.time_derivative_eq
#print axioms Benchmarks.NSHigherTimeMixed.joint_spatial_derivative_smooth
#print axioms Benchmarks.NSHigherTimeMixed.directional_fderiv
#print axioms Benchmarks.NSHigherTimeMixed.joint_spatial_derivative_smooth_on
#print axioms Benchmarks.NSHigherTimeMixed.time_derivative_space_smooth_on
#print axioms Benchmarks.NSHigherTimeMixed.mixed_hasDerivAt_on
#print axioms Benchmarks.NSHigherTimeMixed.mixed_hasDerivAt
