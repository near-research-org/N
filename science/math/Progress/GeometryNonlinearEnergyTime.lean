import NavierStokesDefinitions
import GeometryNonlinearPointwise
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of a compact spatial energy integral, proved from joint
smoothness and a compact uniform derivative bound. No derivative/integral
interchange is assumed. The result applies at every strictly positive time. -/
open Set Filter MeasureTheory Topology ContDiff

namespace Benchmarks.NSEnergyTime

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def partialTime (F : Space × ℝ → ℝ) (z : Space × ℝ) : ℝ :=
  fderiv ℝ F z (0, 1)

theorem slice_hasDerivAt {F : Space × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ Ioi 0)) (x : Space) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => F (x, s)) (partialTime F (x,t)) t := by
  have hn : univ ×ˢ Ioi 0 ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (Ioi_mem_nhds ht)
  have hd := (hF.contDiffAt hn).differentiableAt (by norm_num)
  simpa [partialTime, Function.comp_def] using! hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

theorem integral_hasDerivAt {F : Space × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ Ioi 0))
    {K : Set Space} (hK : IsCompact K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in K, F (x,s))
      (∫ x in K, partialTime F (x,t)) t := by
  have hO : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (Space × ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hD : ContinuousOn (partialTime F) (univ ×ˢ Ioi 0) :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hslice (s : ℝ) (hs : 0 < s) : Continuous (fun x : Space => F (x,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : univ ×ˢ Ioi 0 ∈ 𝓝 (x,s) := prod_mem_nhds univ_mem (Ioi_mem_nhds hs)
    have hc : ContinuousAt (fun y : Space => (y,s)) x := continuousAt_id.prodMk continuousAt_const
    have ho : ContinuousAt F (x,s) := (hF.contDiffAt hn).continuousAt
    simpa only [Function.comp_def] using ho.comp (f := fun y : Space => (y,s)) hc
  have hDslice (s : ℝ) (hs : 0 < s) : Continuous (fun x : Space => partialTime F (x,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : univ ×ˢ Ioi 0 ∈ 𝓝 (x,s) := prod_mem_nhds univ_mem (Ioi_mem_nhds hs)
    have hc : ContinuousAt (fun y : Space => (y,s)) x := continuousAt_id.prodMk continuousAt_const
    have ho : ContinuousAt (partialTime F) (x,s) := hD.continuousAt hn
    simpa only [Function.comp_def] using ho.comp (f := fun y : Space => (y,s)) hc
  have hsub : K ×ˢ Icc (t/2) (t+1) ⊆ (univ ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change 0 < z.2
    have := hz.2.1
    linarith
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hD.mono hsub)
  have hs : Ioo (t/2) (t+1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ s : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun x : Space => F (x,s)) (volume.restrict K) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hslice s hs).aestronglyMeasurable
  have hb : ∀ᵐ x : Space ∂volume.restrict K, ∀ s ∈ Ioo (t/2) (t+1),
      ‖partialTime F (x,s)‖ ≤ (fun _ : Space => C) x := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro s hs
    exact hC (x,s) ⟨hx, hs.1.le, hs.2.le⟩
  have hdiff : ∀ᵐ x : Space ∂volume.restrict K, ∀ s ∈ Ioo (t/2) (t+1),
      HasDerivAt (fun r => F (x,r)) (partialTime F (x,s)) s := by
    exact .of_forall (fun x s hs => slice_hasDerivAt hF x (by have := hs.1; linarith))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    ((hslice t ht).continuousOn.integrableOn_compact hK)
    ((hDslice t ht).aestronglyMeasurable) hb
    (continuousOn_const.integrableOn_compact hK) hdiff).2

/-- The actual benchmark's joint smoothness justifies differentiating kinetic
energy on every compact spatial region at every positive time. -/
theorem ns_energy_hasDerivAt {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {K : Set Space} (hK : IsCompact K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in K, NSNonlinear.energyDensity (fun y => v y s) x)
      (∫ x in K, inner ℝ (v x t) (derivWithin (v x) (Ici 0) t)) t := by
  let F : Space × ℝ → ℝ := fun z => NSNonlinear.energyDensity (fun y => v y z.2) z.1
  have hFclosed : ContDiffOn ℝ 1 F (univ ×ˢ Ici 0) := by
    change ContDiffOn ℝ 1 (fun z : Space × ℝ => (1/2 : ℝ) * inner ℝ (v z.1 z.2) (v z.1 z.2)) _
    have hv1 : ContDiffOn ℝ 1 (fun z : Space × ℝ => v z.1 z.2) (univ ×ˢ Ici 0) :=
      h.velocity_smooth.of_le (by norm_num)
    exact contDiffOn_const.mul (hv1.inner ℝ hv1)
  have hF : ContDiffOn ℝ 1 F (univ ×ˢ Ioi 0) := hFclosed.mono (Set.prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hi := integral_hasDerivAt hF hK ht
  have he (x : Space) : partialTime F (x,t) =
      inner ℝ (v x t) (derivWithin (v x) (Ici 0) t) := by
    have hd := (slice_hasDerivAt hF x ht).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 t ht.le)
    calc
      partialTime F (x,t) = derivWithin (fun s => F (x,s)) (Ici 0) t := hd.symm
      _ = inner ℝ (v x t) (derivWithin (v x) (Ici 0) t) :=
        NSNonlinear.energy_time_derivative h x ht.le
  have hei : (∫ x in K, partialTime F (x,t)) =
      ∫ x in K, inner ℝ (v x t) (derivWithin (v x) (Ici 0) t) :=
    integral_congr_ae (.of_forall he)
  rw [hei] at hi
  exact hi

/-- Compact spatial integration preserves continuity all the way to initial
time. The uniform majorant is obtained on a compact time slab, not assumed. -/
theorem integral_continuousOn {F : Space × ℝ → ℝ}
    (hF : ContinuousOn F (univ ×ˢ Ici 0))
    {K : Set Space} (hK : IsCompact K) :
    ContinuousOn (fun s => ∫ x in K, F (x,s)) (Ici 0) := by
  have hslice (s : ℝ) (hs : 0 ≤ s) : Continuous (fun x : Space => F (x,s)) := by
    apply continuousOn_univ.mp
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨mem_univ _, hs⟩)
  have htime (x : Space) : ContinuousOn (fun s => F (x,s)) (Ici 0) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨mem_univ _, hs⟩)
  intro t ht
  have hsub : K ×ˢ Icc 0 (t+1) ⊆ (univ ×ˢ Ici (0:ℝ)) := by
    intro z hz
    exact ⟨mem_univ _, hz.2.1⟩
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hF.mono hsub)
  have hm : ∀ᶠ s : ℝ in 𝓝[Ici 0] t,
      AEStronglyMeasurable (fun x : Space => F (x,s)) (volume.restrict K) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hslice s hs).aestronglyMeasurable
  have hnear : ∀ᶠ s : ℝ in 𝓝[Ici 0] t, s < t+1 := by
    have he : ∀ᶠ s : ℝ in 𝓝 t, s < t+1 := Iio_mem_nhds (by linarith)
    exact he.filter_mono nhdsWithin_le_nhds
  have hb : ∀ᶠ s : ℝ in 𝓝[Ici 0] t, ∀ᵐ x : Space ∂volume.restrict K,
      ‖F (x,s)‖ ≤ (fun _ : Space => C) x := by
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hst
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC (x,s) ⟨hx, hs, hst.le⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun _ : Space => C)
    hm hb (continuousOn_const.integrableOn_compact hK)
    (.of_forall (fun x => htime x t ht))

/-- In particular, every actual smooth solution has continuous compact-region
kinetic energy on the full closed time interval, including time zero. -/
theorem ns_energy_continuousOn {ν : ℝ} {u₀ : Space → Space}
    {f v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothness ν u₀ f v p)
    {K : Set Space} (hK : IsCompact K) :
    ContinuousOn (fun s => ∫ x in K, NSNonlinear.energyDensity (fun y => v y s) x) (Ici 0) := by
  apply integral_continuousOn (F := fun z : Space × ℝ =>
    NSNonlinear.energyDensity (fun y => v y z.2) z.1) (K := K) _ hK
  change ContinuousOn (fun z : Space × ℝ => (1/2 : ℝ) * inner ℝ (v z.1 z.2) (v z.1 z.2)) _
  exact continuousOn_const.mul (h.velocity_smooth.continuousOn.inner h.velocity_smooth.continuousOn)

end Benchmarks.NSEnergyTime

#print axioms Benchmarks.NSEnergyTime.integral_hasDerivAt
#print axioms Benchmarks.NSEnergyTime.ns_energy_hasDerivAt
#print axioms Benchmarks.NSEnergyTime.integral_continuousOn
#print axioms Benchmarks.NSEnergyTime.ns_energy_continuousOn
