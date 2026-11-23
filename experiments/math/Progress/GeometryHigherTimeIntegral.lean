import GeometryNonlinearEnergyTime

/-! Compact spatial differentiation on an arbitrary open time set. This local
version needs no globally existing PDE solution. -/
open Set Filter MeasureTheory Topology ContDiff

namespace Benchmarks.NSHigherTime
open NSEnergyTime (Space partialTime)

theorem slice_hasDerivAt_on {F : Space × ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F (univ ×ˢ S))
    (x : Space) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => F (x,s)) (partialTime F (x,t)) t := by
  have hn : univ ×ˢ S ∈ 𝓝 (x,t) := prod_mem_nhds univ_mem (hS.mem_nhds ht)
  have hd := (hF.contDiffAt hn).differentiableAt (by norm_num)
  simpa [partialTime, Function.comp_def] using! hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

theorem integral_hasDerivAt_on {F : Space × ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hF : ContDiffOn ℝ 1 F (univ ×ˢ S))
    {K : Set Space} (hK : IsCompact K) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => ∫ x in K, F (x,s))
      (∫ x in K, partialTime F (x,t)) t := by
  have hO : IsOpen (univ ×ˢ S : Set (Space × ℝ)) := isOpen_univ.prod hS
  have hD : ContinuousOn (partialTime F) (univ ×ˢ S) :=
    (hF.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hslice (s : ℝ) (hs : s ∈ S) : Continuous (fun x : Space => F (x,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : univ ×ˢ S ∈ 𝓝 (x,s) := prod_mem_nhds univ_mem (hS.mem_nhds hs)
    have hc : ContinuousAt (fun y : Space => (y,s)) x :=
      continuousAt_id.prodMk continuousAt_const
    simpa only [Function.comp_def] using
      (hF.contDiffAt hn).continuousAt.comp (f := fun y : Space => (y,s)) hc
  have hDslice (s : ℝ) (hs : s ∈ S) : Continuous (fun x : Space => partialTime F (x,s)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : univ ×ˢ S ∈ 𝓝 (x,s) := prod_mem_nhds univ_mem (hS.mem_nhds hs)
    have hc : ContinuousAt (fun y : Space => (y,s)) x :=
      continuousAt_id.prodMk continuousAt_const
    simpa only [Function.comp_def] using
      (hD.continuousAt hn).comp (f := fun y : Space => (y,s)) hc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  have hinterval : Icc (t-ε/2) (t+ε/2) ⊆ S := by
    intro s hs
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hsub : K ×ˢ Icc (t-ε/2) (t+ε/2) ⊆ (univ ×ˢ S) := by
    intro z hz
    exact ⟨mem_univ _, hinterval hz.2⟩
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hD.mono hsub)
  have hs : Ioo (t-ε/2) (t+ε/2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ s : ℝ in 𝓝 t,
      AEStronglyMeasurable (fun x : Space => F (x,s)) (volume.restrict K) := by
    filter_upwards [hS.mem_nhds ht] with s hs
    exact (hslice s hs).aestronglyMeasurable
  have hb : ∀ᵐ x : Space ∂volume.restrict K, ∀ s ∈ Ioo (t-ε/2) (t+ε/2),
      ‖partialTime F (x,s)‖ ≤ (fun _ : Space => C) x := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro s hs
    exact hC (x,s) ⟨hx, hs.1.le, hs.2.le⟩
  have hdiff : ∀ᵐ x : Space ∂volume.restrict K, ∀ s ∈ Ioo (t-ε/2) (t+ε/2),
      HasDerivAt (fun r => F (x,r)) (partialTime F (x,s)) s :=
    .of_forall (fun x s hs => slice_hasDerivAt_on hS hF x (hinterval ⟨hs.1.le,hs.2.le⟩))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    ((hslice t ht).continuousOn.integrableOn_compact hK)
    ((hDslice t ht).aestronglyMeasurable) hb
    (continuousOn_const.integrableOn_compact hK) hdiff).2

end Benchmarks.NSHigherTime

#print axioms Benchmarks.NSHigherTime.slice_hasDerivAt_on
#print axioms Benchmarks.NSHigherTime.integral_hasDerivAt_on
