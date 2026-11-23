import NavierStokesDefinitions

/-! A restriction of the same unforced periodic PDE to an open time domain.
This supports local a priori estimates without assuming global existence.
It is not a replacement Millennium target or an added FTN inference rule. -/
open ContDiff Set InnerProductSpace
open scoped Laplacian

namespace Benchmarks.NSHigherLocal
abbrev Space := EuclideanSpace ℝ (Fin 3)

structure Solution (ν : ℝ) (v : Space → ℝ → Space)
    (p : Space → ℝ → ℝ) (S : Set ℝ) : Prop where
  time_open : IsOpen S
  velocity_smooth : ContDiffOn ℝ ∞ (fun z : Space × ℝ => v z.1 z.2) (univ ×ˢ S)
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : Space × ℝ => p z.1 z.2) (univ ×ˢ S)
  velocity_periodic : ∀ t ∈ S, NavierStokes.IsOnePeriodic (fun x => v x t)
  pressure_periodic : ∀ t ∈ S, NavierStokes.IsOnePeriodic (fun x => p x t)
  divergence_free : ∀ t ∈ S, ∀ x, NavierStokes.divergence (fun y => v y t) x = 0
  equation : ∀ t ∈ S, ∀ x,
    deriv (v x) t + fderiv ℝ (fun y => v y t) x (v x t) =
      ν • Δ (fun y => v y t) x - gradient (fun y => p y t) x

theorem Solution.velocity_space_smooth {ν v p S} (h : Solution ν v p S)
    {t : ℝ} (ht : t ∈ S) : ContDiff ℝ ∞ (fun x => v x t) := by
  have hc : ContDiffOn ℝ ∞ (fun x : Space => (x,t)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact contDiffOn_univ.mp (h.velocity_smooth.comp hc (by
    intro x hx
    exact ⟨mem_univ _, ht⟩))

theorem Solution.pressure_space_smooth {ν v p S} (h : Solution ν v p S)
    {t : ℝ} (ht : t ∈ S) : ContDiff ℝ ∞ (fun x => p x t) := by
  have hc : ContDiffOn ℝ ∞ (fun x : Space => (x,t)) univ :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact contDiffOn_univ.mp (h.pressure_smooth.comp hc (by
    intro x hx
    exact ⟨mem_univ _, ht⟩))

/-- Every original benchmark solution restricts to these local hypotheses;
the field equation is unchanged and the initial time is excluded only to use
ordinary derivatives on the open time domain. -/
theorem from_global {ν : ℝ} {u₀ : Space → Space} {v : Space → ℝ → Space}
    {p : Space → ℝ → ℝ}
    (h : NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p) :
    Solution ν v p (Ioi 0) where
  time_open := isOpen_Ioi
  velocity_smooth := h.velocity_smooth.mono (by
    intro z hz
    exact ⟨hz.1, (show (0 : ℝ) < z.2 from hz.2).le⟩)
  pressure_smooth := h.pressure_smooth.mono (by
    intro z hz
    exact ⟨hz.1, (show (0 : ℝ) < z.2 from hz.2).le⟩)
  velocity_periodic := fun t ht => h.isOnePeriodic_velocity t ht.le
  pressure_periodic := fun t ht => h.isOnePeriodic_pressure t ht.le
  divergence_free := fun t ht x => h.div_free x t ht.le
  equation := by
    intro t ht x
    have he := h.navier_stokes x t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he
    simpa using he

end Benchmarks.NSHigherLocal

#print axioms Benchmarks.NSHigherLocal.Solution.velocity_space_smooth
#print axioms Benchmarks.NSHigherLocal.Solution.pressure_space_smooth
#print axioms Benchmarks.NSHigherLocal.from_global
