import NavierStokesDefinitions

open scoped EuclideanGeometry

/-- Unforced, three-dimensional global smoothness with bounded energy. This
requires a smooth solution for every admissible datum, with no surgery. -/
theorem Benchmarks.navier_stokes_R3 :
    ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)),
      NavierStokes.InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  done

#print axioms Benchmarks.navier_stokes_R3
