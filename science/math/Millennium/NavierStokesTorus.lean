import NavierStokesDefinitions

open scoped EuclideanGeometry

/-- The independent periodic, unforced global smoothness target. -/
theorem Benchmarks.navier_stokes_torus :
    ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)),
      NavierStokes.InitialVelocityConditionPeriodic u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  done

#print axioms Benchmarks.navier_stokes_torus
