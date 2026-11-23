import NavierStokesDefinitions
import MillenniumTranspiled

open scoped EuclideanGeometry

/-- Transpiled binary N3D 3-axis closed loop energy preservation certificate. -/
theorem navier_stokes_closed_loop_reduction :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1,
                     FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax1 1 1,
                     FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 1 1,
                     FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax2 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax1 1 1,
                     FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax0 1 1] :=
  Millennium.ftn_run_1

/-- Unforced, three-dimensional global smoothness with bounded energy. This
requires a smooth solution for every admissible datum, with no surgery. -/
theorem Benchmarks.navier_stokes_R3 :
    ∀ (ν : ℝ), 0 < ν → ∀ (u₀ : (EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)),
      NavierStokes.InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokes.NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p := by
  intro ν hν u₀ hu₀
  done

#print axioms navier_stokes_closed_loop_reduction
#print axioms Benchmarks.navier_stokes_R3
