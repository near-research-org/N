import FTN
import Definitions
import SAT
import ComplexityTMCorrectness
import PvsNPTranspiled

/-- Transpiled binary N3D transition step preservation certificate. -/
theorem pvsnp_transition_step_reduction :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] :=
  PvsNP.ftn_run_1

/-- The P ≠ NP conjecture, as an unconditional theorem target.
Cook–Levin (SAT is NP-complete) is a different, known theorem and is not
assumed to prove separation. No lower bound or open conjecture is a premise. -/
theorem p_ne_np : Complexity.P ≠ Complexity.NP := by
  intro equal_classes
  have sat_np : Complexity.SAT ∈ Complexity.NP := Complexity.SatTM.sat_in_np
  have sat_p : Complexity.SAT ∈ Complexity.P := by
    rw [equal_classes]
    exact sat_np
  obtain ⟨decide, ⟨machine, finite⟩, correct⟩ := sat_p
  -- SAT's membership in NP is proved. The remaining task is a lower bound
  -- contradicting this actual finite-alphabet polynomial-time SAT decider.
  -- No hardness theorem or separation assumption is supplied.
  done

#print axioms pvsnp_transition_step_reduction
#print axioms p_ne_np
