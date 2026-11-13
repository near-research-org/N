import FTN
import Definitions
import SAT
import ComplexityTMCorrectness
import ComplexityReductionFormulaPolynomial
import PvsNPTranspiled

/-- Transpiled binary N3D transition step preservation certificate. -/
theorem pvsnp_transition_step_reduction :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] :=
  PvsNP.ftn_run_1

/-- Transpiled binary N3D deterministic step transfer certificate. -/
theorem pvsnp_deterministic_step_transfer (s_1 : FTN.ForwardAmount) :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 s_1.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1,
                     FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax1 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 s_1.val] :=
  PvsNP.ftn_run_5 s_1

/-- Cook–Levin: SAT is NP-complete under polynomial-time many-one reductions.
This is a known theorem, not the P ≠ NP conjecture. Its formalization here
is unfinished. Neither part is supplied as an axiom or assumed hypothesis. -/
theorem cook_levin : Complexity.NPComplete Complexity.SAT := by
  constructor
  · exact Complexity.SatTM.sat_in_np
  · intro language hNP
    obtain ⟨verify, ⟨machine, finite⟩, bound, correct⟩ := hNP
    let vocabulary := Complexity.Reduction.finiteVocabulary machine.tm finite
    refine ⟨Complexity.Reduction.verifierReduction machine bound vocabulary, ?_, ?_⟩
    · -- Construct a finite-alphabet TM2 program that emits this specific
      -- serialized formula in polynomially many actual machine transitions.
      -- Its semantic correctness is proved below; output size is not a cost proof.
      done
    · intro x
      exact (correct x).trans
        (Complexity.Reduction.verifierReduction_correct machine bound vocabulary x).symm

#print axioms pvsnp_transition_step_reduction
#print axioms pvsnp_deterministic_step_transfer
#print axioms cook_levin
