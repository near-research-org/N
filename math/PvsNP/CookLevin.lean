import FTN
import Definitions
import SAT
import ComplexityVerifier

/-- Cook–Levin: SAT is NP-complete under polynomial-time many-one reductions.
This is a known theorem, not the P ≠ NP conjecture. Its formalization here
is unfinished. Neither part is supplied as an axiom or assumed hypothesis. -/
theorem cook_levin : Complexity.NPComplete Complexity.SAT := by
  constructor
  · refine ⟨Complexity.satVerifier, ?_, Polynomial.X, ?_⟩
    · -- The checker and linear witness bound are proved; its uniform TM2
      -- implementation and polynomial step bound remain to be constructed.
      done
    · intro word
      simpa using Complexity.satVerifier_correct word
  · intro language hNP
    -- Encode the bounded accepting computation as a SAT instance and prove
    -- the reduction's polynomial running time and both directions of correctness.
    done

#print axioms cook_levin
