import FTN
import Definitions

/-- The P ≠ NP conjecture, as an unconditional theorem target.
Cook–Levin (SAT is NP-complete) is a different, known theorem and is not
assumed to prove separation. No lower bound or open conjecture is a premise. -/
theorem p_ne_np : Complexity.P ≠ Complexity.NP := by
  intro equal_classes
  -- Missing: a verified NP language and a lower bound against every
  -- polynomial-time decider. FTN has no proved program/cost interpretation yet.
  done

#print axioms p_ne_np
