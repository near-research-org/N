import ComplexityTMCorrectness

/-- The SAT membership half of Cook–Levin is proved using the concrete
finite-alphabet verifier, with actual polynomial runtime and finite witnesses. -/
theorem Complexity.sat_in_np : Complexity.InNP Complexity.SAT :=
  Complexity.SatTM.sat_in_np

#print axioms Complexity.sat_in_np
