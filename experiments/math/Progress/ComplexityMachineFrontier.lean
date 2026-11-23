import ComplexityTMCorrectness

/-- The formerly open finite-stack compilation obligation now has an actual
machine and proved bounded simulation, including malformed-input cleanup. -/
theorem Complexity.satVerifier_stack_simulation :
    Nonempty Complexity.SatVerifierSimulation :=
  ⟨Complexity.SatTM.simulation⟩

#print axioms Complexity.satVerifier_stack_simulation
