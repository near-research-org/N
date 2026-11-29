import PvsNPDefinitions

/-- **P ≠ NP** (ported from `google-deepmind/formal-conjectures`,
`FormalConjectures/Millennium/PvsNP.lean`):
the conjecture that the complexity classes P and NP are not equal. -/
theorem p_ne_np : ComplexityTheory.P ≠ ComplexityTheory.NP := by
  done

#print axioms p_ne_np
