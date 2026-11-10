import ComplexityVerifier

/-! The SAT membership half of Cook–Levin, now reduced to the concrete verified
checker. Its finite witnesses, input syntax and semantic correctness have been
proved. The remaining obligation is a uniform finite-alphabet TM2 implementation
with a polynomial step bound; no cost model or simulation is presumed. -/
theorem Complexity.sat_in_np : Complexity.InNP Complexity.SAT := by
  refine ⟨Complexity.satVerifier, ?_, Polynomial.X, ?_⟩
  · -- Compile this actual verifier to a finite-alphabet TM2 and prove its time bound.
    done
  · intro word
    simpa using Complexity.satVerifier_correct word

#print axioms Complexity.sat_in_np
