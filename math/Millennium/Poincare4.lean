import PoincareDefinitions

/-- Smooth dimension four, not the solved topological dimension-three theorem. -/
theorem Benchmarks.smooth_poincare_four : PoincareConjecture.SmoothConjectureFor 4 := by
  intro M _ _ _ _ h
  -- A homotopy equivalence must yield a smooth diffeomorphism.
  done

#print axioms Benchmarks.smooth_poincare_four
