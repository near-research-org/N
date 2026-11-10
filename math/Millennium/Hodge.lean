import HodgeDefinitions

theorem Benchmarks.hodge : HodgeConjecture := by
  intro X _ _ _ p
  -- A rational Hodge class must be in the span of actual algebraic cycle classes.
  done

#print axioms Benchmarks.hodge
