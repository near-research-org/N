import NumberTheoryStatements

theorem Benchmarks.goldbach : NumberTheory.Goldbach := by
  apply NumberTheory.birth_goldbach_iff.mp
  intro n hn heven
  -- Additive coverage of the actual clock births, not just infinitely many births.
  done

#print axioms Benchmarks.goldbach
