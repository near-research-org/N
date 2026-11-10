import NumberTheoryStatements

theorem Benchmarks.collatz : NumberTheory.Collatz := by
  intro n hn
  -- FTN currently supplies no proved descent/termination argument for this map.
  done

#print axioms Benchmarks.collatz
