import NumberTheoryStatements

theorem Benchmarks.twin_primes : NumberTheory.TwinPrimes := by
  apply NumberTheory.birth_twins_iff.mp
  -- Correlation of two distinct birth events, at distance two.
  done

#print axioms Benchmarks.twin_primes
