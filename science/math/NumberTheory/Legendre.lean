import NumberTheoryStatements

theorem Benchmarks.legendre : NumberTheory.Legendre := by
  apply NumberTheory.birth_legendre_iff.mp
  intro n hn
  -- A quantitative gap bound on births in each interval between squares.
  done

#print axioms Benchmarks.legendre
