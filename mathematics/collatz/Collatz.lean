import NumberTheoryStatements
import ArithmeticBirths

theorem Benchmarks.collatz : NumberTheory.Collatz := by
  apply NumberTheory.Progress.collatz_iff_three_mod_four.mpr
  intro n hn
  -- Even starts and starts 1 mod 4 are reduced to smaller cases. The
  -- remaining 3 mod 4 class still needs a termination argument.
  done

#print axioms Benchmarks.collatz
