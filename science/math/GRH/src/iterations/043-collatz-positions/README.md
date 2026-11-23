# 043 — Collatz, full-turn half

`word_determined` ([Positions.lean](Positions.lean), standard axioms only):
numbers at the same position modulo 2^k (k-fold ◆) make the same first k
Collatz moves. This is the exact, full-turn half of Collatz (Terras's
determination). The open half is a single orbit: whether every actual number
eventually leaves the bad words (039).

## Status

Historical Lean verification of `word_determined`. This is a finite-prefix
determination theorem, not a termination theorem for all Collatz orbits.
