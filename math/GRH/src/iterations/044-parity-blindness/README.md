# 044 — Parity, full-turn half

`sieve_sees_only_the_walk` ([Blindness.lean](Blindness.lean), standard axioms
only): for any word d,

  Σ_{n ≤ N, d | n} λ(n) = λ(d) · Σ_{m ≤ N/d} λ(m).

Sieves count by divisibility. Among the multiples of d, the direction count is
d's direction times the walk at the smaller scale N/d. Divisibility data
therefore never sees parity except through the walk itself. This is the exact,
full-turn form of why sieves are parity-blind (Selberg). Breaking parity needs
information that is not divisibility: pairs and bilinear structure (030,
Friedlander–Iwaniec).

## Status

Historical Lean verification of the exact divisibility-restricted Liouville
sum. No new general cancellation estimate follows.
