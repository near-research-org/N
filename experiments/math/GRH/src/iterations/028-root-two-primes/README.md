# 028 — √2 exists on infinitely many prime rings

The first theorem written with the locked N rules
([027](../027-multi-variable/README.md)).

**Statement.** For any N, there is a prime ring past N on which √2 exists. The
record has one layer, "for any N, there is p".

**N proof.**

1. Let L be the full cycle of every gear up to N, so every ring 1…N lines up
   at L (the lcm of 1…N).
2. Build 2·(2L)·(2L) − 1. Every gear up to N goes into L, so none of them goes
   into this number: each would leave a remainder of 1.
3. So every prime gear p that does go into it is past N.
4. On ring p, 2·(2L)² lands on 1, so √2 = 1/(2L) there.

**Lean.** [RootTwoPrimes.lean](RootTwoPrimes.lean), `root_two_beyond`:
`∀ N, ∃ p, p.Prime ∧ N < p ∧ IsSquare (2 : ZMod p)`. It depends only on
`propext`, `Classical.choice` and `Quot.sound`.

**Examples.**

| N | full cycle L | 2(2L)² − 1 | new prime gears | √2 on each |
| --- | --- | --- | --- | --- |
| 3 | 6 | 287 | 7, 41 | 3, 24 |
| 5 | 60 | 28799 | 31, 929 | 23, 240 |
| 10 | 2520 | 50803199 | 50803199 | 10080 |

Every prime produced is 1 or 7 mod 8, as Gauss's rule
([027](../027-multi-variable/README.md), `root_two_on_ring`) says it must be.

## Status

N/prose construction and historical Lean verification of `root_two_beyond`: a
classical unbounded supply of primes on which 2 is a square. This does not
establish Artin or a new cancellation estimate.
