> Moved here from the N repository (`src/math/FTN/PLAN.md`) on 2026-11-08: the AI work is N1's.
> Paths below that name N files refer to that repository.

# Held: "prime factorization" of proofs (continual learning)

Splitting proofs into irreducible lemmas and learning reusable pieces by compression is held,
deliberately, until the rest of N1 works.
- **Why it is held.** It is the continual-learning question itself. The N1 model prototypes did
  exactly this: a tokenizer writing inputs as products of vocabulary primes, learning by adding a
  prime for each new coprime factor, and sleep compressing repeats (`research/N1.md` in history,
  around commit `9c1e88fd3`, "Define learning as adding a new vocabulary prime"; the nanoGPT
  experiment around `163e36300`).
- **Why not yet.** Those prototypes used prime factorization and concatenation. The right
  structure seemed algebra-like, or expression-like, and it is not yet known how to build it.
  Primes in N1 are standard library, not core, so a method built on them does not drop enough
  priors.
- **What to use meanwhile:** massive search with the models themselves.

