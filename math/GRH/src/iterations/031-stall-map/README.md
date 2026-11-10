# 031 — Where each problem stalls, in N terms

| problem | what N proves or checks | where it stalls |
| --- | --- | --- |
| RH (walk form) | each step `→τN→` / `→τN←`; squares are see-through | the arrows of *all* numbers balance within √N |
| RH (C = 1 block) | cancellation inside prime blocks; savings for shared primes | cross terms between different gears (two-variable sums) |
| Artin, step 2 | 2 generates ring p when p − 1 = `τ2τq` ([029](../029-artin-short-words/README.md)) | is 2q + 1 one gear or two? |
| Goldbach | the counts grow (28 two-gear words at 1000, 1417 at 200000) | is N − p one gear or two? (a sieve gives at most two: Chen) |
| Collatz | each round removes τ2 gears with chance 1/2, 1/4, 1/8, … (average 2, so it shrinks by about 3/4) | every orbit, not just the average; `τ3→b` against `τ2→a` for loops |

## The shared shape

Every stall sits where an arrow (adding) changes a number and the question is
about its word (multiplying):

- **One gear or two after a shift.** Goldbach, Artin and Sophie Germain ask
  whether N − p or 2q + 1 is a single gear. The sieve uses full cycles (rule 5)
  and cannot read the arrow coming out (rule 8): Selberg's parity problem.
- **Every versus average.** Collatz and the RH walk hold on average. Each
  needs every case.
- **Different trains lining up.** Collatz loops and the RH cross terms ask how
  passes through different gears (`τ3→b`, `τ2→a`) relate.

## What N has, and what it lacks

- **Survives a shift:** full cycles. We proved that N and N + 1 share no gear
  (027).
- **Does not survive a shift:** the arrow out. Nothing in N predicts the arrow
  of `→N→1`'s word from the arrow of N's word. Squares are the one known
  exception (030), and they cover only a thin set.

**Missing law:** how the arrow out of a word changes under `→1`. This is a law,
not a symbol. Every problem in the table stalls on it.

## Status

Historical problem map and heuristic comparisons. It neither proves a
universal shift law nor reduces the listed open problems to one another.
