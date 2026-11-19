# Fox–Mooney prime labelings

A prime labeling assigns each vertex a distinct integer from 1 through the
vertex count and gives adjacent vertices relatively prime labels. This package
contains the proof of Conjecture 4.2 for eight coordinates and the proof of
Conjecture 4.4 for every pair of primes, including equal primes. [Original paper, Section 4](https://combinatorialpress.com/cn-articles/volume-236/on-prime-labelings-of-zero-divisor-graphs/)

## Conjecture 4.2 for eight coordinates

The nonempty proper subsets of eight coordinates correspond to bitmasks
1 through 254. Row k of [EightLabels.n](native/EightLabels.n) constructs the
label of mask k in N's natural-count reading. A label of value m uses m + 1
forward unit turns. For example, mask 1 receives 128 and mask 2 receives 251.

The build takes the 254 closed natural values emitted by Bend, in source
order, and uses them as the witness in [PrimeLabeling.lean](lean/PrimeLabeling.lean).
Lean checks the bijection and coprimality on every disjoint pair. The theorem
`PrimeLabeling.prime_labeling_eight` quantifies over subsets of `Fin 8`.
The general argument would require a simultaneous matching for every n.
[The matching algorithm](constructions/flow.py) is available for experimentation.

## Conjecture 4.4 for all primes p and q

[FoxMooney.lean](lean/FoxMooney.lean) proves a prime labeling for the
nonzero zero-divisors of ℤ/pℤ × ℤ/q²ℤ. The proof uses two vertex covers,
an estimate for the number of primes in an interval, and finite certificates.
[Proof and certificate construction](Proof44.md)

[BlockCount.conjecture.n](native/BlockCount.conjecture.n) proves the identity
for the sizes of the four vertex blocks. Read a as p−1, b as q−1, and c as q.
The fifth line sums b·c + b + a + a·b. The sixth line concludes that the same
total is c² + a·c − 1. Bend derives the final comparison from the first five
lines and Lean checks it. The graph partition itself is in GeneralModel.lean.

[Factorial.n](native/Factorial.n) supplies 1449! to the primality checker.
[PrimeCertificates.lean](lean/PrimeCertificates.lean) caches the numeral,
checks it against the N-generated recurrence, and proves it equals Lean's
factorial. The bound is enough because 1450² exceeds 2,100,000. Each of the
60,792 prime witnesses still passes the original kernel-certified test.

The graph definitions, existence of the labeling functions, and the two
final derivations currently live in Lean. A complete native translation
must represent a function on a finite vertex set, its bijectivity, and the
coprimality requirement on adjacent vertices. The common proof idea is that
two labels sharing a prime must occupy nonadjacent vertices.

## Where Lean-to-N stops

The importer rejects both final declarations. In 4.2 the conclusion directly
binds a labeling function with `Exists`. In 4.4 the named predicate
`RingHasLabeling` unfolds to the same form. The importer also rejects
`∃ x : Nat, x = 1`, its real-valued counterpart, and
`∃ f : Fin 2 → Fin 2, f = id`. The first gap already appears with a scalar
witness. A typed equality about the value
of an already-given function on `Fin 2` imports successfully.

The next shared step is to bind the function, supply a witness with
`Exists.intro`, and use a witness from a given existential proposition.
The same function must occur in the bijection and in both endpoint labels
of the adjacency condition. A standalone `Function.Bijective f` conclusion
is also rejected. `Nat.Coprime a b` can already import as a typed equality
through `Nat.gcd a b = 1`. Typed statement import preserves the proposition
using the Lean-side term metadata. In this project the importer accepts the
statements of `coprime_of_disjoint_factor_support`, `disjoint_iff`,
`adj_iff`, and `ringEquiv_val`. It rejects `label_bijective` and
`ring_hasLabeling_of_hasLabeling`. Reconstructing the original proof in
plain N also requires the operations that produced its witnesses.

For 4.2 those include finite subsets and the mask-to-subset equivalence. For
4.4 they include the four constructors of `Block p q`, case analysis on those
constructors, and transfer of a labeling across `ringEquiv`. The finite
certificates in both developments rely on checked reduction of decidable
propositions. Their Lean proof terms remain part of the verification package.

## Rebuild

Use the repository's Bend 2 frontend and the package's pinned Lean 4.35.0
and Mathlib. From this directory in a fresh checkout:

```sh
lake update
lake exe cache get
./check.sh
```

If the exact Mathlib revision is already built in another Lake project, set
`FOX_MOONEY_LAKE_PROJECT` to its path. The checker generates its Lean input
from the three N sources and rebuilds the proof modules in a temporary directory.
The final declarations print their axiom dependencies.
