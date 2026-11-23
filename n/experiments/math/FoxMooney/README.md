# Fox–Mooney prime labelings

A prime labeling assigns each vertex a distinct integer from 1 through the
vertex count and gives adjacent vertices relatively prime labels. This package
contains the proof of Conjecture 4.2 for eight coordinates and the proof of
Conjecture 4.4 for every pair of primes, including equal primes. [Original paper, Section 4](https://combinatorialpress.com/cn-articles/volume-236/on-prime-labelings-of-zero-divisor-graphs/)

## Conjecture 4.3 for all primes p and q

The [computer-assisted proof](Proof43.md) gives two vertex covers for the six support classes in a product of three fields. A prime-interval bound reduces the proof to a finite rectangle. The [certificate checker](constructions/triple_fields.py) constructs and verifies all 40 labelings that the interval test leaves over. The [kernel checker for the three-field graph](three_fields/check.sh) proves the vertex and edge criteria, both cover properties, the six block sizes, and the vertex count. It reconstructs each assertion through typed N and prints its axiom dependencies. The pointwise vertex criterion is reused as a theorem to identify the actual vertex set. The graph still needs a kernel-checked labeling for the infinite range and the finite certificates.

From this package, run `./three_fields/check.sh` with the pinned Mathlib checkout. Set `FOX_MOONEY_LAKE_PROJECT` as described below when using an existing build.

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

## Conjecture 4.3 for three fields

The N statement imports two sets of ordered pairs of natural numbers.
`PrimePairs` consists of the pairs of primes. `PrimeLabelablePrimePairs`
consists of the prime pairs whose three-field zero-divisor graph admits
the required bijective labeling. The conjecture asks for equality of
these sets. Equal primes are included. [Conjecture43.n](native/Conjecture43.n)

Each exported N declaration stores its elaborated set type and body.
The compiler binds the imported captions and constructs the typed
equality. The Lean definitions used to generate the two value scopes are
in [PrimePairSets.lean](lean/PrimePairSets.lean).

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

Both final theorem statements round-trip through the typed N importer.
The witness in each is one labeling function. Its injectivity, surjectivity,
and coprimality on adjacent vertices all refer to that same function. The
surjectivity clause introduces a second witness for each target label. The
build checks that the Lean kernel accepts the reconstructed proposition
against the original theorem and reuses its proof.

The first shared gap in a native proof is constructing a labeling function
by composing a known labeling with the inverse of an equivalence. In 4.2,
`subsetLabel s` looks up `label (vertexEquiv.symm s)`. In 4.4,
`ring_hasLabeling_of_hasLabeling` opens the given block labeling and
supplies `f ∘ (ringEquiv p q).symm` as its ring labeling. The statements
of `label_bijective` and `ring_hasLabeling_of_hasLabeling` import. The
data-valued definitions `subsetLabel`, `vertexEquiv`, and `ringEquiv`
are rejected. Rebuilding the proof in N requires the maps as values, their
inverse laws, and the witness introductions and eliminations that use them.

Further dependencies for 4.2 include finite subsets and the mask-to-subset
equivalence. For 4.4 they include the four constructors of `Block p q`, case analysis on those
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
The final declarations print their axiom dependencies. The checker then
imports both theorem statements into typed N and verifies the Lean emitted
from each against the rebuilt proof module.
