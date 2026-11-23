# 080 — Reading the birth line back from its flowers

## N1 statement

A flower drawn by the birth rule determines its positive tick, independently
of how its children are ordered. This supplies a particular line for the 067
placement checker; it does not make every possible assignment of ticks a line.

## N proof and laws used

1. Read a lone center as the first tick. To read any other flower, first read
   each child. Replace each child's tick k with the period of birth number k,
   and compose those periods. This recursion follows the finite placement.
2. Every readout is positive: birth periods are positive, and the blank product
   is one. Reordering children preserves the product; replacing a child by an
   equivalent placement preserves its readout. Thus the reader is defined on
   unordered shapes, not just their printed brackets.
3. At a tick n>0, 078 proves that the drawing's children record exactly its home
   periods, repeated by depth. A period p is drawn using the earlier tick equal
   to its birth rank. By induction that child reads as the rank; selecting the
   birth of that rank recovers p. Composing all recovered periods returns n by
   the home-depth product law.
4. Consequently equal generated shapes have equal positive ticks. In particular,
   a generated flower at n+1 follows the generated flower at n in this line.
   Existing 067 next-step records can use these proved interpretations instead
   of assuming their named line holes.

Laws: finite placement recursion and permutation, the 078 birth/rank theorem,
depth multiplicity and composition. In the arithmetic interpretation selecting
birth number k is selecting the k-th prime. Unique prime factorization and
well-founded induction are explicit background laws. Zero is excluded: the
078 implementation gives both ticks zero and one the lone flower.

This is the classical Matula–Göbel reader for rooted trees, related here to the
birth algorithm already certified in 078. No novelty is claimed for the reader.

## Status

Interrupted and incomplete. The [November 4 AWS source check](../../provenance/check-20261104.json)
again fails in `BirthLine.lean`, `value_matulaFlower`, at the equality between
the product of sorted prime factors and the original product (line 66).
Its dependent reports for `birthLine_birth`, `generated_injective`, and
`generated_next` include `sorryAx`; they are not accepted certificates.
This is a fresh source failure, consistent with the earlier retained log.

The N/prose argument remains a specification. The generic 067 kernel is
unchanged; its line holes have not been discharged here. Full shape
surjectivity, the complete 066 multiplicative equivalence, and RH cancellation
are not proved.
