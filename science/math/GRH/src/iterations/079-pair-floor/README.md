# 079 — Pairing below the square scale

## N1 statement

Keep the words before the square scale U of the cutoff W. Take two such words,
attach any third word whose composition stays before W, and give the triple the
product of the first two class arrows. Call that tally Q(W). Then

    class walk(W) = 2 class walk(U) − Q(W).

Here the class arrow is zero on a repeated glyph and otherwise changes sign
with each glyph. These are the birth arrows from 078, interpreted as μ.

## N proof and laws used

1. Sum over all ordered triples whose composition stays before W. Folding one
   class arrow against all subwords leaves only the blank: μ * 1 = the blank.
   Folding twice therefore leaves the class walk of W.
2. The first two words cannot both lie after U: their composition would already
   lie after W. This uses the chain order and monotonicity of composition.
3. Restrict the first word to before U. Fold the other class arrow against its
   subwords; the tally is the class walk of U. The other restriction gives the
   same tally.
4. Their union includes every triple. Subtract their overlap, which is Q(W).
   This is distributivity and finite inclusion–exclusion.

In the arithmetic reading, U = ⌊√N⌋ and

    Q(N) = Σ_(a,b≤U) μ(a) μ(b) ⌊N/(ab)⌋,
    M(N) = 2 M(U) − Q(N).

This is a classical truncated-convolution identity, not a new theorem of number
theory. See [Huxley–Watt](https://arxiv.org/abs/1807.05890), equation (1.5), for
square cutoffs and its matrix interpretation.

## The tempting positivity is false

At N=10, U=3 and the class arrows are (1,−1,−1). The table of permitted third
words is

    10  5  3
     5  2  1
     3  1  1

Its signed tally is Q(10)=−1. Thus this pairing does not always leave a
nonnegative number. A positive matrix estimate for arbitrary weights also
fails: the upper-left two-by-two determinant is −5.

Counting simultaneous homecomings instead gives a different expression:

    J(N) = Σ_(a,b≤U) μ(a) μ(b) ⌊N/lcm(a,b)⌋
         = Σ_(n≤N) (Σ_(d≤U, d|n) μ(d))² ≥ 0.

It cannot replace Q: J(10)=4, whereas Q(10)=−1. Simultaneous homecoming uses
the least common period; composition adds depths and uses the product.

## The remaining estimate

A lower bound Q(N) ≥ −Cε N^(1/2+ε), for every ε>0, would give a one-sided
class-walk bound through the exact identity: M(U)≤U.

This is sufficient for the existing one-sided direction-walk route to RH.
The N proof of that implication is:

1. Stack the class walks under see-through words: L(N)=Σ_(d²≤N) M(⌊N/d²⌋),
   the exact identity from 046. Every stacking coefficient is positive.
2. A one-sided bound M(X)≤C X^a with a>1/2 therefore gives
   L(N)≤C N^a Σ_(d≥1) d^(−2a). The last sum converges.
3. Apply the one-sided direction-walk theorem already certified in 052. Its
   analytic laws are the real-axis zero exclusion and Landau's lemma, not a
   new cancellation assumption.

The estimate for Q itself is still unproved. The identity moves the question
to the interaction of the small words; it does not answer it.

## Status

[PairFloor.lean](PairFloor.lean) proves the exact identity and Q(10)=−1.
[OneSidedPair.lean](OneSidedPair.lean) also contains the completed bridges
`class_bound_of_pair_lower`, `walk_bound_of_class_upper`, and
`RH_of_pair_lower_bound : LowerPairBound → RiemannHypothesis`.
The retained Lean 4.34.1 verification log reports only `propext`,
`Classical.choice`, and `Quot.sound` for all six printed declarations.
This documentation audit did not rebuild them.

`LowerPairBound` remains unproved. The J comparison and [Drift.md](Drift.md)
are prose arguments, not additional Lean certificates. No RH bound or proof
of RH has been obtained.
