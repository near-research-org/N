# 056 — What a scale-transfer rule must overcome

The one-sided RH reduction in 052 is proved. The missing upper bound on the walk
is not. This experiment investigates a pairing construction, separate from
Claude's Weil-positivity experiment in 055.

## Exact obstruction: positive words also get stuck

`positive_divisibility_obstruction` in [ScaleTransfer.lean](ScaleTransfer.lean)
proves the following finite statement. Let A and B be disjoint sets of primes,
with every product pq in (N/2, N]. Any partial matching of 1..N that reverses
Liouville sign and uses only divisibility moves must leave at least

    |A|·|B| − |A| − |B|

positive words unmatched. The Lean statement uses addition, avoiding truncated
subtraction. Partial matchings are represented by involutions with fixed points.

Why: every pq is positive. Its only negative divisors are p and q; it has no
proper multiple below N. Distinct pairs give distinct products, so |A|·|B|
positive words compete for only |A|+|B| partners. This applies to optimal global
matchings restricted to divisibility, not just the greedy algorithms in 054.

`upper_quarter_products` supplies the size hypothesis when A and B lie in
(3X/4, X] and N=X². No asymptotic prime-counting estimate is formalized here.
The bound can be zero for small sets; its force depends on their sizes.

This replaces an unreliable heuristic: the sum on the multiples of a prime P
is exactly −L(⌊N/P⌋), not always positive. For N/2 < P ≤ N it is −1. A uniform
−0.69√x estimate for L(x) is not a proved input.

## Exact scale transfer

`fourfold_transfer` proves

    L(4N) = L(N) + Σ_{N ≤ i < 2N} λ(2i+1).

In glyph terms, keep the old words multiplied by ◆◆, which preserves direction.
Pair each odd word n≤2N with ◆n, which reverses direction. The words left to
handle are precisely the odd words between 2N and 4N. The theorem proves the
signed-sum identity; a recursively constructed matching is not implemented.

This exposes the remaining term. It does not bound that term or make its
directions periodic. Periodicity of divisibility alone cannot determine λ:
Q and 2Q have the same residue modulo Q and opposite directions for every Q>0.

## Candidate to investigate

Try a matching that transfers partners between prime families in the remaining
odd band, retaining enough boundary information to avoid collisions when the
cutoff expands. Pure insertion/removal of glyphs cannot suffice; the obstruction
above requires moves between words neither of which divides the other.

For a nondecreasing budget B(N) dominating the positive walk, a target is

    B(4N) ≤ 2 B(N) + C√N.

`scale_budget_iterate` proves its exact consequence at N=4^j:

    B(4^j) ≤ 2^j (B(1) + jC/2).

Monotonicity would extend this to O(√N log N) at all cutoffs. That is sufficient
for the one-sided RH bound, but stronger than we need and not established.
Allowing coefficient q>2 gives the less rigid target; the checked
`scale_budget_iterate_slack` proves

    B(4^j) ≤ (B(1) + C/(q−2)) q^j.

A family of such constructions for q arbitrarily close to 2 from above would
provide the needed ε room. Neither recurrence is proved for a walk budget.
The analytic conversion of these sequence bounds to RH is not formalized in
this file; the existing one-sided implication remains in 052.

## Status

Run `bash src/iterations/056-scale-transfer/build.sh` from the repository root.
Lean 4.34.1 checks the file serially. All five printed main declarations use
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorry` or new axioms.

What remains: construct the cross-family pairing and prove a uniform collision
bound. These elementary lemmas constrain the next attempt; they do not improve
the known walk exponent or prove RH. No novelty claim is made for the identities.
