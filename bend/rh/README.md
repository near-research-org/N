# From one volume to one error bound

Run `bend bend/rh/check.bend --verdict`. This ports both identities in
`3bf9ddd:nc/nt/grh/star.n` and combines them with the volume comparison in
`6305be4:math/rh/grh/Scales.lean` (lines 197–228).

Each unknown gets its own ID. A word such as `[4,1]` means the ordered product
of dimension D and signed remainder R. Positive and negative terms travel in
separate lists. Addition merges lists, subtraction swaps the second pair,
and multiplication concatenates each pair of words with the appropriate sign.
Coefficients use the binary adder and multiplier from the measured spin table.
No values of D, R, or the other variables enter the calculation.

## Checking the arithmetic for every word

[`coeff.bend`](coeff.bend) defines a reader independent of the sort order.
Given any ordered word it scans a whole list and counts every occurrence.
`own_word` and `unique` establish that it recognizes exactly that word.
[`equal.bend`](equal.bend) proves that a comparison resulting in EQ can
only merge identical words.

For arbitrary lists, including unsorted inputs and duplicates, Bend verifies
that insertion and merging preserve those counts. For a product the
reference calculation visits every pair of terms, concatenates the left
word with the right, and multiplies their counts on naturals. The two
product proofs verify all four sign combinations against that reference.
The addition and subtraction proofs verify both output lists as well.

`Balance` requires a proof for **every word** that the signed counts agree.
`agree` derives this from the two equal lists computed for a difference.
To interpret this in a ring, substitute elements for letters, multiply
left to right, and sum with the indicated multiplicities. Finite
distributivity gives the same pair expansion. This ring interpretation
and the continuous detector argument remain outside the Bend check.

## What the combined identity needs

Use D for dimension, n for the selected rank, V for the log squared volume budget,
H for the common height and L for its allowance. Set h = H − R + L.
With D and width strictly positive, the following nonnegative quantities
suffice for err ≤ target.

- nh − V, V + 2δ + Db + D(2L − H), and D(L − b). The second expression
  groups the forward and reverse height estimates. Neither need be positive
  separately. The first two must use **the same V**.
- (cap − D + n) cost, (D − n)(cost + h), and 2(indexCap − δ).
- D(starCap − 4L) − cap cost − 2 indexCap.
- width target − starCap − width win, width(win − shift), and
  R + width shift − width err. The final expression vanishes for the exact
  remainder identity.

`combined_residual` checks that their sum, weighting the last group by D,
equals D width (target − err). The inequalities and existence of these
quantities at all required scales remain separate obligations. Equality of
the word lists alone gives no sign and proves no statement about zeta zeros.

## Checking the direction of the inference

[`cone.bend`](cone.bend) is a small proof language for inequalities. Its
two parameters for premises have different meanings. Each weak input must
be nonnegative, and each strict input must be positive. Given an
interpretation in an ordered field, soundness follows by structural
induction. A leaf reads its specified bound or a natural. Adding and
multiplying preserve nonnegativity. Balance transfers the sign along the
word equality proved above. Cancel uses order reflection by a **strictly
positive** left multiplier. It cannot use a weak input such as the missing
rank, which may be zero.

[`check.bend`](check.bend) derives `target − err ≥ 0` using that language.
Bend checks the structure of the derivation including the two cancellation
steps. The constructors of Bound and Strict list the weak and strict
hypotheses. [The short row argument](../../research/short.md) derives the
volume and index estimates from the same local losses. Both enter the final
certificate. [The height argument](../../research/heights.md) explains how
the forward and reverse bounds share one additive reading. [The RH reduction](../../research/riemann.md) gives the
specialization and references for each one.

## Where the rank input comes from

[`spread.bend`](spread.bend) checks a separate implication. The
[weighted maximum](../../research/moment.md) splits into a fixing set
and the singular remainder. [The sieve](../../research/sieve.md) on
that set starts with a bottom estimate, a transition for each stage,
and a total frequency allowance. [The proof](pivots.bend) derives
the final kernel bound in the frame's own context. The packet estimate
must use that exact endpoint. The proof cancels the strictly positive
retained fraction and uses the resulting moment bound in the
[frame inequality](../../research/spread.md). The [projection argument](../../research/projection.md)
derives the loss bound from the two phase estimates, the central
coefficients and the complementary amplitudes. Its compression step
uses the squared distances of residual and projection columns and
keeps the intersection of the two rejected subspaces.
For finite integer
coordinates [the square calculation](../volume/square.bend) proves
the overlap bound used in [compression](../volume/compression.bend).
A bound on the mean
inverse-image rank gives a [total gain bound](../volume/nullity.bend).
[The scan](../volume/offers.bend) extracts a qualifying translate with
its successor witness. The [selection proof](../volume/selection.bend)
then constructs a terminal state with the [rank and batch bounds](../../research/filling.md)
used by `prime_bound`.
The geometric interpretations linking these checks are in prose.

## Following one selection through the endgame

[The arithmetic proof](endgame.bend) accepts the actual terminal
state from `offers.tight`. A function on terminal states supplies the
row family and both height inequalities at the observed count and
deficit. [The cost proof](selection_cost.bend) pays for the missing
rows and index. [The return](return.bend) cancels the signed volume.
[The last division](prime_window.bend) proves the prime-error bound,
including negative remainders and shifts.

[The example](selected.bend) starts with the two-axis frame.
`from_images` uses [independently computed changes](field_example.bend)
for the original vectors and their conjugates at each embedding.
[The field proof](field_lifts.bend) checks the changed determinant
before summation. [The index sum](index_cost.bend) uses the selected
column count. [The height calculation](height.bend) checks the
rational norms, including a [reference Gram determinant](reference_gram.bend),
against the same sites and weights. It derives all three bounds for
[the shared table](places.bend). The [quadratic example](quadratic.bend)
now supplies these three certificates to the selector. Bend checks
the [individual images](embeddings.bend) above each prime, the orders
of the three norms and the allowances at infinity. The finite
`nonnegative` theorem rules out negative height bounds for the
constant family one. The [example with two images above 3](../../research/heights.md#two-images-above-one-prime)
shows how an incorrect allowance can pass every prime total.
[The cubic example](cubic.bend) checks that the three roots can require
different changes even at the same determinant cost.
A [second factorization](redistribute.bend)
preserves the product and total prices but changes which local
allowances work. The [derivation](../../research/heights.md#checking-the-auxiliary-norms)
lists the remaining hypotheses. The factors, weights and window in
this example are illustrative.

[A second run](log_example.bend) uses [rational shears](pairings.bend)
through `from_norms`, recomputes the weights from the prime
moduli and passes the same two-axis selection through all three
[logarithmic price checks](log_price.bend). The upper bound pays a
one-sided rounding allowance for factors of the denominator. The
[calculation for 1/54](../../research/logarithms.md#paying-for-a-norm)
shows why omitting it can give a false upper bound.

[`normalize.bend`](normalize.bend) constructs a single rational scale
from the local loss and gain at each prime. [`short_cost.bend`](short_cost.bend)
uses the measured orders of that scale and the same losses to bound
the projected rows and the total index. `endgame.from_short` takes
these local checks through the mixed determinants to `Family`.
The [example](short_example.bend) runs the two-axis selector and checks
how losing one factor of 2 changes the verdict. See the
[inputs and calculation](../../research/short.md#constructing-the-scale-in-bend).

Use [`local_index.bend`](local_index.bend) when the index exponent
must be an integer for each translate. `test` and `witness` prove
the equivalence between finding such an exponent for a fee and
checking the fee against the greatest permitted integer. `fits` passes
these checks to the row and index proof. The [two runs](short_example.bend)
show why rounding before combining translates matters.

[`lift_index.bend`](lift_index.bend) takes one rational family through
elimination at each place, computes its Gram matrix after recombination
and charges the determinant order. [The two-axis run](lift_example.bend)
uses the constructed scale on input lengths 18 and 54.
[`with_integer_indices`](short_example.bend) consumes both the resulting
fees and the mixed determinants. The general conditions are listed in
[the local lattice argument](../../research/lattice.md).

[`field_cost.bend`](field_cost.bend) checks the two integer budgets
separately. Its `price` theorem derives the local determinant
inequalities and the prime fees from the same changes. The
[quadratic selection](field_selection.bend) uses the constructed
scale, measured log weights and three norm bounds. It also rules
out the half-unit budget for every translate count. See the
[paired calculation](../../research/short.md#paying-for-both-changes).

The same selection now starts with [four signed points](../volume/chain_sample.bend).
[Paired sign changes](../volume/paired_lift.bend) prove invariance
for every coordinate and target directly from the adjacent matrices.
[Averaging](../volume/class_descent.bend) reduces them to two classes.
[The expansion proof](../volume/class_chain.bend) identifies the
direct calculation with the signed matrix paths used for their bounds.
[`chain_height.bend`](chain_height.bend) combines the bound on an individual
path with the cost of the sum. [`chain_price.bend`](chain_price.bend) checks
the price of a pure path against the prime gains and the actual scale
at every precision. At precision 3 the resulting bound feeds the
[two-element projection](orbit_example.bend).
The projection now takes its two orbit bounds from
[binary Weyl translations](../volume/phase_orbit.bend).
They recover each signed point from the earlier class calculation.
Dropping the modulation preserves the path budget but violates the
second point's norm ceiling. The [proof](../../research/short.md#the-quadratic-paths)
records which quadratic maps are still inputs.
[`orbit_height.bend`](orbit_height.bend) derives the projection cost
from the class count, group order and common squared denominator.
`field_selection.observed` returns both the measured bound on the
projected rows and the terminal inequality. See the
[calculation and remaining input](../../research/short.md#measuring-the-projection).

The [scale test](scale.bend)
uses a strict power comparison to bound the column count before
rounding. A [second path](batch_ceiling.bend) reads the rounded
acceptance check. See [the derivation](../../research/endgame.md)
for the two rates and the remaining geometric inputs.

## Choosing the second scale

[The window proof](window.bend) uses two whole integrals and two
outside integrals, all divided by the same positive mass inside the
interval. It combines their signed errors with the bound on the
multiplier and the fact that the minimum is at most the weighted mean.
`polar_bound` in [the main deduction](check.bend) supplies the resulting
shift estimate for the same scale used by the volume calculation.
The [analytic argument](../../research/analytic.md) gives the integral
estimates by Taylor bounds and gamma tails.
