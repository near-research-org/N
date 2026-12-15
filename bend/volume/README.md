# A return that bounds the volume in every dimension

[The construction](exterior.bend) takes the columns of a complex matrix in
order. Its coefficients are indexed by subsets of the coordinate axes. Start
with 1 on the empty subset, zero elsewhere. At the end read two quantities.

* The sum of the squared magnitudes over **all** subsets is the product of
  the squared column lengths.
* The sum over subsets whose size is the **number of columns** is the Gram
  determinant.

Thus the exact slack in the Hadamard inequality is the weight still present
on the smaller subsets. For columns $(1,i)$ and $(1,1)$ the first reading is
4 and the second is 2. Repeating $(1,i)$ instead leaves all 4 units on the
empty subset. Run `bend bend/volume/check.bend --verdict` for the exact
finite checks and the general path identities below.

## The return

Write $p+e_1\wedge q$ as a pair $(p,q)$ by splitting off the first axis.
For a column $v=(z,w)$ the operation is
$$
C_v(p,q)=(C_w p+\bar z q,\ zp-C_w q),\qquad C_{()}=0.
$$
All coefficients in the SDK implementation are complex pairs of signed
rationals computed through the spin alphabet. The same recursion works over
the complex numbers. Missing axes are padded with zero.

By induction $C_w$ is complex linear and self-adjoint. The two off-diagonal
blocks are adjoints, so $C_v$ is too. Applying the operation a second time
cancels both cross terms by linearity. Both diagonal blocks of the square
are $C_w^2+|z|^2 I$. Starting with the empty vector gives
$C_v^2=\lVert v\rVert^2 I$. Hence
$\lVert C_v u\rVert^2=\lVert v\rVert^2\lVert u\rVert^2$ **for every
incoming state**. A unit column therefore gives an exact return. A zero
column sends every coefficient to zero. No division or choice of pivot is
needed.

### Following each path in Bend

[`paths.bend`](paths.bend) proves the sign and destination laws for any
axes and any finite occupation mask, with zero padding. In the displayed
recursion, descending to axis $i$ passes a minus sign for each occupied
lower axis. Crossing there toggles bit $i$ and uses the conjugate coefficient
exactly when $i$ was occupied. The sign parities use the low bit of the
observed half adder.

* `restored`, `positive` and `conjugate_pair` show that two steps at
  $i$ restore every bit with positive sign and one conjugation. Their
  complex multiplier is $|v_i|^2$.
* `same_endpoint` and `opposite` show that two distinct steps in reverse
  order reach the same bits with opposite signs. By `conjugation` each
  factor keeps its conjugation choice. Complex multiplication commutes,
  so the two contributions cancel.

This pairs every cross term without enumerating the subsets. The passage
from the bit paths to the linear expansion of `act` and the complex scalar
identities are mathematical arguments here. The Bend checks also run both
orders through `act` on an occupied first axis with coefficients $i$ and
$1$, checking the output $-i$ on the second axis and exact cancellation.

## The readout

The recursion toggles one axis per step. Its degree-raising part is exterior
multiplication by $v$. Indeed its two components on $(p,q)$ are
$w\wedge p$ and $zp-w\wedge q$, with the minus sign from passing $e_1$.
After $r$ columns only raising steps can reach degree $r$. That component
is $v_r\wedge\cdots\wedge v_1$. Its coordinates are the square minors of
the columns up to the common reversal sign. Their squared magnitudes sum
to $\det(A^*A)$ by Cauchy–Binet. Explicitly, expand each column of
$A^*A$ in the columns of $A^*$. Repeated row indices vanish by alternation.
Grouping permutations of each remaining row set gives the conjugate minor
times the minor. This includes the empty determinant and rank deficiency.

This proves the claim of `3bf9ddd:nc/nt/grh/gram_matrix.n:28–33` at
**every** finite sample of the matrix, so its tail can begin at zero.
The argument applies pointwise to Cauchy names without a uniformity
assumption. No assertion about how many independent automorphic rows
exist follows just from this bound. The explicit subset representation
costs exponential space in the number of axes. The induction needs only
one symbolic split.

## Extracting an independent family by return

[`basis.bend`](basis.bend) scans columns in order. Inductively its state
has highest nonzero degree $r$ equal to the rank of the selected columns.
A new nonzero column $v$ is applied once. A positive weight at $r+1$
certifies a new independent column by the minor formula above, so the
scan keeps the new state and records its index. Otherwise the new column
is dependent. Apply $C_v$ **again** to the candidate and multiply by
$1/\lVert v\rVert^2$. This restores every coefficient. The rejection
operation cannot read the old state. A zero column is skipped before the
first application because its inverse does not exist.

Consequently the selected indices identify a basis of the input span.
Testing equality of rational numbers uses cross products so normalized
coefficients may have different encodings after return. `check.bend`
covers a non-unit repeated column followed by zero, then new independent
columns. This gives a finite implementation of the basis selection in
[the rank argument](../../research/filling.md) on exact complex rationals.
Selecting independent columns of arbitrary limiting complex numbers would
require additional information to decide zero.

## Choosing blocks of columns

[`fill.bend`](fill.bend) accepts a family of equal-width blocks and
returns the selected block indices and the independent column indices
in reverse order. Each candidate is tested against the current span.
A rejection within a block restores the state and reduces its signed
fractions before moving on. A block with too little gain is discarded.
An invalid input and a stalled search have distinct results.

In `two_columns` the three blocks are $(v,v),(v,w),(w,u)$ with
$v=(1,i,0)$, $w=(1,1,0)$ and $u=(0,0,i)$. The scan retains original
column indices 0, 3 and 5. The checks also cover a change in required
rank at the exact tolerance boundary and a family that stalls.

[The general theorem](selection.bend) accepts an arbitrary predicate on
the count and scaled deficit. A local choice extends its witness while
paying for the required rank gain. The theorem returns a witness within
the rank threshold together with the batch check. In the example above
the proof uses the three prefix ranks computed by `basis.bend`.

* [Decay](decay.bend) keeps the fraction of a halving paid for by
  each block. [Gains](gains.bend) handles the last block separately.
* [Threshold](threshold.bend) bounds the dyadic index on both sides.
  [Cover](cover.bend) derives the column count. [Batches](batches.bend)
  proves that rounding the count up by division gives a valid witness.
* [Slots](slots.bend) bounds the number of local calls before selection
  begins. Its proof rules out exhausting that supply above threshold.
  `tight` keeps the column count bound before rounding. The existing
  `few` interface drops this extra proof and returns the same state and
  acceptance test.
* [Square](square.bend) bounds twice the measured dot product by the
  two squared lengths on arbitrary paired bit strings.
  [Compression](compression.bend) combines this with the projection,
  frame and scale bounds to obtain the total inverse-image bound.
* [Gram](gram.bend) bounds a signed weighted trace using the two
  squared lengths in every column. [Projection](projection.bend)
  accounts for a common rejected component. [Ramification](ramify.bend)
  follows the rank through a product of maps. Together these supply
  the compression input in [the overlapping example](rejection.bend).
* [Nullity](nullity.bend) turns a total inverse-image bound and individual
  rank identities into a total gain bound. [Offers](offers.bend) finds
  the first qualifying block and carries its state through selection.
  [Two axes](axes.bend) checks every insertion on the four possible
  spans. The second selection must skip the repeated direction. The
  indices agree with `fill.bend`.

[The application](../../research/filling.md) explains the real tolerance
and the passage from subspaces to these integer readings. A generic
proof that `search` finds a valid local choice from arbitrary input
columns would be false. The separated blocks in `check.bend` stall.

## Checking a large equality

Writing an equality directly on expanded natural products exhausted the
Bend stack on the sign-change example. [The evaluator](../adder/evaluate.bend)
proves by induction that a binary expression reads as the intended
natural sum or product. Comparing the resulting words both ways proves
equality. The [trace check](gram.bend) uses this to compare the positive
and negative terms after moving them to opposite sides. The two sides
can have different bit widths. The same evaluator checks
[$(2^{64}+1)^2=2^{128}+2^{65}+1$](../math/wide.bend).

## Mixed determinants at finite places

[Power basis arithmetic](power_basis.bend) uses the same determinant
evaluator for norms. A list of length $d$ gives the coefficients of
degrees $0$ through $d-1$ of a monic polynomial. Multiplying by the
root shifts one place and subtracts the overflow times that list.
Starting with an element $a$, this gives rows for multiplication by
$a$ on the basis $1,T,\ldots,T^{d-1}$. The determinant is its norm.
Use `Shape` on each operand to require positive degree and matching
length. This computes in the quotient algebra. Interpreting it as a
number field requires irreducibility separately.

[The cofactor expansion](determinant.bend) starts with descending
row and column indices. Reversing both orders preserves the determinant.
At each row the first available column contributes its entry times the
minor. Subtracting the remaining expansion alternates the signs.
The skipped columns are stored in reverse order and restored before
descending into a minor. The empty determinant is one. The proof of
integrality works on the expansion tree, so it uses neither a pivot
nor division. Evaluating the tree has factorial cost. The local tests
use small matrices.

[The rational implementation](integral.bend) starts with an inverse
modulo the chosen prime for each entry denominator. Each lookup returns
the witnesses for later use. Both multiplication and subtraction in
the measured rational arithmetic use the product of the input denominators.
The modular inverse proof therefore applies at every internal node.
For fractions with cancellable denominators, the alternative bound on
positive log norms in [the local proof](../rh/recombine.bend) allows
cancellation before checking the entries.

[The mixed product](mixed.bend) takes separate left and right matrices
and evaluates $L G R^{\mathsf T}$ for rational entries. The proof
checks the square shape, the two changes and the order identity at
[the selected pairings](../rh/pairings.bend). The interpretation of the
expansion as the determinant and the general matrix change-of-basis
identity are mathematical arguments. See [the height comparison](../../research/heights.md#computing-the-local-test)
for the assumptions needed in the number-field case.

## Constructing a local change of basis

[`eliminate.run(r,d,cs)`](eliminate.bend) accepts the prime minus two,
the number of vectors and a list of their coordinates. Each item of
`cs` contains one coordinate across all $d$ vectors. The output $U$
is square. Its rows give the combinations of the original vectors.
For each coordinate, choose the entry with the largest denominator
order after cancellation, clear it and eliminate it from the other rows.

[`lattice.check(r,d,cs,k)`](lattice.bend) tests the computed $U$ against an
index budget $k$. `found` converts a successful test into dimensions,
integrality of both $U$ and the transformed vectors, nonvanishing of
the determinant and a bound on its numerator order. `regular` proves
the denominator order is zero. Use `test` and `certify` for a supplied
change. [The inverse search](inverses.bend) tries at most $p-1$ residues
and verifies each answer on the original denominator. Use small primes
and dimensions for this implementation.

[The kernel examples](elimination_check.bend) include shared and
independent poles, a pivot below the first row and invalid certificates.
`bend bend/volume/samples.bend` runs the four-vector example at 2, 3 and 5.
See [the proof of minimality](../../research/lattice.md) and the
[abstract composition theorem](index_sum.bend) for sums of translates.

## Local changes over a number field

[`power_lattice.bend`](power_lattice.bend) reads vectors whose entries
are power-basis expansions. Use `RootAt` for a simple root and
`Coefficients` to enforce integrality of every coefficient at once.
[`field_gram.bend`](field_gram.bend) applies the computed changes
and evaluates the mixed determinant in the quotient. Its `pairs`
operation is bilinear. For the imaginary quadratic example, `mirror`
substitutes the negative of the root in the second input.
The [two calculation modes](../../research/lattice.md#changes-in-a-power-basis)
have different precision requirements and can give different costs.

## Finite sums of matrix paths

[`class_chain.bend`](class_chain.bend) builds the sum from class counts,
translation weights, a seed function and a matrix for each pair of
neighboring classes. `direct` adds inside the chain. `paths` distributes
the matrices over every sum. [`matrix_linear.bend`](matrix_linear.bend)
proves the linearity used by `expand` to identify the two evaluations
on both signed components of every coordinate. `multiplicity` gives
the path count and total weight. `estimate` prices the resulting list
from a bound on each path's squared norm and a bound on the total weight.
See the [two-translation calculation](class_sample.bend).

[`class_slice.bend`](class_slice.bend) separates the paths through one
intermediate point. [`class_mean.bend`](class_mean.bend) checks that
the translated representatives visit each label once and preserve the
combined signed contribution. [`class_descent.bend`](class_descent.bend)
proves equality between the normalized full sum and the sum over
representatives. See [the finite averaging proof](../../research/short.md#averaging-at-an-intermediate-level)
and [an example where only the sum is invariant](mean_sample.bend).

[`paired_lift.bend`](paired_lift.bend) proves joint invariance when
both matrices adjacent to an intermediate point change sign.
[`sign_pair.bend`](sign_pair.bend) proves the underlying product
identity on the binary components. This supplies the invariance
proof in [the quadratic example](chain_sample.bend).

[`fixed_sum.bend`](fixed_sum.bend) checks exact inverse multiplicity
weights, a permutation and its action on vectors. `covers` certifies
the cleared weights. `invariant` proves equality after any further
matrix chain using [signed linear tests](linear_test.bend).
[`fixed_mean.bend`](fixed_mean.bend) accepts a sequence of checked
actions for each image and derives the finite mean. See the
[three-term calculation](datum_sample.bend) and
[proof](../../research/short.md#deriving-invariance-before-evaluation).
The invariance check uses the matrix entries. Apply `jet_chain.valid`
separately when using a step's squared norm bound.

[The cut calculation](cut.bend) constructs the weighted table by
counting inverse images. It checks the reindexings of the covering
labels and proves that the weights at each covered point sum to the
common denominator. [Regrouping](unfold.bend) proves the equality of
the two summation orders for a checked finite cover. [The table
construction](unfold_table.bend) and [traversal proof](table_fold.bend)
apply it to arbitrary vector inputs. See the [five-point example](unfold_sample.bend).

[`stage_cut.bend`](stage_cut.bend) builds a candidate cut from an
orbit scan and searches powers of the level norm for a denominator.
Call `check` on the returned candidate, including at the search limit.
`stage` derives the unfolding identity, exact weights and
[path count and weight bound](table_mass.bend) from a successful check.
[A fixed point](fixed_point.bend) can rule out every power of a proposed
base. See the [triangle example](stage_sample.bend) and
[derivation](../../research/short.md#choosing-the-finite-cut-and-its-denominator).

For several domains, [the tuple proof](tuple_cut.bend) turns the
one-stage cover check into a law with the other labels held fixed.
Use [multi_cut.unfold](multi_cut.bend) with that law and a passing
prefix of stage checks. Stage zero is innermost. The input takes
labels in outermost-to-innermost order. [The tree builder](combine.bend)
supports multiplying weights at each stage or at the leaves.
[The size formulas](plan_size.bend) cover the resulting flat tree.

Apply [plan_bound.uniform](plan_bound.bend) with separate checks of
positive exact weights and cut sizes. [plan_power](plan_power.bend)
accepts one exponent and multiplier per layer in plan order. It
rescales the actual binary weights and proves the same normalized
bound. See the [mixed example](multi_sample.bend) and
[proof](../../research/short.md#composing-finite-cuts).

[plan_action.ready](plan_action.bend) takes a vector function on
full routes, a point lookup, a matrix and a list of stages. Each
stage gives its index, denominator, source labels and paired image
labels. It checks exact weights, permutations, equal multiplicities
and the matrix action on the route vectors. Use
[cover_action.stable](cover_action.bend) to derive the multiplicity
test from permutations of the representatives covering each point.
[action_word.fixed](action_word.bend) composes actions sharing one
source plan, for every later matrix chain and coordinate.

[ordinary_action.ordinary](ordinary_action.bend) uses the unfolding
laws to cancel the denominator. [transfer_action.direct](transfer_action.bend)
also accepts a proof that the entire weighted vector is the scaled
ordinary vector. [The two-axis example](action_sample.bend) checks
the generic unfolding implication and uses this direct certificate
on the 25 pairs. Bend 2.0.41 reported a kernel specialization mismatch
for the nested callback in the concrete unfolding call. The direct
certificate checks the exact vector equality by reduction. See
[the derivation](../../research/short.md#symmetry-of-the-joint-sum).

For the [paired translation sum](../../research/short.md#projecting-paired-translations),
use [translate_rank.layout](translate_rank.bend) with one bit per
place and the list of middle ranks. A false bit selects a column,
a true bit a row. The [residue index](split_residue.bend) uses
base `1 + B.value(p)` and the least significant digit first.
Use indices below `count(p,ms)`. Higher digits lie outside the layout.

[vacuum.expand](vacuum.bend) keeps the coordinates on each term.
The callback supplies the matrix chain at each index.
[translated.coefficient](translated.bend) recovers the actual
tree at any in-range index. At zero, the empty chain recovers the
input exactly. For unreduced numerators,
[integral_box.project](integral_box.bend) reduces both coordinates
after adding integral offsets. The plain projector compares
canonical coordinates directly. Use `vacuum.sum` to drop the labels
and obtain a tree for the existing path and norm checks.
[translate_action.all](translate_action.bend) propagates a certified
symmetry of the input through this sum. The [example](vacuum_sample.bend)
checks both operator orders and the effect of dropping a coordinate.

[weyl_matrix.product](weyl_matrix.bend) takes a positive modulus
stored by its predecessor and a word of shifts and modulations. For
modulus $N\ge2$ and rank $d$ it builds a square matrix with
$(N-1)N^d$ rows. Positions are lexicographic, with phase exponents
in increasing order within each position. [The block proof](weyl_block.bend)
checks the coefficients against direct execution on basis states.
[The binary case](split_weyl.bend) uses the split coordinates of
each term. [The ternary case](weyl_sample.bend) checks phase rotation
and cancellation. See [the phase calculation](../../research/short.md#the-phase-of-a-translation)
for the representation and its limits.

[fourier_sum.checked](fourier_sum.bend) takes the modulus predecessor,
local weights, target position, positive and negative pulse lists, and
one retained coefficient index. Each pulse carries a position, starting
phase and natural multiplicity. Invalid widths, weights, field tables or
indices return `None`. On acceptance, `sound` proves the returned signed
coefficient equals the input at the target scaled by the box size.
The reader enumerates every probe, so the running time grows exponentially
with rank. [The example](fourier_sample.bend) shows how a zero weight
[merges two positions](../../research/short.md#which-positions-can-the-probes-distinguish).

[ramified_sum.checked](ramified_sum.bend) takes the modulus predecessor,
one scalar unit per place, the phase weights, the upper column entries
at each place, a pulse list and a retained index. It applies a difference
at every place. The restricted sum reads the corner from the completed
matrices. Missing upper vectors default to zero and extra ones are ignored.
On acceptance, `sound` equates that coefficient to the full sum.
Both paths enumerate the residue box. With $f$ places, each included
pulse expands into $2^f$ signed terms.

[unit_lift](unit_lift.bend) handles separate preimages for a ramified
vector. [fourier_lift](fourier_lift.bend) transfers each surviving
group through the two given actions. The [sample](ramified_sample.bend)
includes both a scalar lift and a two-place pulse expansion. See
[which hypotheses each proof needs](../../research/short.md#why-only-units-contribute).

For a single output coefficient, use [weyl_field](weyl_field.bend)
as `G` and [phase_energy](phase_energy.bend) as `E`. Start with a
flat signed vector `v` in the same order as the matrix columns.

```bend
+field = G.apply(ms,G.Plain{v})
+coefficient = E.read(p,G.block(p,field,x),i)
+total = G.energy(p,d,field)
```

Use the predecessor `p` of the modulus, a reduced target position
`x` of length `d` equal to the word's rank and a phase index
`i` below the modulus. The final index reads as signed zero.
A direct read follows just the contributing position. The total
visits every position and sums squared differences over ordered
pairs of phase slots. `G.exact` proves the total is invariant.
The direct read zero-extends short vectors and ignores entries
past the specified box. For strict dimensions and a matrix output,
[weyl_energy.verify](weyl_energy.bend) computes the product and
checks every signed coefficient. `chain` proves invariance over a
list of accepted words. [Examples](energy_sample.bend) include
an incorrect output with the right total. See [the comparison with
the coefficient norm](../../research/short.md#measuring-a-phase-change).

[phase_budget.word](phase_budget.bend) bounds the squared norm of the
output of the direct action. It uses only the input sums and sums
of squares. [phase_chain.cost](phase_chain.bend) gives the same
ceiling for dense chains. Pass the modulus predecessor, rank and
flat input. `valid` checks the input width even for the empty chain.
For a valid chain `bound` covers the final `jet_chain.energy` and
`uniform` gives the simpler bound of the modulus times the initial
squared norm. The proofs include the signed [expansion](phase_polar.bend),
[sum over all slot pairs](phase_moment.bend), [zero slot](phase_lower.bend)
and [flat vector order](phase_layout.bend).

[weyl_inner.inner](weyl_inner.bend) takes the modulus predecessor,
rank, two fields and lags `l,r`. It computes coefficient `l` minus
coefficient `r` of the cyclic product of the conjugate of the first
field with the second, summed over positions. Set `r` to the last
slot to read the usual basis. `exact` proves invariance for the
direct action, `chain` for a dense chain accepted on both inputs
and `adjoint` reverses the lags on exchange of inputs.

At modulus four, [weyl_gaussian.inner](weyl_gaussian.bend) takes
just the rank and the two fields. Read its two signed coordinates
as real and imaginary parts at the fourth root i. `norm` is the
sum of squared magnitudes at this root. [The example](inner_sample.bend)
checks that both lengths can stay fixed while the inner product
changes. See [the coefficient proof](../../research/short.md#keeping-the-relative-phase).

When the cut points come with matrix representatives,
[level_image](level_image.bend) checks the number of entries and
distinguishes their reductions using [radix packing](../math/radix.bend).
[The cardinality proof](finite_image.bend) sorts only the codes present.
[level_plan](level_plan.bend) bounds the total weight with the ranks
of the individual stages or the [final rank](level_rank.bend).
The callback takes the stage number and the label of a cut point.
It returns the matrix entries as a flat list of binary naturals.

[level_one.bound](level_one.bend) uses the historical rank schedule
and the divisibility witnesses at level norm one. The matrix alphabet
can still have many elements. See [the six-element action](level_sample.bend)
and [derivation](../../research/short.md#counting-the-reduced-matrices).

To generate representatives, supply a list of lifts per stage and
an action on reduced entries. [class_set](class_set.bend) keeps one
copy of each observed label. [level_fiber](level_fiber.bend) selects
the first lift with that label. Use [level_scan.ready](level_scan.bend)
to check the widths and that every subgroup image of a candidate has
a lift. `extend` adds the scanned stage to a certified plan.
[level_section.plan](level_section.bend) then derives the matrix
check from the labels and lifts. The separate unfolding checks still
certify coverage, permutations and prices. See the [coset example](coset_sample.bend),
[independent places](place_sample.bend) and
[proof](../../research/short.md#selecting-representatives-from-the-action).

[`jet_chain.bend`](jet_chain.bend) multiplies signed integer matrices
into vectors, checking dimensions and a squared norm bound at every
step. `bound` prices the weighted sum. `uniform` uses one limit for
all paths. `sharpen` credits the variance of the actual outputs.
The proofs use [signed binary arithmetic](signed_sum.bend),
[weighted Cauchy](weighted.bend) and [coordinate sums](branch_sum.bend).
[`chain_orbit.bend`](chain_orbit.bend) passes the computed vectors to
the projection checker. See [the four sums of paths](chain_sample.bend)
and [the cost calculation](../../research/short.md#building-the-inputs-to-projection).

Use [phase_sum](phase_sum.bend) for a weighted sum with a sequence
of Weyl words before the ordinary matrix steps. `From` takes the
weight, modulus predecessor, rank, input, words and remaining steps.
`budget` runs on the inputs. `check` verifies the translations and
the subsequent matrix steps. `sharpen` credits variance between
the final vectors. See [the signed test](budget_sample.bend) and
[the quadratic projection](phase_orbit.bend).

## Projection on a finite orbit

[`orbit_norm.bend`](orbit_norm.bend) reads pairs of real coordinate
vectors on each orbit, with signs relative to one another. `check`
tests the inner product identity, input energies and slot count.
`certify` converts success to evidence for `bound`, which controls
the maximum class sum over any finite collection of rows.
[`sign_orbit.bend`](sign_orbit.bend) constructs both slots of the
cleared two-element sign projection. The [runtime sample](samples.bend)
checks 25 input pairs and an incomplete orbit. See the
[derivation](../../research/short.md#measuring-the-projection).
