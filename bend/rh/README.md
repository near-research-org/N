# From one volume to one error bound

Run `bend bend/rh/check.bend --verdict`. This ports both identities in
`3bf9ddd:nc/nt/grh/star.n` and combines them with the volume comparison in
`6305be4:math/rh/grh/Scales.lean` (lines 202–228).

Each unknown gets its own ID. A word such as `[4,1]` means the ordered product
of dimension D and signed remainder R. Positive and negative terms travel in
separate lists. Addition merges lists, subtraction swaps the second pair,
and multiplication concatenates each pair of words with the appropriate sign.
Coefficients use the binary adder and multiplier from the measured spin table.
Bend checks equality of the two resulting lists, including every word and
multiplicity. No values of D, R, or the other variables enter the calculation.

The interpretation in an arbitrary ring is a mathematical step outside Bend.
Read a list as the sum of its words, each repeated by its count. Insertion
preserves that sum because the comparator returns EQ only for identical
words (induction on both lists), and a merged count adds the multiplicities.
Each row of a product prefixes the same word and multiplies counts.
Distributivity then gives the four sign combinations in `mul`. Consequently
equal lists cancel for every substitution. Bend verifies the coefficient
arithmetic in `../adder/check.bend` and these particular list equalities.
It does not verify this general interpretation lemma or the underlying
continuous detector argument.

## What the combined identity needs

Use D for dimension, n for the selected rank, V for the log squared volume,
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
