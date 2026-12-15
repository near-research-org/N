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
finite checks, including a return tested on the individual coefficients.
The following induction is the general argument in prose.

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
