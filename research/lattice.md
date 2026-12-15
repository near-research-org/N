# Local changes from the lifted vectors

For a rational matrix $X$ with $d$ rows, a prime $p$ and
$O=\mathbb Z_{(p)}$, consider the coefficient lattice
$$
\Lambda(X)=\{a\in O^{1\times d}:aX\text{ has entries in }O\}.
$$
Its basis gives the least possible determinant cost of making all
rows integral at once. Shared denominators can therefore cost less
than the sum of the costs for the individual rows.

This is the finite rational case of the change required in
[the index definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Core/ModuleIndex.lean#L17-L25).
It connects the Gram determinant in `3bf9ddd:nc/nt/grh/integral_forms_long.n`
to the [integer index per translate](short.md#when-each-translate-needs-an-integer-index).
The denominator tests use the measured binary arithmetic. The proof
of optimality below uses rational linear algebra.

## Why elimination gives the least index

Start with $U=I$. Read one column $c$ of $X$ at a time. Inductively
the rows of $U$ form an $O$-basis of the coefficient lattice for
the columns already read. Put $y=Uc$. If all its entries are integral,
keep $U$. Otherwise choose the first $j$ of minimum valuation, say
$v_p(y_j)=-k<0$, taking zero to have infinite valuation.

Replace row $j$ by $p^k U_j$. Simultaneously replace every other row
$U_i$ by $U_i-(y_i/y_j)U_j$, using the **old** pivot in this expression.
Every ratio is integral by minimality. The new rows satisfy the
previous constraints and the new one. Subtracting multiples of one
row preserves the determinant and scaling it adds $k$ to its order.

To see that these rows span the entire new lattice, write a member
as $\sum_i a_iU_i$ in the old basis. Its coefficient on the old pivot
after the subtractions is
$$
a_j+\sum_{i\ne j}a_i y_i/y_j=(a y)/y_j.
$$
Since $a y$ is integral, the coefficient lies in $p^k O$. Hence it
is an integral multiple of the new pivot coefficient. This proves the
induction step. Any other admissible square change $W$ has rows in
$\Lambda(X)$, so $W=BU$ for an integral matrix $B$. For nonsingular
$W$ this implies $v_p(\det W)\ge v_p(\det U)$.

For a two-by-two input a separate formula gives the same minimum.
It is the maximum pole depth among the entries and the determinant,
including depth zero. Indeed, the invariant factors of a nonsingular
matrix over this valuation ring have orders $s_1\le s_2$. The minimum
entry order is $s_1$ and the determinant order is $s_1+s_2$. The cost
$\max(0,-s_1)+\max(0,-s_2)$ is $\max(0,-s_1,-s_1-s_2)$. At rank one
use just the entry orders, and at rank zero the cost is zero.
A separate run compared this formula using exact fractions with the
Bend output on every two-by-two matrix over
$\{0,1/3,2/3,-1/9,1/2\}$ at 2 and 3. All 1,250 cases agreed.

## What Bend checks

[Elimination](../bend/volume/eliminate.bend) starts from the identity,
reads columns of $X$ and updates the change matrix. [The checker](../bend/volume/lattice.bend)
independently evaluates a proposed $U$. It tests the dimensions of $X$,
$U$ and $UX$, obtains modular inverses of all denominators in $U$ and
the normalized $UX$, and rejects a zero determinant or a numerator
order above budget. The proof of `regular` gives denominator order zero
for that determinant. The checker also accepts changes from other
constructions. Success certifies the output. Failure by itself need
not prove that no change exists.

The [small examples](../bend/volume/elimination_check.bend) check
the actual coefficients. At 3 the column $(1/3,2/3)$ needs only the
change with rows $(3,0)$ and $(-2,1)$. Two independent coordinate
poles on the diagonal require determinant 9. A singular matrix could
make both outputs zero for free, so the nonvanishing test is essential.

In [the selected example](../bend/rh/lift_example.bend), take two
orthogonal lifts of lengths 18 and 54. The common scale $1/54$ gives
lengths $1/3$ and 1. The resulting Gram matrix agrees with the earlier
selected pairings. The computed change at 2 is the identity. At 3 it
is $\operatorname{diag}(3,1)$, producing an identity Gram matrix.
With the measured log weights 20 and 30, the two determinant fees
are 0 and 30. [The bridge](../bend/rh/lift_index.bend) uses the same
transformed coordinates for integrality and for the Gram calculation.
It checks the signed order identity against the height table and derives
the two loss inequalities and the integer fee check. This supplies
the [direct calculation](../bend/rh/short_example.bend) at both places.

## Sums of translates

[The composition theorem](../bend/volume/index_sum.bend) abstracts
[the sum argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Core/ModuleIndex.lean#L32-L48).
Split a family into one translate and a remainder. A change of cost
at most $\ell$ makes the first part integral. Acting on the remainder
preserves membership in the previous span. Absorb the integral part,
apply induction, then compose the two changes. The result supplies a
single change of cost at most $h\ell$ for $h$ translates.
`local_index.from_sum` uses this very change to pass the index
bound and the transformed family together to a continuation.

Bend proves this implication given decomposition, the one-translate
certificates, linearity, closure, composition and additivity of the
determinant order. The concrete rational example instead checks the
whole family directly. The general matrix laws, correctness of rational
normalization and the optimality argument above remain in prose.
The full theorem also needs the specific integral submodules, projected
lifts and arithmetic estimates for all required number-field places.

## Changes in a power basis

Take a monic irreducible polynomial $f$ of degree $m$ with
$p$-integral coefficients and a root $s$. Supply an array indexed
by coordinate, vector and power of $s$. [The field calculation](../bend/volume/power_lattice.bend)
checks the shape and uses one of two reductions to the rational lattice.

* **All coefficients.** Expand each column into its $m$ rational
  coefficient columns. A change making them all integral works at
  every image of $s$, since $s$ is integral. The coefficient order
  may be smaller than the full ring of integers, so this can overpay.
* **One simple root.** Choose integral $t$ with $v_p(f(t))\ge n\ge1$
  and $f'(t)$ a unit. Lifting gives an image with $v_p(s-t)\ge n$.
  Evaluate the coordinates at $t$. For $i>0$,
  $s^i-t^i=(s-t)\sum_{h=0}^{i-1}s^h t^{i-1-h}$.
  For each nonconstant coefficient $b_i$ require $n+v_p(b_i)\ge0$.
  The error is integral and remains integral under any integral change.
  This gives exactly the lattice of rational changes at this image.

[The root search](../bend/math/polynomial_place.bend) starts from
a simple residue and tries $t+jp^n$ for $0\le j<p$. Modulo $p^{n+1}$
the residual becomes $f(t)+jp^nf'(t)$, so exactly one digit works.
Bend rechecks the residual, derivative, precision and integrality.

[The mixed calculation](../bend/rh/field_lifts.bend) takes two families
$X,Y$ and computes changes $U,V$ independently. It evaluates
$\det((UX)(VY)^\mathsf{T})$ in the original field with
[the same expansion tree](../bend/volume/field_gram.bend) as for rationals.
To report order $j\ge0$ using the approximation, require
$n+v_p(b_i)\ge j+1$ for nonconstant coefficients of this determinant.
In coefficient mode divide the determinant by $p^j$ and check integral
coefficients and unit field norm. The image orders after division
are then nonnegative and sum to zero.

With weight $w$ the checked identity for the volume contribution
$Y_i$ in [the height table](heights.md#two-images-above-one-prime) is
$$
(Y_i+J_i)+wj=w(v_p(\det U)+v_p(\det V))=2e_i.
$$
The inequality follows from $wj\ge0$. Each prime needs $m$ entries.
Simple roots must be pairwise distinct modulo $p$. Alternatively use
the simultaneous check at every entry. The quadratic run pairs
the original family with its conjugate. Their changes exchange places
at the two roots above 3. The selector uses these inequalities after
summation over embeddings.

## One cubic family, three changes

Take $f(T)=T^3-T+3$. None of $\pm1,\pm3$ is a root, so the cubic is
irreducible over the rationals. Its reduction at 3 has three simple
roots. [The test](../bend/rh/cubic.bend) uses a bilinear pairing on
the rows $(s/3,1)$ and $(1/3,0)$.

| Residue of $s$ | First row of $U$ | Second row of $U$ | Order of $\det U$ |
| --- | --- | --- | ---: |
| 0 | $(1,0)$ | $(0,3)$ | 1 |
| 1 | $(3,0)$ | $(-1,1)$ | 1 |
| −1 | $(3,0)$ | $(1,1)$ | 1 |
| All coefficients | $(3,0)$ | $(0,3)$ | 2 |

The first three Gram determinants are 1. The last is 9.
A coefficient row $(a,b)$ must give $as+b\equiv0\pmod3$. At the
first two roots this forces both $b$ and $a$ divisible by 3. Hence
every row of a single rational change valid at all three images is
divisible by 3. Its determinant is divisible by 9. At one image
the original determinant $-1/3$ already forces one factor of 3.

Bend checks the finite arithmetic. Root lifting, the field
interpretation and minimality arguments are in prose. The caller
supplies the prime and field presentation. Partially split or
ramified places can use coefficient mode. Finding optimal changes
over extension valuation rings and proving the bounds for every
required projected family remain open.
