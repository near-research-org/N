# From local norms to a common volume

This unpacks the short side of `6305be4:math/rh/grh/Scales.lean`.
Use [the shifted data and notation](riemann.md). The [Bend expressions](../bend/rh/short.bend)
and [proofs](../bend/rh/check.bend) share one normalization, loss, row
exponent and family of translates. Their interpretation uses the following
results of the pinned compact proof.

## Height before projection

Let $u$ be the mean of the log nominal weights over **all** infinite
places, $G=\log(g\,\mathrm{rd}_E/(2\pi))$, $c$ the Chowla–Selberg
constant, $s=1+\tfrac12\log a$, and $o=G+15l/2$. Use
[the jet size](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/AdmissibleData.lean#L143-L147)
and the mean ask. Their difference is
$$
j=\log(a!)-(c-G)a-(\log a-1-c-u)a.
$$
For integer $a\ge1$, the trapezoids under $\log t$ on $[1,a]$
have total area $\log(a!)-\tfrac12\log a$. Concavity puts this below
the integral $a\log a-a+1$. This proves the `Stirling` input, including
equality at $a=1$. In `jet_bound` the two occurrences of $c$ cancel,
giving $j\le(u+G)a+s$.

The [level window](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L131-L160)
gives $m(u+G)\le\log N+o$ (`Level`). Expanding
[the row height](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L18-L21)
using the remainder sum over the **tops** gives
$$
h_0=H-R+T(mj-(\log N)a)\le H-R+T(ms+oa)\le H-R+B .
$$
The last inequality uses the parameter estimate `Correction` in
[heightPerRow_le](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L48-L72).
`height_bound` multiplies the two gaps by the nonnegative counts
$m,a$ on opposite sides and the sum by $T$. Both routes contain the
same ordered word $m(u+G)a$.

## One normalization for size and index

Take the union of the nonsplit primes below the secondary cutoff and
the level prime. Write $A$ and $F$ for the sums of allowed losses and
gains there, weighted by $\log p$, with gains zero outside the nonsplit
set. Choose $q$ with exponent $\lfloor A_p-F_p\rfloor$ at each prime,
where the subscripts denote the unweighted local values. Then
$Q=\log q\le A-F$ (`Floor`). The
[loss estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/SizeEstimates.lean#L82-L89)
gives $A\le B$ (`Loss`). The sign of $Q$ is unrestricted.

Start with [short integral columns that span](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L251).
The input squared norm after scaling has exponent $2Q+B$. The
[local size estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L197-L205)
allows an exponent $U\le 2Q+B+h_0+2F+B$ for the output.
[Projection](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean#L58-L60)
allows a common exponent $y\le U+x^{99}$ for every selected squared
norm at every conjugate. One may take equality in both budgets. No
logarithm of a possibly zero norm is required.

`row_bound` adds `LocalNorm` and `Projection`, twice `Floor` plus
twice `Loss`, the height gap and $L-5B-x^{99}\ge0$ (`Allowance`,
eventually since $B\ge xb l^3$ and $b=\exp(x^\epsilon)$). This gives
$y\le H-R+L=h$. For the selected $n$ independent rows
[Hadamard](../bend/volume/README.md) gives a squared covolume bound
$\exp(V)$ with $V=ny$. Thus `short_rows` can use $n\ge0$ directly.

Let $z$ be the number of translates times the column dimension. The
[local recombination argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L154-L169)
uses index costs $z A_p\log p$ at the same primes, zero elsewhere.
Thus $\delta\le zA$ (`LocalIndex`). With $Z=3Dj$,
`index_bound` checks
$$
ZB-\delta=(Z-z)B+z(B-A)+(zA-\delta).
$$
Here $B,z\ge0$ and $z\le Z$ by [filling](filling.md).

The word equalities and the use of nonnegative factors are checked in
Bend. The input estimates, existence of the columns and the interpretation
of the Gram bound remain outside that check.

## Constructing the scale in Bend

The direct route implements the scale construction from
`3bf9ddd:nc/nt/grh/short_forms.n` and `3bf9ddd:nc/nt/grh/scale_log.n`.
Give [the constructor](../bend/rh/normalize.bend) a finite list of
primes with pairwise modular inverses and rational data
$A_p=a_p/d$, $F_p=b_p/d$ on a common positive denominator $d$. It builds
$$
q=\prod_p p^{\lfloor(a_p-b_p)/d\rfloor}
$$
by binary division and multiplication. This is one fixed rational for
every log precision. The [order proof](../bend/math/scale_product.bend)
divides its numerator and denominator back at each site. At another
prime it gives order zero from inverses for the active factors.

Let $Q_i$ be the signed sum of the recovered orders times the measured
prime logs, in units $1/((i+1)2^i)$. Use the same weights for $A_i,F_i$.
`floor` proves $Q_i+F_i\le A_i$ at every precision. `eventually`
uses the [product law](logarithms.md) to replace $Q_i$ by the direct
reading of $q$ with error at most $1/(1+k)$ in log units, eventually
for each $k$. This step allows either sign of the log.

Write $h'=h_0+K$ and $g=h+K$ with the common height shift $K$.
Use $p'$ for the cost of projection. [The cost proof](../bend/rh/short_cost.bend)
takes the projected estimate in shifted units and derives
$$
y+K\le h'+2B+p'+2(Q_i+F_i)
\le h'+4B+p'\le g.
$$
It uses $A_i\le B$, $h'+L\le g+B$ and $5B+p'\le L$. Each determinant
fee must also be at most $z$ times its **own** weighted loss. Adding
gives $\delta\le zA_i\le zB$. [The direct endgame](../bend/rh/endgame.bend)
applies the first bound to the selected rank and uses the second
for those same determinant sites.

In [the example](../bend/rh/short_example.bend) the two-axis selector
returns two columns. At precision 3 the following values use units of
$1/32$ for weighted quantities.

| Prime | Loss | Gain | Order | Log weight | Weighted loss | Fee |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 1/2 | −1 | 20 | 0 | 0 |
| 3 | 1/2 | 7/2 | −3 | 30 | 15 | 30 |

Thus $q=1/54$, $Q_i=-110$, $F_i=115$ and $A_i=B=15$. Truncating
$-1/2$ to zero would give $1/27$ and require $25\le15$. Removing
the loss at 3 would leave its fee unpaid. With $h'=9$, $p'=5$
and $L=80$ the projected bound is $54$, the row ceiling is $74$
and the index attains $2B=30$. The selector and height proofs then
give $169\le 8L$.

This example uses chosen rational data. The general construction leaves
the projected estimate, fee tests, loss budget and height inequalities
as inputs. The symbolic proof above still lists `Floor` and `LocalIndex`
as premises. Neither route produces the geometric data at all scales.

## When each translate needs an integer index

The first run checks the aggregate inequality used in
`4c197a9:bend/rh/check.bend` under `LocalIndex`. The
[local statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L285-L291)
asks for more. Write $\beta=-\operatorname{ord}_p(q)$, $v$ for the
column dimension, $h$ for the number of translates and $w$ for the
measured log weight. There are two rounding operations.

1. The scale must give $F_p-A_p\le\beta<F_p-A_p+1$.
   `normalize.measured` proves both ends by reading the rational back.
   The weighted upper bound on $\log q$ alone misses the strict inequality.
2. The index exponent $\ell$ at one translate is a natural with
   $d\ell\le v a_p$. A fee $e$ covered by these exponents satisfies
   $e\le hw\ell$. [The integer test](../bend/rh/local_index.bend) proves
   that such an $\ell$ exists exactly when
   $e\le hw\lfloor v a_p/d\rfloor$. It then derives $de\le hvwa_p$
   for the existing row and index argument.

At 3 in the first run, $h=2$, $v=1$, $A_3=1/2$ and $w=30$.
The fee 30 meets $hv w A_3=30$ exactly. Yet the only possible $\ell$
is zero, even if the number of translates grows. This rules out
recovering the local integer certificate from the pooled bound alone.

The [second run](../bend/rh/short_example.bend) takes $A_3=1$ and
$F_3=4$. Their difference stays fixed. The selector, matrices and
$q=1/54$ are unchanged. Now $\ell=1$ is available and the loss
budget rises from 15 to 30. Using $L=155$ gives $g=134$ and the
checked conclusion $259\le 8L$. Replacing the scale by $1/108$
would pass the size test, but $\beta=2$ at 2 violates $\beta<3/2$.

The integer equivalence concerns the two numerical inequalities.
The second run now [constructs the change from rational lifts](lattice.md)
and verifies its effect on both rows. Constructing the required
submodules for all translates and proving their index bounds in the
number-field problem remain geometric inputs.

## Building the inputs to projection

The older calculation in `4c197a9:bend/rh/short.bend` uses one
inequality for the local squared norm. The
[chain decomposition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L299-L314)
in the compact proof writes the value as a double sum over tuples of
classes and translations. Its [size estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/LocalStatement.lean#L197-L220)
uses the individual jet bounds and a separate bound on the size of that
sum. Here is a finite version in which the summands can be run.

### Generating the paths

For translation $x$, let $w_x$ be its nonnegative integer weight,
$\phi(g)$ the seed at a class of level zero and $K_j(x,g,h)$ the
signed integer matrix taking class $g$ at level $j$ to class $h$ at
level $j+1$. Keep a common denominator for the coordinates. Define
$$
F_0(x,g)=w_x\phi(g),\qquad
F_{j+1}(x,h)=\sum_{0\le g<n_j}K_j(x,g,h)F_j(x,g).
$$
The requested value is $Z=\sum_x F_d(x,h)$ for a fixed endpoint $h$.
The [generator](../bend/volume/class_chain.bend) takes class counts
in reverse order $[n_{d-1},\ldots,n_0]$. It walks back from $h$,
carrying the chosen $g$ into the preceding level as the new endpoint.
Each step goes on the front of the list, so the seed at $g_0$
encounters $K_0$ first. The translation stays fixed on the walk.

There are two evaluations. `direct` adds each class sum before
applying the next matrix. `paths` distributes the matrices over the
sums and applies the weight once per complete path at the output.
[Linearity of the binary operations](../bend/volume/matrix_linear.bend)
and induction over sums and lifts prove equality on each coordinate,
separately for its positive and negative parts. The proof permits any
remaining sequence of matrices after the current sum. This allows
the induction to move a lift onto that sequence. `energy` transfers
the bound to the direct calculation.

For $N=\prod_{j<d}n_j$, the multiplicity proof gives $N$ paths per
translation and total weight $N\sum_x w_x$. With no stages there is
one empty path per translation. An empty class set gives zero paths.
[The two-translation test](../bend/volume/class_sample.bend) has
two classes at both levels. The first class sum is $(5,11)$ for
translation zero and $(8,14)$ for translation one before weighting.
The next matrices give 43 and 80. Weights 1 and 2 give 203 on eight
paths with total weight 12. Reversing the endpoints inside the matrix
lookup gives 244 with the same counts.

### Averaging at an intermediate level

In the [historical reduction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L298-L326)
joint invariance gives right invariance of the combined integrand.
[The class integral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Hecke/ClassMean.lean#L24-L39)
normalizes the level subgroup to volume one. With
[trivial stabilizers](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Hecke/ClassMean.lean#L106-L116)
this gives one contribution per double coset.

Here is the reduction for a finite action. Choose any one level with
$n$ points. Number its $r$ proposed representatives first. Let
$a(k,g)$ be the image of representative $g$ under element $k$ of a
group of order $q>0$, with $a(0,g)=g$. Fix a target and coordinate.
For each point $p$, keep just that point at the chosen level. Sum
all paths through it, including **all** translations with their weights.
Write $f(p)$ for the resulting signed coordinate. Let $Z_m$ be the
same coordinate of the original calculation with that level restricted
to $0,\ldots,m-1$.

The [proof for a single point](../bend/volume/class_slice.bend)
keeps both adjacent matrices. It proves $Z_0=0$ and
$Z_{p+1}=f(p)+Z_p$ on each of the two unsigned components.
At a later lift it carries the matrix into the remaining sequence,
and at a sum it regroups the contributions by point. Consequently
$Z_m=\sum_{p<m}f(p)$ at every intermediate level.

The [finite mean](../bend/volume/class_mean.bend) checks two facts.

1. The $qr$ labels $a(k,g)$ form a permutation of $0,\ldots,n-1$.
   [Deletion one label at a time](../bend/volume/reindex.bend)
   catches missing points, overlaps and stabilizer repetitions even
   when the values agree.
2. $f(a(k,g))=f(g)$ for every supplied image. Equality of signed
   values uses cross addition, allowing a common offset in their
   two components.

Reindexing and summing give
$$
Z_n=\sum_{g<r}\sum_{k<q} f(a(k,g))=q Z_r .
$$
The [division proof](../bend/volume/rail_balance.bend) removes the
common offset and proves exact binary division by $q$.
[The resulting theorem](../bend/volume/class_descent.bend) identifies
the normalized coordinate of the full chain with the coordinate
computed using representatives alone. The divisor is the number of
images **per representative**. Dividing by $n$ instead would average
over the representatives as well.

In the [two-translation example](../bend/volume/mean_sample.bend)
the two individual contributions are $(3,-5,4,-7)$ and $(-1,2,-2,4)$.
The action interchanges $0,2$ and $1,3$. Neither term is invariant.
Their sum $(2,-3,2,-3)$ is invariant. The unreduced components sum
to 13 and 15, so the signed integral is $(13-15)/2=-1$, equal to
$2-3$. Doubling the second weight breaks invariance.

The theorem only needs the checked covering and signed equalities.
It also applies to partitions without a group law.

### Deriving invariance before evaluation

In the [compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean#L121-L132),
the action fixes an element of the paired tensor space. Flattening
the pairs and applying any linear test preserves this equality.
The [preceding step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L119-L151)
uses a permutation of cosets, preservation of their cover multiplicities
and equivariance of evaluation. Bend implements two finite instances of
this reasoning.

**Changing both signs.** At a pair of intermediate points let each
incoming matrix $A$ and outgoing matrix $B$ change to $-A$ and $-B$.
[Negation](../bend/volume/sign_pair.bend) exchanges the two binary
components of a signed entry. The identity $(-b)(-a)=ba$ holds on
the stored components themselves, by [commutativity of binary
addition](../bend/adder/symmetry.bend). It holds before summing over
any matrix index. [The proof for a chain](../bend/volume/paired_lift.bend)
pushes the sign through the incoming sum, cancels it at the next
matrix and preserves equality through subsequent sums and lifts.
This proves the joint equality for every seed, weight list of the
checked length and coordinate. The [quadratic calculation](../bend/volume/chain_sample.bend)
supplies the two pairs of matrix identities for arbitrary target $h$.

**Moving terms of a weighted sum.** Let $v_j$ be the vector at
label $j$, $m_j$ its positive cover multiplicity and $D$ a positive
common denominator. [The checker](../bend/volume/fixed_sum.bend)
constructs binary weights $c_j$ by division and proves $c_jm_j=D$.
It checks the matrix dimensions, a permutation $\pi$ of the labels,
$m_{\pi(j)}=m_j$ and $K v_j=v_{\pi(j)}$. Thus for every subsequent
matrix chain $L$ and every coordinate $i$,
$$
\left(L K\sum_j c_j v_j\right)_i
=\sum_j c_{\pi(j)}(L v_{\pi(j)})_i
=\left(L\sum_j c_j v_j\right)_i.
$$
[The linear test](../bend/volume/linear_test.bend) proves this with
signed equality, so both stored components may increase together.
[The averaging theorem](../bend/volume/fixed_mean.bend) lets each
image use a finite sequence of such actions followed by its
representative's test. With a covering of the points it proves the
same factor $q$ as above. The permutations act on the labels of the
sum. They may have fixed points even when the action on the points
being averaged is free.

In the [three-term example](../bend/volume/datum_sample.bend), take
$u_x=(x,1)$ for $x=0,2,1$, $v_x=u_x\otimes u_x$ and multiplicities
$1,1,2$. With $D=2$ the weights are $2,2,1$. The reflection
$A(x,y)=(2y-x,y)$ exchanges the first two inputs and fixes the third.
The action $K=A\otimes A$ fixes the cleared sum $(9,5,5,5)$.
Its first coordinate changes representation from $9-0$ to $29-20$.
The first coordinate and the difference of last and first give
representative values $9$ and $-4$. Including their two images gives
$68-58=2(9-4)$. Replacing $2y-x$ with $y-x$ leaves the last coordinate
unchanged but fails the vector check.

These results certify supplied finite actions. The adelic classes,
the reduction of the integral to those finite data and the admissible
expansion in translates with the required bounds remain open in N.

### Computing the cover multiplicities

The [compact definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IntegralAsCosetSum.lean#L17-L21)
counts cosets whose inverse action sends a point into a finite cut.
The [integral calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IntegralAsCosetSum.lean#L78-L104)
uses the sum of their reciprocal multiplicities.

Given a finite cut $T$ and numbered representatives, [Bend](../bend/volume/cut.bend)
forms $H(t)=\{k:k^{-1}t\in T\}$ by testing membership once per label.
Let $m(t)=|H(t)|$. For every $k\in H(t)$, a checked reindexing
from $H(t)$ onto $H(k^{-1}t)$ proves their sizes equal. The checker
requires $D>0$ and exact division $c(t)m(t)=D$. This excludes an
uncovered point. Summing the actual weights at the inverse images gives
$$
\sum_{k\in H(t)} c(k^{-1}t)=m(t)c(t)=D.
$$
Consequently the weighted sum of arbitrary readings over any list
of covered points is $D$ times their ordinary sum. This proof uses
the finite reindexings alone.

### Unfolding a finite sum

We can now regroup the contributions by **cut point**. Given a finite domain
$Y$, let $a_k$ and $b_k$ be the proposed forward and inverse maps for
representative $k$. For each $k$ the [checker](../bend/volume/unfold.bend)
filters the domain to those $t$ with $b_k(t)\in T$. It checks that
their inverse images form a permutation of $T$ and that
$a_k(b_k(t))=t$ on every hit. Neither test reads the vectors.

Let $f$ assign a signed vector to each point. For any subsequent
matrix chain and coordinate, write $L$ for the resulting linear test.
Induction on the number of representatives gives
$$
\sum_{x\in T} c(x) L\left(\sum_k f(a_k(x))\right)
=\sum_{t\in Y}\left(\sum_{k\in H(t)}c(b_k(t))\right)L(f(t))
=D\sum_{t\in Y}L(f(t)).
$$
At each step, removing one representative on the left removes
precisely its hits on the right. The weights stay fixed at the
values for the whole cover during this induction. The last equality
uses the partition identity above. [The table proof](../bend/volume/unfold_table.bend)
applies this to both stored components of each coordinate of the
actual matrix computation. [The traversal lemma](../bend/volume/table_fold.bend)
accounts for the table's descending index order.

In the [example](../bend/volume/datum_sample.bend) the cut is
$\{0,1,2\}$. The two representatives are the identity and the
involution exchanging $0,3$ and $1,4$ and fixing $2$. The second
copy of the cut is $\{3,4,2\}$. Thus the multiplicities on the
first copy are $1,1,2$. These computed counts supply the weighted
table used by the tensor calculation above.

[Regrouping by cut point](../bend/volume/unfold_sample.bend) gives,
for arbitrary vectors $f_0,\ldots,f_4$,
$$
2(f_0+f_3)+2(f_1+f_4)+(f_2+f_2)=2\sum_{j=0}^4 f_j.
$$
The proof works on both binary components after any further sequence
of matrix maps. Extending the three tensor values by $f_3=f_0$ and
$f_4=f_1$ makes each pair twice its cut value. Cancelling the factor
of two identifies the five-point sum with the three-term calculation.

### Choosing the finite cut and its denominator

Following the [orbit construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IntegralAsCosetSum.lean#L26-L51),
[the finite search](../bend/volume/stage_cut.bend) takes the first
uncovered candidate and adds its subgroup images, discarding duplicates.
It checks that the supplied subgroup maps permute the cut and tries
successive powers of the level norm for $D$. The last candidate must
still pass all exact division and covering checks. The resulting
certificate works for every vector input and subsequent matrix test.

[The path count and mass bound](../bend/volume/table_mass.bend)
give one path per cut point. Each coefficient satisfies $c(x)m(x)=D$
with $m(x)\ge 1$. Thus the total weight of the emitted paths is at most
$D|T|$. Dividing by $D$ gives a sum of absolute coefficients at most
$|T|$. These rational coefficients are fixed by every field automorphism.
This is the one-stage estimate used in the [unfolding induction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L95-L120).

In the [seven-point test](../bend/volume/stage_sample.bend), three
rotations act on two triangles and fix a seventh point. The subgroup
interchanges corresponding vertices. The scan selects points $5,2,6$.
Their multiplicities are $1,1,3$, so $D=3$ gives weights $3,3,1$.
The input at label $t$ has stored components $(t,1)$. The original
sum gives $(21,7)$ and the cleared table gives $(63,21)$. Reversing
only the forward map fails even though each triangle still contains
the same three values.

There is also a [general obstruction](../bend/volume/fixed_point.bend).
A point fixed by all $r\ge 2$ representatives has multiplicity zero
if omitted and $r$ if included. Either it is uncovered or $r$ must
divide $D$. When $q$ is invertible modulo $r$, so is every $q^e$.
Hence no such power works. For the triangles this excludes every
power of two for **every** candidate cut. This conclusion uses the
fixed point, independently of the search limit.

### Composing finite cuts

Take one checked cover at each of $s$ stages. Each has its own
domain $Y_j$, cut $T_j$, maps $a_{jk}$ and denominator $D_j$.
Let $f$ take a **whole tuple** to a signed vector. It can depend
jointly on every entry. For each matrix chain, coordinate and stored
component, [Bend proves](../bend/volume/multi_cut.bend)
$$
\sum_{x\in\prod_j T_j}\left(\prod_j c_j(x_j)\right)
 L\left(\sum_{k_1,\ldots,k_s}
 f(a_{1k_1}(x_1),\ldots,a_{sk_s}(x_s))\right)
=\left(\prod_j D_j\right)L\left(\sum_{t\in\prod_j Y_j}f(t)\right).
$$
With no stages both sides evaluate $f$ on the empty tuple. For the
induction step, hold the other labels fixed. [The one-stage proof](../bend/volume/tuple_cut.bend)
works in that context. [Linearity](../bend/volume/tuple.bend) lets
the other labels range over their images, retaining every repetition.
[Pushing the weights to the leaves](../bend/volume/combine.bend) gives
the same reading as multiplying after each inner sum.

The [path count](../bend/volume/plan_size.bend) is $\prod_j |T_j|$,
counting a tuple of cut points once, with the sum over images inside
its leaf. The total integer weight is $\prod_j\sum_{x\in T_j}c_j(x)$.
With exact positive multiplicities and $|T_j|\le B$, [this is at most](../bend/volume/plan_bound.bend)
$B^s\prod_j D_j$. If $m_jD_j=q^{e_j}$ for a common positive $q$,
[multiplying each leaf weight](../bend/volume/plan_power.bend) by
$\prod_j m_j$ changes the denominator to $q^{\sum_j e_j}$ and keeps
the normalized bound $B^s$. This is the rational product case of
[composition of admissible combinations](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/AdmissibleComb.lean#L27-L41).

In the [mixed example](../bend/volume/multi_sample.bend) give
$(1,6)$ value $2$, $(4,3)$ value $-1$ and all other pairs zero.
The five-point and seven-point cuts give nine paths of total weight
$35$. The ordinary sum has stored components $(2,1)$, the cleared
sum $(12,6)$ and the sum at denominator $6^2$ has $(72,36)$.
Dropping two copies of the fixed point $6$ changes $(12,6)$ to
$(4,6)$ while preserving both path count and total weight. This
explains why the cover identity and the size check are separate.

### Symmetry of the joint sum

The [historical induction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L81-L87)
requires the same weighted sum to be fixed by **every** linear map
realizing a specified action on its inputs. The [induction step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L123-L126)
moves one cut at a time. Here is its finite signed version.

Write $v(x)$ for the vector at a whole tuple of cut points. In the
unfolding formula above this is the inner sum over all images. Let
$\pi$ act separately by a permutation $\pi_j$ at each stage. Check
that $K v(x)=v(\pi x)$ on each tuple. For matching weights it suffices
to [reindex the covering representatives](../bend/volume/cover_action.bend)
at $x_j$ onto those at $\pi_j x_j$. This preserves the count, as in
[the multiplicity lemma](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IntegralAsCosetSum.lean#L17-L21).
With $c(x)=\prod_j D_j/m_j(x_j)$, this gives
$
L K\sum_x c(x)v(x)
=\sum_x c(\pi x)Lv(\pi x)
=L\sum_x c(x)v(x).
$
[The proof](../bend/volume/plan_action.bend) works for any finite
depth and any later matrix chain $L$. Inside each branch,
[lift signed equality](../bend/volume/layer_lift.bend) through the
common weight and addition. [Restore the original order](../bend/volume/layer_exchange.bend)
at the head of that branch before returning to its parent. This uses
no independence of the factors of $v$. Each [successive action](../bend/volume/action_word.bend)
can use different permutations on the same plan. Apply the first
identity with all later actions included in $L$, then repeat.

[Unfolding](../bend/volume/ordinary_action.bend) gives the same
positive factor $\prod_j D_j$ on the two sides. [Cancellation](../bend/volume/transfer_action.bend)
applies after moving negative terms to opposite sides. This proves
invariance on the original domain even when the stored positive and
negative parts change.

[Example](../bend/volume/action_sample.bend). Use two copies of the
five-point cover. Give labels $0,1,2,3,4$ values $0,2,1,0,2$.
On an ordered pair $(x,y)$, take $b$ from $y$ and $a$ from $x$ when
$y=2$, otherwise $a=b$. Sum $(ab,a,b,1)$ over all 25 pairs. The
result is $(45,25,25,25)$. The nine weighted cut tuples give exactly
four times this vector. Swapping $0,1$ on both cuts changes each
factor $z$ to $2-z$. The first coordinate becomes $145-100$,
and its cleared version becomes $580-400$. The example also checks
the two individual swaps and their composition.

There is a trap in testing only the final vector. Adding $a-b$ to
$ab$ leaves all four totals unchanged. Yet on the cut tuple $(0,2)$
each of its four images has $a-b=-1$. The checker rejects this
matrix with the identity permutation. Thus agreement on the total
cannot certify the proposed action on the inputs.

The finite result needs the action and the tuple identities. Deriving
these for the adelic data and constructing the bounded expansion in
[the good datum argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean#L118-L132)
remain open.

### Projecting paired translations

In the [paired translation sum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L342-L347)
a single vector of residues supplies shifts in a last column and a
conjugate last row. The [projection argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean#L84-L97)
uses the box conditions on these two sides to isolate the zero
residue. [Expanding all pairs](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean#L99-L114)
also incurs a cost in the number of terms.

Here is the finite calculation. Take $f$ places, modulus $N>0$,
and middle ranks $r_1,\ldots,r_s$. Use one digit per coordinate per
place, so $d=f\sum_i r_i$. For each position specify which member of
the pair sees its residue. Store a digit $a$ in the corresponding
column or row, as $(a,0)$ or $(0,a)$. These labels identify local
residue classes in the two charts. [Packing and unpacking](../bend/math/radix_complete.bend)
give all codes $0\le j<N^d$. [Recombining](../bend/volume/split_residue.bend)
the entries in each position and packing again recovers $j$.

At a coordinate with residue $a$, test whether $(kN+a)/N$ is integral
by dividing its numerator. [Euclidean division](../bend/volume/integral_box.bend)
returns remainder $a$ for every natural offset $k$ since $a<N$.
Each position and side may use a different offset. Thus the box
condition on both sides holds exactly at the zero residue. A repeated
residue in a supplied sum contributes twice. Discarding either side
can also admit a second term.

For a weighted tree $t$, let $L_j$ be a supplied chain of signed
linear maps with $L_0$ the empty chain. Write $E(t)$ for the sum
with $L_jt$ stored at the paired coordinates of $j$.
[Coefficient recovery](../bend/volume/translated.bend) holds at
every index, before reading a vector coordinate. Selecting the
origin $P$ therefore gives $PE(t)=t$. [Re-expansion](../bend/volume/vacuum.bend)
fixes the image and satisfies $(EP)^2=EP$ on arbitrary input sums.

Counting the actual matrix paths, or summing their integer weights,
multiplies the input amount by exactly $N^d$. If $r_i\le r$ for
each $i$, the [rank bound](../bend/volume/translate_rank.bend) is
$
N^{f\sum_i r_i}\le (N^{fr})^s.
$
This counts the expansion. The norm of a matrix on each path needs
its own estimate.

For a certified word $K$ fixing the input, [the symmetry proof](../bend/volume/translate_action.bend)
with suffix $L_j$ followed by any later test gives
$\sum_j L_j K t=\sum_j L_j t$. The order is essential. Take the
[previous example](../bend/volume/vacuum_sample.bend) with input
$(180,100,100,100)$, four binary translations, a swap of the two
blocks on the first factor and a sign change on the second.
There are 36 paths of total weight 100. Summing after the two input
swaps gives $(560,0,560,0)$ as before. Applying their simultaneous
reflection **after** summing gives $(-560,0,-560,0)$.

The proof uses a supplied split into local coordinates. The next
step constructs linear maps for these coordinates. Identifying the
adelic box projection with the finite residue test remains open.

### The phase of a translation

The [historical expansion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GoodDatumExists.lean#L107-L114)
combines two translations by using the [operator product](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Construction/Projections.lean#L26-L33).
The factor in front has [finite order](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/AdditiveCharBasic.lean#L15-L16).
We can derive both facts in split residue coordinates.

Fix a modulus $N\ge 2$. In the split ring
$(\mathbb Z/N)^2$, conjugation exchanges the entries and trace
adds them. Take the trace-one element $e=(1,0)$. For the outer
translation $u=(a,b)$ and inner translation $v=(c,d)$,
$\operatorname{Tr}(\bar e\,\bar v\cdot u)=b\cdot c$.
Write $z=\exp(2\pi\mathrm i/N)$. On a basis state $z^r|x\rangle$,
shift the position by $a$ and add $b\cdot x$ to the phase exponent.
[The product proof](../bend/math/weyl.bend) gives
$
 W(a,b)W(c,d)=z^{b\cdot c}W(a+c,b+d).
$
Indeed the second exponent increment is $b\cdot(x+c)$, so the
cross term is forced by the order of evaluation. Reducing the
position after every move preserves this calculation by
[modular arithmetic](../bend/math/cyclic_pair.bend).
[Collecting any word](../bend/math/weyl_word.bend) into one
displacement, one frequency and one phase gives the same state as
running all its moves. Multiplying the scalar $N$ times gives phase
zero. For the [split layouts](../bend/volume/split_weyl.bend) above,
each product in the cross term vanishes by complementary support.
This proves why the two factors in that case can be composed
without a phase correction.

**A closed position with a changing phase.** Write $X=W(a,0)$ and
$Z=W(0,b)$. For the word $ZXZ^{-1}X^{-1}$, each lap returns to
$x$ with phase increment $b\cdot a$. The [loop proof](../bend/math/weyl_loop.bend)
covers any number of laps. A full return occurs by lap $N$.
When $b\cdot a=1$ the intermediate phase starting from zero is $j$
for every $0<j<N$. Hence $N$ is the first return in the stored
state. The [examples](../bend/examples/check.bend) also include
pairing two modulo six, with return after three laps.

**Signed coordinates.** Store $1,z,\ldots,z^{N-2}$ and write
$z^{N-1}$ as minus their sum. At coordinate $i<N-1$ a power $z^r$
contributes $[r=i]-[r=N-1]$ with $r$ reduced. A complete period
starting anywhere [visits each residue once](../bend/math/character.bend).
Thus in [each matrix row](../bend/volume/phase_row.bend) the omitted
column equals minus the sum of the others, even after a phase shift.
This representation specializes to a primitive complex root. For
composite $N$ there can be additional relations, so comparing
stored coefficients can miss equal complex values.

The [matrix builder](../bend/volume/weyl_matrix.bend) uses the
collected operator. [Every generated block](../bend/volume/weyl_block.bend)
agrees with evaluating the word separately on its input powers.
The [binary experiment](../bend/volume/vacuum_sample.bend) now derives
its swap and sign matrices from the positions of the two residues.
For $N=3$, [one lap](../bend/volume/weyl_sample.bend) acts on each
position by $(u,v)\mapsto(-v,u-v)$. Thus $(1,0)$ visits $(0,1)$,
then $(-1,-1)$, then $(1,0)$. Summing the three modulations keeps
three copies at position zero and cancels at positions one and two.

### Which positions can the probes distinguish?

The historical [character datum](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L134-L136)
applies [a character defined using the negative residue lift](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L89-L91)
to a dot product. A choice of root $z$ gives a concrete question.
Given the exponents on the coordinate vectors, can we recover the
exponent on every input? Can we then recover an input signal from
all its character readings?

**Recovering the rule.** Suppose $f$ is additive modulo $N$ on lists
of natural representatives with trailing zeros understood. Take
$w_j=f(e_j)\bmod N$. The [basis proof](../bend/math/character_basis.bend)
first evaluates additivity on two copies of a zero vector. Cancelling
one copy forces exponent zero there. Removing a unit from one
coordinate then removes $w_j$ from the exponent. Induction gives
$f(v)=w\cdot v\bmod N$ and each coordinate of $w$ is unique modulo
$N$. On the coordinatewise product of a probe $j$ and a position
$x$, [one Weyl modulation](../bend/math/dual.bend) with frequency
$w j$ therefore produces the desired phase. Repeated places in
a dot product use the same local weight on each of their entries.

**Recovering the signal.** Give each of $d$ coordinates a unit weight.
For a pulse $z^a$ at $x$ and a target $y$, multiply the forward
reading by the conjugate target phase and sum over the entire box.
The [direct reader](../bend/math/probe_sum.bend) runs a Weyl move on
$x-y$ for each probe. The count of each power agrees with accumulating
the exponent one digit at a time. When every nonzero residue is a unit,
$$
\sum_{j\in(\mathbb Z/N)^d} z^{a+(w j)\cdot(x-y)}
=\begin{cases}
N^d z^a & x\equiv y\pmod N,\\
0 & \text{otherwise}.
\end{cases}
$$
Indeed $k=w(x-y)\bmod N$ vanishes precisely at matching positions.
Otherwise hold the earlier digits fixed and vary the last digit with
nonzero $k_i$. Its [affine orbit](../bend/math/affine_character.bend)
visits every power once, since multiplication by $k_i$ has a checked
inverse. The later digits repeat this sum. Thus each retained power
occurs as often as the omitted one. This [cancellation](../bend/math/fourier.bend)
also works at composite modulus whenever that last nonzero step is a
unit. [Signed inversion](../bend/volume/fourier_sum.bend) sums over all
pulses with their multiplicities, including repeated positions. It
returns the original coefficient multiplied by $N^d$, with no division
or rounding.

**A lost coordinate.** At $N=3$, take weights $(2,1)$ and the
[two-position signal](../bend/volume/fourier_sample.bend) with
$4+3z$ at $(1,2)$ and $7z^2$ at $(1,1)$. The nine probes recover
$(36,27)$ and $(-63,-63)$. Set the second weight to zero. Now the
difference of these positions gives zero phase increment for
**every** probe. Both targets read $(-27,-36)$, their sum. The
guard rejects that weight vector.

### Why only units contribute

The [historical Fourier operator](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L104-L117)
restricts the last entry to units. The reason comes from the input.
Group the matrices by their bottom-right entry $t$, one residue at
each split place. Let $R_t$ be the lift of that indicator, followed
by the diagonal action on the output. All the matrices in a group
have the same character factor $\psi_N(t)$.

At a nonunit $t$, the [field check](../bend/math/unit_support.bend)
finds a place $i$ with $t_i=0$. Multiplying by a scalar unit at $i$
and by one at every other place preserves the indicator. For a
ramified input, write $\phi=v_i-\pi(c_i)v_i$ for such a scalar.
The [general proof](../bend/volume/unit_lift.bend) takes this witness
separately at each place. Equivariance gives
$R_t(\pi(c_i)v_i)=R_t(v_i)$, so linearity gives $R_t(\phi)=0$.
This proves cancellation after grouping. One particular full column
over $t$ can move to another under the scalar.

**Constructing the surviving matrices.** At one place, write the
desired column as $(u,t)$, with $rt=1$ in the residue field.
The [completion](../bend/math/last_axis.bend) maps $(x,a)$ to
$(x+rub,b)$ with $b=u^\top x+ta$. Its last row and column have
the prescribed entries. To reverse it, subtract $rub$ from the
first output, then take $a=r(b-u^\top x)$. Both compositions
recover the reduced input. [Applying the matrices](../bend/math/split_lift.bend)
to the last basis vector at all places gives the entire column $y$.
This supplies a finite choice of the [required matrices](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L96-L102).

**Two expressions for a surviving group.** Write $B$ for the lift
of the last-column basis test, $D,D'$ for the two diagonal actions
and $\kappa_y$ for the chosen matrix lift. Expand the indicator at
$t$ by full columns, then independently by full rows. Under the
[equivariance and diagonal identities](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L138-L146),
the [finite transfer](../bend/volume/fourier_lift.bend) gives
$$
R_t(\phi)=\sum_{y_{\rm last}=t}D'\pi'(\kappa_y)B\phi
         =\sum_{y_{\rm last}=t}\gamma B D\pi(\kappa_y)\phi .
$$
The proof takes the two indicator expansions and the action identities
as inputs. Multiplying each group by $\psi_N(t)$ and adding now
gives the two routes in the [historical argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/NamesAtSplitLevel.lean#L196-L227).

**A direct check of the restriction.** Start with a sparse signal and
apply one difference $1-\pi(c_i)$ at each place. In the residue action
these scalars commute. The [expansion](../bend/math/ramified.bend)
matches every positive path ending at a nonunit with a negative one.
The [signed sum](../bend/volume/ramified_sum.bend) proves equality
of every stored coefficient on the full box and on the unit groups
read through the completed matrices. At two ternary places, the
[example](../bend/volume/ramified_sample.bend) has five positive and
five negative contributions at $(0,2)$ in the same phase. All nine
groups give $-6+3z$, as do the four unit groups. With no difference
factor, a pulse at zero gives 1 on the full box and 0 on the unit
groups.

The direct check measures only the corner of the residue action.
Identifying the historical operator still requires the adelic
matrix lifts, the action identities for those lifts, the indicator
expansions for the actual spaces, and the trace and conductor
calculation for $\psi_N$. Admissibility of the translations also
remains open here.

### Measuring a phase change

The [historical inner product](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Construction/Projections.lean#L35-L36)
is unchanged by a simultaneous translation. The ordinary squared
length of the stored coefficients can change even in a single lap.
In the ternary example $(0,1)$ goes to $(-1,-1)$. The squared length
doubles although the two values are $z$ and $z^2$.

Append a zero at the omitted power of every position. For each
resulting list $c=(c_0,\ldots,c_{N-1})$ use the integer
$$
 E(c)=\sum_{i,j=0}^{N-1}(c_i-c_j)^2.
$$
Sum this over all positions. The ternary value is
$4(u^2-uv+v^2)$, equal to 4 on all three states of the lap.

**What Bend proves.** For phase advance $e$, the new coefficient
at $i$ is $c_{i-e}-c_{N-1-e}$ with subscripts modulo $N$.
Indeed multiplication by $z^e$ cycles the slots. Subtracting a
common value resets the final slot to zero and changes the
polynomial by a multiple of $1+z+\cdots+z^{N-1}$. The
[common value cancels](../bend/volume/phase_distance.bend)
in every signed difference. [Reindexing](../bend/math/cyclic_sum.bend)
the two sums separately proves [invariance](../bend/volume/phase_energy.bend)
of $E$. The same reindexing applies along each position coordinate
even when the phase depends on the entire input position.

[The direct action](../bend/volume/weyl_field.bend) reads a requested
output block by undoing the displacement and applying the phase at the
recovered source. The theorem `exact` proves equality of the two
totals for every word and input at the word's rank. No matrix or
permutation certificate is required. [The dense calculation](../bend/volume/weyl_energy.bend)
checks dimensions and signed coefficients at every step and proves
preservation for accepted chains. Agreement of the two implementations
on arbitrary dense inputs still requires this check.
[The tests](../bend/volume/energy_sample.bend) reject a reversed
phase with the correct energy. A ternary vector occupying all
positions retains 100 through three different words. The rank-two
binary case sends $(1,2,3,4)$ to $(-3,4,1,-2)$ and retains 60.

**The coefficient bound.** Expanding the differences gives
$$
 E(c)=2N\sum_i c_i^2-2\left(\sum_i c_i\right)^2
 = 2\sum_{r=1}^{N-1}\left|\sum_i c_i z^{ri}\right|^2 .
$$
For the first equality, [polarization](../bend/volume/phase_polar.bend)
expands each squared difference with positive and negative parts
kept separate. [Summing over both indices](../bend/volume/phase_moment.bend)
gives the first equality in Bend. The second equality is in prose.
Include $r=0$ first. Each cross term with
distinct indices sums to zero by the finite geometric series, and
each diagonal term occurs $N$ times. Removing $r=0$ subtracts the
squared coefficient sum. Thus this is a sum over **all** nontrivial
roots. For example $1+z^2$ vanishes at $\mathrm i$ but equals 2
at $-1$, giving $E=8$ for $N=4$. The invariant alone cannot recover
the value at a selected root.

Write $v=(c_{xi})$ with $x$ indexing positions. Let $C(v)$ be its
squared coefficient norm and let $D(v)=\sum_x(\sum_i c_{xi})^2$.
The [pairs involving the omitted zero](../bend/volume/phase_lower.bend)
contribute $2C(v)$, even if the zero is stored as two equal nonzero
binary components. The [field proof](../bend/volume/phase_budget.bend)
therefore gives the following for the output $w$ of every word.
$$
C(w)\le \tfrac12\sum_x E(c_x)=N C(v)-D(v)\le N C(v).
$$
The middle expression depends only on the input. It needs one
sum and one sum of squares per block. The [layout proof](../bend/volume/phase_layout.bend)
identifies $C$ with the flat vector norm, although the residue
iteration visits the low digit first. Hence [a checked matrix chain](../bend/volume/phase_chain.bend)
at one modulus and rank pays this price **once**. For the
[ternary input](../bend/volume/budget_sample.bend) with blocks
$(1,-3),(1,2),(-3,-3)$ the price is $3\cdot33-49=50$. The actual
squared norm after the three words is 21. The actual adelic inner
product and height normalization still need an identification with
the geometric data.

### Keeping the relative phase

The [historical identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/Construction/Projections.lean#L35-L36)
uses two inputs to the same translation. The sum of squares above
loses their relative phase. Keep the product of one conjugate block
with the other instead. For $v,w$ at one position, form the
[cyclic correlations](../bend/volume/phase_correlation.bend)
$$
C_l(v,w)=\sum_{i=0}^{N-1} v_i w_{i+l},\qquad
I_{l,r}(v,w)=C_l(v,w)-C_r(v,w),
$$
with indices reduced modulo $N$. For a field, add these differences
over all positions. Taking $r=N-1$ returns the coefficients in the
same basis as the inputs.

**The finite proof.** At a source position the two shifted blocks
subtract their respective final coefficients $t,u$. Reindexing a
full cycle gives
$$
C'_l=C_l-u\sum_i v_i-t\sum_i w_i+Ntu .
$$
[The product expansion](../bend/volume/phase_product.bend) keeps the
two signs separate. [The correction](../bend/volume/phase_shift.bend)
is independent of $l$, so the same quantity cancels on the two
sides of every difference. [Matching signed coefficients](../bend/volume/phase_match.bend)
allows a computed matrix output to carry a common offset on its two
binary components. Reindexing the [position box](../bend/math/cyclic_box.bend)
then proves [invariance of every $I_{l,r}$](../bend/volume/weyl_inner.bend)
for arbitrary direct words and for matrix chains checked on both
inputs. [Exchanging the inputs](../bend/volume/phase_adjoint.bend)
reverses both lags.

**Reading a root.** For any $z^N=1$ with $z\ne1$, multiply out the
two polynomials. The pair $i,j$ contributes at lag $j-i$. Thus
$$
\overline{v(z)}\,w(z)=\sum_l C_l z^l
=\sum_l I_{l,r}z^l
$$
because $\sum_l z^l=0$. This passage to arbitrary complex numbers
is in prose. The finite coefficient identities hold simultaneously,
including at composite moduli where evaluation can lose information.

At $N=4$, take $z=\mathrm i$. The [two output coordinates](../bend/volume/weyl_gaussian.bend)
are $I_{0,2}$ and $I_{1,3}$. On the diagonal, Bend proves
[the block identity](../bend/volume/phase_gaussian.bend)
$I_{0,2}(v,v)=(v_0-v_2)^2+(v_1-v_3)^2$ and preservation of the
sum of these squares over all positions. Now $1+z^2$ has squared
norm zero at this root despite its phase energy of 8.

In the [two-input test](../bend/volume/inner_sample.bend), the
nonzero values at position one are $1-\mathrm i$ and $-2+3\mathrm i$.
Applying modulation followed by displacement to both preserves
$-5+\mathrm i$. Omitting modulation on the second field changes the
product to $1+5\mathrm i$. The squared norms remain 2 and 13.
The example distinguishes a wrong relative phase even when both
individual norm tests pass.

### Counting the reduced matrices

The [unfolding proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L115-L123)
uses its size bound when the twist has no selected places. Two
different numbers enter here. The [level norm](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L195)
is then an empty product, hence one. The [residue ring size](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/PairTensorData.lean#L188-L189)
at the principal level is $g^f$. It controls the number of possible matrices.

For the first number, if each $D_j$ divides a power of one then
$D_j=1$. Since the positive multiplicity times its cleared weight
equals $D_j$, every weight is one. [Bend proves](../bend/volume/level_one.bend)
that the total weight is exactly the number of paths, and the
unfolded sum agrees with the original sum without any rescaling.

For the second number, the [index argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Unitary/CongruenceLevel.lean#L394-L402)
bounds the image of reduction by the number of square matrices.
Given matrix labels for the cut representatives, [Bend](../bend/volume/level_image.bend)
checks that each matrix has exactly $d_j^2$ entries and that the
codes of their reductions are distinct. [Packing](../bend/math/radix.bend)
uses base $g^f$. Every code lies below $(g^f)^{d_j^2}$.
[Sorting just those codes](../bend/volume/finite_image.bend) and
checking strict descent gives the bound on the number of cut points.
This count uses only the labels of ring elements. It needs no
identification of the residue ring with the integers modulo $g^f$.

The [block dimensions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/IndexTypes.lean#L248-L275)
give $d_j=r+jt$. Using the rank parameters in
`6305be4:math/rh/grh/Scales.lean`, put $t=5r$ and
$n_m=\max(r+1-m,0)+m(t+1)$. [The rank comparison](../bend/volume/level_rank.bend)
gives $d_j\le n_m$ for $j\le m$. For $s\le m$ stages the
[combined bound](../bend/volume/level_plan.bend) is
$$
\prod_{j<s}|T_j|
\le (g^f)^{\sum_{j<s}(r+jt)^2}
\le \left(g^{f n_m^2}\right)^s.
$$
The last base is the historical [cutBound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/GradingsOfY.lean#L211-L212).
The first inequality retains the smaller ranks of the early stages.

In the [example](../bend/volume/level_sample.bend) the six vertices
of the two triangles are exactly the invertible two-by-two matrices
over the two-element field. Left multiplication by
$\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ rotates
each triangle. Swapping columns exchanges them. The cut picks
one vertex per triangle. Its two weights are both one. Summing the
packed labels and counting the elements gives $(60,6)$ by either
route. Replacing one representative with a different integer lift
of the other leaves the cut size unchanged and fails the reduction check.

### Selecting representatives from the action

In the [historical argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/SeesawTheorem.lean#L115-L123),
two representatives with equal principal reductions differ by an element
of the [chosen level](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/ChosenPlaceLevels.lean#L62-L63).
With no twist places this suffices for
[equality of classes](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Seesaw/PairTensorData.lean#L207-L209).

The finite construction starts with lifts $w$, their reduction $\rho(w)$
and a function $a$ that reads the class from that reduction. For each
label $x$ reached by the scan, [pick the first lift](../bend/volume/level_fiber.bend)
$s(x)$ with $a(\rho(s(x)))=x$. This works when every candidate's
subgroup images occur among the supplied labels and the matrix
widths agree. [Induction on the scan](../bend/volume/level_scan.bend)
proves that every point it adds has such a lift. A failed lookup
cannot certify a representative, even at matrix width zero.

If two selected matrices have equal codes, decoding and applying $a$
recovers both labels from the same input. Thus they are equal.
[The scan](../bend/volume/scan_unique.bend) never inserts a label
twice. [Separation](../bend/volume/level_section.bend) and
[the sorting proof](../bend/volume/unique.bend) supply the exact
hypothesis of the matrix count at each stage. Different lifts of the
same class may have different codes.

There are two ways to supply the local coordinates.

* For integer lifts, [division with remainder](../bend/math/reduce_again.bend)
  gives $(x\bmod p)\bmod s=x\bmod s$ whenever $s\mid p$. Any function
  of the reductions modulo $a,b$ therefore factors through reduction
  modulo $(ab)^f$ for positive $f$.
* For independent places, [pack pairs of residue labels](../bend/math/place_digits.bend)
  as digits in base $ab$. Each cell then has $f$ digits. The
  [two-position example](../bend/volume/place_sample.bend) gives codes
  $21$ and $33$. Both leave remainder three modulo six, but the second
  ternary coordinate distinguishes them. Keeping each place separately
  gives the full $(ab)^f$ alphabet from the [product of residue sizes](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/ChosenPlaceLevels.lean#L38-L39).

In the [integer example](../bend/volume/coset_sample.bend) a matrix
over $\mathbb Z/6$ acts on $(e_1,1)$ by its first column modulo two
and determinant modulo three. Bend checks that equality of these
labels agrees with $A^{-1}B$ fixing $(e_1,1)$ for all pairs of
local actions. The runtime also enumerates all $6^4$ matrices.
Exactly 288 are invertible and each of the six classes contains 48.
Left multiplication by $\left(\begin{smallmatrix}0&5\\1&1\end{smallmatrix}\right)$
rotates the triangles and $\operatorname{diag}(1,5)$ exchanges them.
Eight supplied lifts cover the six classes. The scan retains classes
$5,2$ and selects representatives with codes $215,281$.

The remaining geometric step is to produce the lifts and prove that
the derived labels describe the required adelic quotient at every
level. The finite proof alone does not construct the local fields,
the quotient measure or the equivariant expansion with finite-order
complex factors.

### Bounding the weighted sum

Give each emitted path $r$ the seed $v_r=\phi(g_0)$ and the weight
$w_r$ of its translation. For each step the [checker](../bend/volume/jet_chain.bend)
multiplies the matrix by the current vector and checks that its squared
norm increases by a factor of at most $k$. It checks input widths at
each step and the final dimension of every path. If $K_r$ is the
product of these factors, its output $z_r$ satisfies
$\|z_r\|^2\le K_r\|v_r\|^2$.

Put $W=\sum w_r$ and $Z=\sum w_r z_r$. The
[signed triangle inequality](../bend/volume/signed_sum.bend) followed by
[weighted Cauchy](../bend/volume/weighted.bend) on each coordinate gives
[the first inequality](../bend/volume/branch_sum.bend) below.
$$
\|Z\|^2 \le A=W\sum w_r\|z_r\|^2
\le B_*=W\sum w_r K_r\|v_r\|^2 \le m^2 X .
$$
The last step uses $W\le m$ and $K_r\|v_r\|^2\le X$ for every path.
The checker can also use $V=A-\|Z\|^2$ after adding the signed
coordinates. The first inequality makes the natural subtraction exact.
Thus $B_*\le V+u$ proves $\|Z\|^2\le u$ even when the stage estimates
are loose. The difference $B_*-A$ remains charged.

If the first stages of each path are Weyl translations, use
[the phase bound](#measuring-a-phase-change) on that prefix.
Let $K_r$ now denote the product for the remaining matrices only.
The [translated sum](../bend/volume/phase_sum.bend) proves the same
inequalities with the budget
$$
B_*=W\sum_r w_r K_r\big(N_r C(v_r)-D(v_r)\big).
$$
Ranks and moduli may differ between paths. The final dimension must
agree. As a check, two ternary paths take one and four laps before
the same matrix adds their first two coordinates. The results are
$-2,2$ with weights $2,1$. The budget is 36, the variance credit is
32 and the squared result is 4.

### The quadratic paths

[Start at 1](../bend/volume/chain_sample.bend) with $s^2=-2$.
A matrix acts on $(b,b,a)$ for $a+bs$. The first stage sends the
source to four points carrying $1,s,-1,-s$. Negation pairs the
points. At a negative point both adjacent matrices change sign.
The averaging theorem gives two representatives carrying $1$ and
$s$ for the computation at each of the four targets.
For multiplication by $p+qs$ the rows are
$(p,0,q),(0,p,q),(-q,-q,p)$ with squared factor $p^2+2q^2$.
One target also uses the map $a+bs\mapsto b$, with squared factor
at most one. On $s$ it sends squared norm 2 to 1, leaving a unit
of slack in that path. With total weight 2 the cost retains two
units of slack in that row even after the variance credit.

| Contribution from $1$ | Contribution from $s$ | Sum | $B_*$ | $V$ | $\|Z\|^2$ |
| --- | --- | --- | ---: | ---: | ---: |
| $2$ | $-s$ | $2-s$ | 12 | 6 | 6 |
| $1+s$ | $-s$ | $1$ | 10 | 9 | 1 |
| $1$ | $1$ | $2$ | 6 | 0 | 4 |
| $1$ | $s^2$ | $-1$ | 10 | 9 | 1 |

The [link to the orbit](../bend/volume/chain_orbit.bend)
checks equality of the first two summed coordinates and proves that
the squared norm read by the Gram calculation after clearing by 2 is
exactly $4\|Z\|^2$. The four results computed directly are carried
to the orbit calculation by the path expansion theorem.

The [translation calculation](../bend/volume/phase_orbit.bend)
recovers the same four signed points and supplies both orbit bounds
to [the height example](../bend/rh/orbit_example.bend). Use two
binary positions for the coefficients of $1,s$, starting at $(0,1)$.
The shift gives $(1,0)$ and modulation gives $(0,-1)$. The map
$(a,b)\mapsto(b,b,a)$ feeds the existing quadratic matrices. On the
first two rows the sign of $-s$ now comes from modulation. On the
last two rows use the original $s$ and the extraction and multiplication
maps above. The quadratic basis, embedding and later maps are supplied.
Omitting the modulation on the second row leaves $B_*=10$ but gives
$1+2s$ instead of 1. Then $V=1$ and the squared norm 9 exceeds the
required ceiling 6.

[The price proof](../bend/rh/chain_price.bend) uses the second plan
above. Write $x=\lambda_i(2)$ and $y=\lambda_i(3)$. The scale $1/54$
contributes $-x-3y$ and the gains contribute $x/2+4y$. Twice their
sum is $2y-x$. The largest individual squared factor $X=4$ fits since
$4\cdot2\le3\cdot3$. The [two product bounds](../bend/math/log_order.bend)
give $\lambda_i(4)+x\le 2y+w_i$ at every precision, where $w_i$ is
one measured binary digit. At precision 3 the height allowance 9 covers
$w_i=5$, and $2B=60$ covers $\lambda_i(m^2)+w_i=45$ for $m=2$.
[Combining the costs](../bend/rh/chain_height.bend) pays for the
largest $B_*=12$. Crediting $V$ gives $u=6$ and saves 20 reading units.
The selector uses these same signed sums.

The [runtime checks](../bend/volume/samples.bend) include a path with
two multiplications by $s$ priced at 1 and 4. Its final cost is exact
but the first multiplication already violates its bound. They also
cover unequal weights, a zero weight, a loose multiplier and shape
errors. The geometric reduction to the finite kernel, the jet bounds
for all required vectors and the bounds on class counts and coefficients
remain open in N.

## Measuring the projection

The short calculation in `4c197a9:bend/rh/short.bend` assigned the
projection a separate cost. In the
[historical proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/MonomialCoefficientVector.lean#L38-L73)
each projected value comes from a translated orbit, multiplied by the
group order to clear denominators. The following argument gives a
finite certificate for that step.

For group order $n$, stack the at most $n$ translates in $x$.
Write $z=nx$ and $y=nPx$, where $P$ is an orthogonal projection.
Then $\langle y,z\rangle=\langle y,y\rangle$ by self-adjointness
and idempotence. A unitary permutation of the output slots puts the
desired slot first if the input slots are permuted with them. Complex
coordinates can be split into real and imaginary components.

The [orbit checker](../bend/volume/orbit_norm.bend) uses just the
real part of this identity on the supplied vectors. Let $A$ and $B$
be the sums of twice the magnitudes of products with equal and
opposite signs. It checks
$$
2\|y\|^2+B=A.
$$
Young's inequality on each coordinate gives $A\le\|y\|^2+\|z\|^2$.
Cancelling one copy proves $\|y\|^2\le\|z\|^2$. This proves contraction
for that orbit. An operator can satisfy the identity on a single
input without being an orthogonal projection on the entire space.

If every input slot of $x$ has squared norm at most $u$, every
slot of $z$ costs at most $n^2u$. Summing the input and keeping
only the first output costs at most $n^3u$. For each row sum
over at most $c$ classes. The maximum $m$ over any finite family
of rows, with 1 included to cover zero rows, satisfies $m\le cn^3u$
for positive integral $c,n,u$. This uses the [attained maximum](../bend/adder/peak.bend)
and the [binary Gram operations](../bend/volume/gram.bend).

Let $\lambda_i$ denote the measured log and $w_i$ the reading of
one binary digit. At fixed precision
$$
\lambda_i(ab)\le\lambda_i(a)+\lambda_i(b)+w_i .
$$
Indeed the two strict upper power bounds multiply to a strict
upper bound with exponent two above the sum. The largest integer
exponent below it is only one above. [Bend proves this and
monotonicity](../bend/math/log_order.bend). At precision 1 the
binary exponents for $5,5,25$ are $4,4,9$, so the extra digit can
matter.

For common squared denominator $D$ and $C=cn^3$ use
$p=\max(0,\lambda_i(C)+w_i-\lambda_i(D))$.
The [height proof](../bend/rh/orbit_height.bend) gives both
$$
\lambda_i(m)\le\lambda_i(D)+y,\qquad y=p+\lambda_i(u).
$$
It adds $p$ to the pre-projection estimate for the **numerators**.
The resulting estimate and the measured bound travel through the
same selection. These are finite readings. Passing to the actual
logarithm and realizing the required group, lifts and inputs at all
scales still require separate arguments.

### Two translated values

The [quadratic calculation](../bend/rh/orbit_example.bend) uses
the sign character of the two-element group. Its cleared projection
maps $(a,b)$ to $(a-b,b-a)$. For $s^2=-2$ represent $a+bs$
by $(a,b,b)$ in real coordinates, giving squared norm $a^2+2b^2$.
Use the two pairs $(2-s,1)$ and $(2,-1)$ in units of $1/3$.
The first orbit has $A=16$, $B=4$ and squared output sum 6.
Dropping its second slot violates the identity. The selected
numerators are $1-s$ and $3$ with squared norms 3 and 9.

Here [the paths](#the-quadratic-paths) give $u=6$. Take $c=1$,
$n=2$ and $D=9$. At precision 3 the respective
readings of $u,C,D$ are $50,60,60$ with $w_i=5$.
Thus $p=5$ and $y=55$. The earlier table used $y=54$ as an input.
The measured numerator maximum is 9, so the actual signed reading
after division is zero. The general bound leaves slack.
The selector uses 55 to cover the existing auxiliary estimate at
54 and retains the same $L=155$ and final ceiling. The inputs
here are explicit finite examples. In general the estimate on
the input to projection must come from the local jet chain.

## Paying for both changes

The [field version](../bend/rh/field_cost.bend) runs the elimination
on both families at every image above $p$. Write $a_i,b_i$ for the
two determinant orders and $e_i$ for the fee in that row. The
[mixed determinant calculation](lattice.md#changes-in-a-power-basis)
proves the local inequality and checks $2e_i=w(a_i+b_i)$.
Let $a=\sum_i a_i$, $b=\sum_i b_i$ and
$c=\lfloor v a_p/d\rfloor$. Given separate checks $a\le hc$ and
$b\le hc$, Bend derives
$$
2\sum_i e_i\le wa+wb\le 2hwc.
$$
Cancelling the two gives the integer fee test above. No rounding of
an average is needed. The proof uses the same two matrices to check
integrality, compute the mixed determinant and charge the indices.

The [quadratic run](../bend/rh/field_selection.bend) starts with
$(18(1-s),0)$ and $(0,54)$ for $s^2=-2$. Applying the scale $1/54$
gives $(1/(1+s),0)$ and $(0,1)$. At log precision 3, the weights
for 2 and 3 are 20 and 30 in units of $1/32$. Both indices at 2
vanish. Above 3 the first image gives $(a_i,b_i)=(1,0)$ and the
second gives $(0,1)$. Each costs 15. Their sum 30 and all six signed
height columns agree with the rational norm table. The selector
uses these local inequalities and those three measured height bounds
to recover $259\le 8L$ for the whole-unit plan.

For the half-unit plan, $a=1$ while $hc=0$ for every $h$.
The same scale still gives the same vectors. The obstruction is the
integer allowance. This is a proof about the changes returned by
the algorithm. Bounding sums over embeddings is a sufficient test
for this finite table. The historical [one-determinant argument](heights.md)
asks for a change at every embedding and the geometric construction
must still supply the individual submodules and bounds at all scales.
