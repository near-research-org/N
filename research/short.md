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
