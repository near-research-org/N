# Paying for translates by halving the rank deficit

This proves the implication `Spread → FewTranslates` in
`3bf9ddd:nc/nt/grh/translate_span.n` in real arithmetic. It gives an
integer certificate for the cost, including the logarithmic bound in
the original claim. Establishing spread for the actual Poincaré maps
is a separate obligation.

## A test on each step

Let $D>0$ be the target dimension, $V>0$ the number of columns in a
translate, and $x>0$ the inverse tolerance ($b^2$ in the RH application).
Use a basis of the selected span, of rank $f$, as the matrix in Spread.
Its nonvanishing minor is the required witness. Write $r=D-f$.
A translate adding $e$ independent columns qualifies when

$$
V(rx-2D)\le2Dex.
$$

This is the archived inequality with terms collected. If Spread only
certifies a smaller gain by a minor, the actual gain still qualifies.
Stop once $rx\le4D$. Before stopping, a qualifying translate increases
rank strictly, so at most $D$ steps are needed and a block already
selected cannot qualify again.

## A certificate with two integer comparisons

Let $t$ be the number of selected translates. There is a natural $j$
such that

$$
\boxed{tV\le3Dj,\qquad 2^j\le 1+x.}
$$

For $x\le4$ take no translates and $j=0$. Otherwise let $k$ be the
largest integer with $2^k\le1+x$, so $k\ge2$. Set $c=2D/x$ and
$q=V/(2D)$. A step decreases $r-c$ by at least $q(r-c)$.

* For $q\ge1$ one step suffices. Since $e\le D$ on the first step,
  $D\ge V(1/2-1/x)>V/4$, giving $V<4D\le3Dk$.
* For $1/2\le q<1$, each step at least halves the excess $r-c$
  and costs less than $2D$ columns.
* For $0<q<1/2$, group at most $m=\lceil1/q\rceil$ steps. Either
  the algorithm stops, or the excess at least halves. Indeed if it
  stayed above half its initial value $u$ for all $m$ steps, each gain
  would exceed $qu/2$, giving a total decrease greater than $u/2$.
  Each group costs $mV<2D+V<3D$.

The initial excess divided by the stopping excess is
$(D-c)/c=(x-2)/2<2^k$. Hence $k$ groups suffice. Now take
$j=\lceil tV/(3D)\rceil\le k$ in every case. For the original log
bound, $\log 2\ge2/3$ by integrating the tangent to $1/u$ at $3/2$
from 1 to 2. Thus $tV\le(9/2)D\log(1+x)\le5D\log(1+x)$.

A final basis yields the requested minor. At the limiting complex
matrix this uses classical rank. The archived tolerant comparisons
follow by convergence. In particular $x_i/(x_i+2)$ stays uniformly
below 1 eventually, so the geometric tail in [the series calculation](series.md)
applies to the varying inputs.

## What runs in N

[`fill.bend`](../bend/volume/fill.bend) searches the actual blocks of
complex rational columns using the [returning selector](../bend/volume/README.md).
It reports invalid dimensions separately from a span at which every
block fails the gain test. A successful search needs only the gains
encountered along that path. It does not establish Spread for every
possible subspace.

[`cost.bend`](../bend/volume/cost.bend) proposes $j$ by division and
checks both inequalities directly. [`cost_proof.bend`](../bend/volume/cost_proof.bend)
proves for arbitrary binary $j$ and $x=(p-n)/E$ that acceptance is
equivalent to $tV\le3Dj$ and $2^j E+n\le p+E$ in naturals.
The halving argument above supplies existence. This exact test needs
no logarithm approximation.

## Applying the count to the selected rows

Start with [spread for the ramifying maps](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L22-L23).
The domain has dimension $V$. The preimage of the current span has
dimension at most $V((1+f/D)/2+1/x)$ for some translate. It is exactly
the kernel of that map followed by the quotient by the span. Subtract
from $V$ to obtain the qualifying gain above. For the chosen indices
each image lies in the corresponding projected ramified column space
by [the inclusion used in enough_forms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L170-L180).
The short integral inputs span that domain, and multiplication by the
single nonzero rational $q$ used in [the size calculation](short.md)
preserves the span. Extract an independent basis from these images.
Its rank can only increase relative to the ramifying maps. The very
same translate set pays for its local index.

For the RH budget put $l=\log b\ge35$. Since $1+b^2\le b^3$,
$j\le(9/2)l\le5l$. This gives the `BatchLimit` input and the bound
$Z=3Dj$ used in [the local index calculation](short.md).
