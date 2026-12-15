# How many translates pay for the missing rank?

The archived [finite-matrix argument](spread.md) needs a bridge from
one local gain to a small family of translates. In
`3bf9ddd:nc/nt/grh/translate_span.n` this was the conjecture
`few_translates_of_spread`. The [Bend selection theorem](../bend/volume/selection.bend)
now proves the counting and stopping argument for arbitrary state
predicates at rational inverse tolerances. Extending it to real
tolerances and interpreting the states as complex spans are written
arguments below. [The mean bound](spread.md) on the inverse images
suffices for the selection. Establishing that bound for the actual
maps still depends on the geometric inputs.

## What is observed

Let $D>0$ be the dimension, $V>0$ the number of columns in each block,
and $X=P/E>0$ with positive integers $P,E$. At rank $f$ write
$$
 W=2D,\qquad C=WE,\qquad r=(D-f)P,\qquad y=r-C.
$$
Stop if $r\le2C$. Otherwise $y>C$. The spread condition for a block
adding $a$ independent directions is exactly
$$
 V y\le Wg,\qquad g=aP .
$$
The next deficit is $r-g$. The last selection can take it all the way
to zero. Before that last block both excess readings are positive.
If $z=y-g$ is the next one, then $z\le y$ and $Wz\le(W-V)y$.
The [gain proof](../bend/volume/gains.bend) derives these inequalities
and $V\le W$ whenever there is such a step.

## Finding a block from a single sum

At any live span consider all $m>0$ blocks. Let $K_s$ be the dimension
of the inverse image of the span under block $s$. The map to the quotient
has kernel of dimension $K_s$, hence scaled gain $g_s=(V-K_s)P$.
The [frame estimate](spread.md#why-a-block-must-qualify) with $\eta=E/P$
has an integer form,
$$
 \frac{2\sum_s K_s}{mV}\le 1+\frac fD+\frac{2E}P
 \quad\Longleftrightarrow\quad
 W\sum_s P K_s+mVy\le WmVP.
$$
[Nullity](../bend/volume/nullity.bend) checks $P K_s+g_s=VP$ at
matching positions, rejecting different list lengths. Summing and
cancelling $W\sum_s P K_s$ leaves $mVy\le W\sum_s g_s$.
This is the aggregate version of the rank identity in
`3bf9ddd:nc/nt/grh/enough_forms.n`.

[The selector](../bend/volume/offers.bend) builds binary pairs
$(Vy,Wg_s)$ and proves that the measured totals have this ordering.
At least one pair passes. The scan returns the first passing gain
with its own successor witness. Each candidate must supply its
successor and satisfy $g_s+r_s'=r$. Only the total needs to satisfy
the estimate. Repeating this step provides the local choices used below.

For example, [two axes](../bend/volume/axes.bend) have $D=2,V=1,X=9$.
At rank zero the gains are $(9,9)$ and either block works. Taking the
first leaves $r=9$ above the threshold $8$. Now $y=5$ and the inverse
image dimensions are $(1,0)$. The gains $(0,9)$ pass the total test
$10\le36$. The first block fails $5\le0$, so the second is selected
and $r$ reaches zero. Bend checks the rank of each possible insertion
on the four spans and compares the chosen indices with the exterior scan.

## A bound that carries the fraction of a step

After spending $s$ columns let the excess be $y$ and let its initial
value be $y_0$. The [induction](../bend/volume/decay.bend) proves,
for every pair of naturals $j,b$,
$$
 jW+b\le s\quad\Longrightarrow\quad 2^j(W+b)y\le Wy_0.
$$
There is no restriction on $b$. This matters when a block crosses a
multiple of $W$. To advance to $z$ at cost $s+V$, first use
$(W+b)z\le(W-V+b)y$.

* If $b\ge V$, use the old statement at $(j,b-V)$.
* If $b<V$ and $j=0$, use the old statement at $(0,0)$.
* Otherwise put $u=W-V+b\le W$. The old budget covers
  $(j-1)W+u$. Since $2u\le W+u$, the
  inequality $2(W+b)z\le2uy\le(W+u)y$ pays for the new step.

Put $k=\lfloor\log_2(1+X)\rfloor$. If a block is needed, $X>4$,
so $k\ge2$. At the last preselection reading $y>C$,
$$
 y_0\le DP<2^k C<2^k y .
$$
Indeed $P<2^{k+1}E$. The induction at $(k,0)$ shows that the earlier
blocks spent less than $kW$. With at least one earlier block $V\le W$,
so including the last block costs at most $(k+1)W$. With only one block,
$V y\le Wg\le W(y+C)<2Wy$ already suffices. Thus for $t$ selections
when $X>4$,
$$
 \boxed{tV\le 2D(k+1)\le3Dk.}
$$
For $X\le4$ there are no selections and $tV=0$. In all cases take
$j=\lceil tV/(3D)\rceil$. Then $tV\le3Dj$ and $2^j\le1+X$. The
[threshold proof](../bend/volume/threshold.bend) derives the power
bounds using integer division and significant bits. The [ceiling
proof](../bend/volume/batches.bend) checks that the count computed by
[cost.bend](../bend/volume/cost.bend) fits and cannot exceed $k$.
These are the exact operations called from the [combined bound](../bend/volume/cover.bend).
The [direct endgame](endgame.md) also uses the intermediate estimate
$tV\le2D(k+1)$, retained by `tight` in the selector.

## From a local choice to a terminal state

In [selection.bend](../bend/volume/selection.bend), `ok(t,r)` may
carry the selected indices and a rank witness. Supply the initial state
`ok(0,DP)`. A local choice must accept **any** such state still above
threshold. It returns a gain, a new deficit adding back to the old one,
the gain inequality, and a witness for `ok(t+1,r-g)`. Neither the
stopping time nor the final cost is supplied.

Bend functions are affine, so the proof takes a finite supply of calls
to the local choice. The [allocation](../bend/volume/slots.bend) is
$1+\lfloor 2D(k+1)/V\rfloor$. If it ran out while still above threshold,
treat the most recent block as the last. The preceding bound contradicts
that many calls. This argument uses the cost of the actual gains and
works even when $P,E$ have a large common factor. The output of `few`
keeps the final state, proves $r\le2C$ and certifies the very same
`accepts` test evaluated on the computed batch count.

[The examples](../bend/volume/check.bend) include $D=3,V=2,X=13$.
The returning basis selector measures prefix ranks $0,1,2,3$. The
corresponding deficits are $39,26,13,0$ and the stopping threshold is
12. The third selection is required. The proof has 13 calls available
and uses three. Separate tests cover crossing a multiple of $W$ with
two tight gains and the case $X=4$ with no call at all.

## Returning to the real tolerance

For a real $X>4$ choose a positive rational $X'\le X$ sufficiently close
that $\lceil D-4D/X'\rceil=\lceil D-4D/X\rceil$. This is possible even
at an integer boundary by approaching from below. Every qualifying
gain for $X$ qualifies for $X'$ since $V(D-f-2D/X')\le V(D-f-2D/X)$.
The terminal rank is an integer, so it meets the original threshold,
and $2^j\le1+X'\le1+X$. If $X\le4$ use the empty family directly.

For the original logarithmic bound, $\log 2\ge2/3$ by integrating the
tangent to $1/u$ at $3/2$ from 1 to 2. Thus $tV\le(9/2)D\log(1+X)$.
The archived tolerant comparisons follow by convergence. In particular
$X_i/(X_i+2)$ stays uniformly below 1 eventually, so the geometric tail
in [the series calculation](series.md) applies to the varying inputs.

## Applying the count to the selected rows

Apply [the frame test to the ramifying maps](spread.md#which-estimates-on-the-actual-maps-suffice).
The domain has dimension $V$. The preimage of the current span has
dimension at most $V((1+f/D)/2+1/X)$ for some translate. It is exactly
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
