# From the Gram residual to inverse-image rank

The rank argument at `3bf9ddd:nc/nt/grh/translate_span.n` starts from
spread. Here is the part of [the spread calculation](spread.md) that
turns the column estimates into an inverse-image bound. Throughout,
divide summed squared lengths and ranks by $N=gV$ with $g$ translates
and $V$ columns per translate. Write $h=b^{-4}$.

## A trace identity and three projections

Use the normalization of [the translated Poincaré maps](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L301-L322).
If the original pairings equal $c$ times the amplitude and the
unipotent covolume is $\nu$, multiply the maps by $(c\nu)^{-1/2}$.
Let $P_s$ denote these translates, $B_1,B_2$ the two commuting rejected
orthogonal projections and $R=(I-B_1)(I-B_2)$. Write $F$ for the
orthogonal projector onto the current span in the image of $R$.
Let $Q_s$ project onto its inverse image under $RP_s$ before ramification.

Put $E_s=I-P_s^*P_s$. For each standard basis column $j$, take
$d_{sj}\ge\|E_s e_j\|$. Write $z_{sj}=E_s e_j/d_{sj}$ when $d_{sj}>0$
and zero otherwise. Set $v_{sj}=Q_s e_j$ and define
$$
 d=\frac{\sum d_{sj}}N,\quad
 A=\frac{\sum d_{sj}\|z_{sj}\|^2}N,\quad
 C=\frac{\sum d_{sj}\|v_{sj}\|^2}N.
$$
Both $A,C\le d$. At the identity the Bessel contribution to $P_s^*P_s$
is $I$. The [complement estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L259-L266)
with the identity idempotent gives $d\le h$ using the actual lengths.
It bounds row lengths. Hermitian symmetry identifies them with the column
lengths here.

Let $p_0=\sum_s\operatorname{rank}Q_s/N$ and
$I_0=\sum_s\|P_sQ_s\|_{HS}^2/N$. By $Q_s^2=Q_s$ and cyclicity of trace,
$$
 p_0-I_0=\frac1N\sum_s\Re\operatorname{tr}(Q_s E_s)
 =\frac1N\sum_{s,j}d_{sj}\Re\langle v_{sj},z_{sj}\rangle.
$$
Consequently $A+C-2(p_0-I_0)=\sum d_{sj}\|v_{sj}-z_{sj}\|^2/N$.

For $U=F,B_1,B_2$ let $m(U)=\sum_s\|U P_s\|_{HS}^2/N$.
Put $u=m(F)$, $\ell=m(B_1)+m(B_2)$ and
$$
 o=\frac1N\sum_{s,U}\|U P_s(I-Q_s)\|_{HS}^2,\qquad
 c_*=\frac1N\sum_s\|B_1 B_2 P_s Q_s\|_{HS}^2 .
$$
Splitting the domain into $Q_s$ and its orthogonal complement subtracts
$o$. On the inverse image $RP_sQ_s=FP_sQ_s$. Since
$I-R=B_1+B_2-B_1B_2$, this gives $I_0=u+\ell-o-c_*$. The
[checked identity](../bend/rh/spread.bend) called `compressed` is
$$
 2(u+d+\ell-p_0)=(d-A)+(d-C)+[A+C-2(p_0-I_0)]+2(o+c_*).
$$
Every term on the right is nonnegative. In particular the common
rejected component must be removed once, even when the projections
commute.

## Paying for the rejected traces

For each rejected central idempotent write $x_i$ for its coefficients.
Let $a_i(s)$ be the phase on a lift of the group element, averaged
over conjugation by the integral group $Z$ with normalized measure.
Use the lift convention in [the Bessel trace calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L44-L100).
Centrality allows conjugation to permute the coefficients without
changing the sum. With the amplitude identification in that argument,
the normalized Bessel part of $\ell$ is
$\beta=\sum_i\Re\sum_s x_i(s)a_i(s)$. The complementary trace costs
$\ell-\beta\le2h$ by the same row estimate as above applied separately
to the two rejected idempotents. Each diagonal entry is bounded by its
row length.

Define $X=(h/2)\sum_i\|2\bar x_i/h\|^2$ and
$Y=(h/2)\sum_i\|a_i\|^2$. Self-adjoint idempotence gives
$\sum_s|x_i(s)|^2=\Re x_i(1)\le h^2/2$, hence $X\le2h$.
For $Y$, denote by $K$ the congruence subgroup and by $\mu$ the local
group measure. In the [floor integral](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/TopFloor.lean#L76-L80)
$\kappa_i(Z)$, each lifted coset contributes
$\mu(K)\mu(Z)^2|a_i(s)|^2$. This uses invariance of the phase on the
coset and normalization of $K$ by $Z$. Disjointness gives
$$
 Y\le H=\frac h2\sum_i\frac{\kappa_i(Z)}{\mu(K)\mu(Z)^2}
 \le h+\delta,\qquad \delta\le h.
$$
The second step uses the [bottom bound at order zero](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/TopFloor.lean#L384-L389).
Here $\delta$ sums the two normalized nonunit errors with weight $h/2$.
Each is at most one by the nonunit volume and group measure estimates.

Now $X+Y-2\beta=(h/2)\sum_i\|2\bar x_i/h-a_i\|^2$. The certificate
`bessel_bound` adds this square to $2h-X$ and $2h-Y$, obtaining
$2(2h-\beta)$. Adding twice the complementary slack and twice $h-d$
proves $2(5h-d-\ell)\ge0$. The [energy bound](moment.md) and the
[scale comparison](spread.md#which-estimates-on-the-actual-maps-suffice)
then give the required estimate on the mean.

## What Bend verifies

[The signed proof](../bend/rh/spread.bend) checks all of these scalar
combinations symbolically. Its input list includes the squared distances,
the coset and floor estimates, the coefficient bound, the complement
bounds and the comparison for ramification. The operator interpretations,
phase identities and estimates for the actual local groups are still
external to the checker.

There is a separate construction for finite scaled data. On the
[integer scale](spread.md#from-paired-coordinates-to-a-choice) use
$WPT$ units per dimension, equivalently $2Dq^2$ units per normalized
quantity. [Gram](../bend/volume/gram.bend) takes column weights measuring
$WPT d_{sj}$ and two vectors per column with a common squared radius $n>0$.
For rational normalized coordinates multiply them by a common denominator
and take its square for $n$. Each component gives a magnitude and the
relative sign. The two measured totals are twice the weighted positive
and negative parts of the inner products. If $k,i$ are the scaled rank
and image, check
$$
 2nk+\mathrm{negative}=2ni+\mathrm{positive}.
$$
The coordinate bounds give $\mathrm{positive}\le2n\sum WPT d_{sj}$.
Cancelling $2n$ proves the rank bound. A zero residual needs no division
and can be omitted. [Projection](../bend/volume/projection.bend) checks
the orthogonal splits and shared component in the same units.
[Ramification](../bend/volume/ramify.bend) applies to any number of
precompositions. At each step the old rank is the intersection with
the map's image plus the missing part. The new rank is the intersection
plus the kernel. Thus each step costs at most the kernel cap. The
[one-factor geometric bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L216-L248)
still has to be supplied.

[The example](../bend/volume/rejection.bend) takes columns
$(3+3i,0,3,1)/6$ and $e_2$. The projections remove coordinates
$\{3,4\}$ and $\{4\}$. In units of $1/72$ the first column has squared
length 56, with 36 kept and rejected readings of 20 and 2. Their
intersection has weight 2, giving $56+2=36+20+2$. The Gram residual
costs 16. The exact total charge of 38 fits the frame test $45+38\le88$.
The same projections are $(I-U)/2$ for the respective sign changes $U$.
Taking absolute bounds on the two trace pairings gives a valid but
looser total charge of 128. The test then fails. Both calculations use
the same columns. This finite example tests the algebra, without any
claim that the columns are Poincaré series.
