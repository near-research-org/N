# A frame test for every subspace

The [block selector](filling.md) checks one subspace at a time. A single
test on all the columns can guarantee that it will find a qualifying
block at **every** step. This develops the finite averaging calculation
in `3bf9ddd:nc/nt/grh/enough_forms.n` and separates the operator argument
from the arithmetic of the Poincaré series.

## Same columns, different outcomes

Take three copies each of three mutually orthogonal unit vectors
$a,b,c$. Use three columns per block, dimension 3 and $x=9$.
The [Bend check](../bend/volume/check.bend) compares

| Blocks | Global frame energy | First gain | Search |
|---|---|---|---|
| $(a,b,c),(a,b,c),(a,b,c)$ | 27 | 3 | Fills in one block |
| $(a,a,a),(b,b,b),(c,c,c)$ | 27 | 1 at most | Stalls immediately |

The initial gain threshold is $7/6$. Both full families span the
space. Only the first offers a qualifying first move. The energy here
is a sum of squared inner products of columns. It has no units of
particle energy. The obstruction is the dependence **inside** a block.

## Two readings

Take $g>0$ blocks $A_s:\mathbb C^V\to\mathbb C^D$ with $D,V>0$.
Write $N=gV$ and
$$
Y=\frac1N\sum_s A_s A_s^*,\qquad M=D\operatorname{tr}(Y^2).
$$
For each $s$ choose $e_s$ bounding
$\operatorname{tr}(\Pi(I-A_s^*A_s))$ for **all** orthogonal projections
$\Pi$ in the domain. Set $e=\sum_s e_s/N$. For direct blocks, test
$$
\boxed{M+2e\le 1+2\eta.}
$$
Here $\eta=1/x$ is the tolerance. This is a sufficient test. Failure of
the test alone cannot rule out spread.

For exact rational inputs [`frame.bend`](../bend/volume/frame.bend)
expands $N^2\operatorname{tr}(Y^2)$ as the sum of squared magnitudes of
the Hermitian products of **all ordered pairs** of columns. For the
second reading let $G=A_s^*A_s$ for one block. The code uses
$$
e_s=\sum_i[1-G_{ii}]_+
  +2\sum_{i<j}(|\Re G_{ij}|+|\Im G_{ij}|).
$$
This works since $0\le\Pi_{ii}\le1$ and every entry has magnitude at
most one. It can overestimate the cost. The final comparison multiplies
through by $xN^2$, avoiding square roots, division and numerical cutoffs.

## Why a block must qualify

Fix any subspace of rank $f$ with orthogonal projector $F$. Put
$\phi=f/D$, $u=\operatorname{tr}(FY)$ and let $\Pi_s$ project onto
the inverse image of this subspace under $A_s$. Then
$$
\operatorname{rank}\Pi_s
 \le e_s+\|A_s\Pi_s\|_{HS}^2
 = e_s+\|F A_s\Pi_s\|_{HS}^2
 \le e_s+\|F A_s\|_{HS}^2.
$$
The Hilbert–Schmidt norm squared sums the squared column lengths in any
orthonormal basis. Use one adapted to the projection for the last inequality.
Summing and dividing by $N$ bounds the mean inverse-image fraction by
$e+u$. The second inequality is one nonnegative square,
$$
0\le \|D Y-F\|_{HS}^2/D = M+\phi-2u.
$$
If a further map precedes the blocks and increases the inverse-image
fraction by at most $r$, include $2r$ on the left of the boxed test.
The final mean fraction $p$ then satisfies
$$
2p\le 2(e+u+r)\le M+\phi+2(e+r)\le1+\phi+2\eta.
$$
At least one inverse image has dimension $K\le V(1+\phi+2\eta)/2$.
By rank-nullity the gain in the quotient is $V-K$. Rearranging gives
exactly the step used by [the halving argument](filling.md).

[`spread.bend`](../bend/rh/spread.bend) checks the signed deduction from
the stated inequalities and the quotient rank identity.
[`average.bend`](../bend/volume/average.bend) proves by induction for
arbitrary nonempty lists of binary pairs that an ordered pair of totals
forces at least one ordered row. [The construction](filling.md#finding-a-block-from-a-single-sum)
clears denominators, converts the bound on inverse images to one on
total gain, then returns a qualifying block with the new span witness.
For a real tolerance one can [preserve the integer threshold](filling.md#returning-to-the-real-tolerance)
while weakening the mean bound to a rational one.
The following finite calculation proves the square inequality and
connects it to that same construction.

## From paired coordinates to a choice

For rational matrices take an integer $q>0$ clearing the entries of
$DY,F$ and large enough that $T=q^2/(NP)$ is a positive integer, where
$x=P/E$ and $N=gV$. Scale further to clear the losses if needed.
List the real and imaginary coordinates of $qDY$ alongside those of
$qF$. Split each signed coordinate into its positive and negative
parts on two rows. This preserves each squared norm. It drops any
negative cross products, giving an upper bound on the inner product.

For the resulting nonnegative pairs $(a_i,b_i)$, [the binary
calculation](../bend/volume/square.bend) proves
$$
  2Dq^2 u\ \le\ \underbrace{2\sum_i a_i b_i}_{J}
  \ \le\ \underbrace{\sum_i a_i^2}_{A}
         +\underbrace{\sum_i b_i^2}_{B}.
$$
The first comparison follows on paper from the coordinate split.
Bend proves the second for every nonempty list, including padded binary
words. If $b=a+d$ with $d\ge0$, the one-row claim reduces to $ad\le bd$.
If $a>b$, exchange the coordinates. Each sum and product uses
the measured adder. The matrix interpretation gives $A=Dq^2 M$ and
$B=q^2 f$.

In [compression.bend](../bend/volume/compression.bend) put $W=2D$,
$y=(D-f)P-WE$, $U=WP\sum_s K_s$ and $L=2Dq^2(e+r)$.
The proof takes three comparisons on the **same** rows,
$$
 UT\le J+L,\qquad A+L\le H,\qquad
 H+B+NyT\le WNPT.
$$
The first comes from the projection and ramification estimates above.
For the second use the global frame budget $H=q^2(D+WE/P)$.
The third holds with equality since $B+NyT=q^2(D-WE/P)$ at every
live rank. Using $J\le A+B$ and cancelling $T$ gives
$U+Ny\le WNP$, exactly the input of [the inverse-image calculation](filling.md#finding-a-block-from-a-single-sum).
The [projection calculation](projection.md#what-bend-verifies) derives
the first comparison from signed traces, squared lengths and kernel
bounds. Identifying the matrices with these rows in general, and the
estimates on the actual maps, remain separate obligations.

[The two-axis proof](../bend/volume/axes.bend) uses $q=6,T=2,H=88$.
At rank zero $B=0$ and $NyT=56$. At rank one $B=36$ and $NyT=20$.
The total stays 56 in both cases. Shortening the first column to
$((1+i)/2,0)$ gives $A=45$, $J=36$ on its span and $L=36$.
Now $UT=72$ requires the full loss allowance. Lowering it by one
breaks the compression test.

## Which estimates on the actual maps suffice

Use [the compact normalization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L301-L322).
Let $P_s=\rho(s)P$ with $\rho$ unitary. Its matrix of pairings with
$P_t$ is the amplitude matrix at $s^{-1}t$ divided by the unipotent
covolume, up to the inner product convention. Let $R$ be the product
of the two commuting orthogonal good projections. Use $A_s=RP_s$ in the
$D$-dimensional image of $R$. Common nonzero scalings preserve all
inverse images of subspaces. Write $h$ for the inverse fourth power of
the filling size parameter.

1. The Bessel contribution to $P_s^*P_s$ is the identity. The
   [complement estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L262-L266)
   at the identity bounds the sum of the residual column lengths by
   $hV$. Pair each with a projection column of norm at most one.
   This gives the `Gram` loss.
2. For each rejected projection $B_i$ the [Bessel trace bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L38-L43)
   and the complement estimate each cost $hV$. Centrality makes
   $\operatorname{tr}(P_s^* B_i P_s)$ independent of $s$. Since
   $I-R=B_1+B_2-B_1 B_2\le B_1+B_2$, the projection loss costs
   at most $4hV$ per block. Together $e\le5h$. The [phase calculation](projection.md#paying-for-the-rejected-traces)
   derives this from the floor integral, the coefficient bound, the
   squared distances and the two complementary estimates. This uses
   the sharper column estimates in place of the rational entry bound.
3. The [maximum over vector constraints](moment.md) bounds $M$ by a
   weighted stabilizer mass. Splitting that mass into a fixing set and
   singular minors yields $M\le1+2h$. The signed calculation is checked
   by `moment_bound`.
4. Precomposition with the [ramifying map](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Columns/ChainValuation.lean#L236-L238)
   costs $r=\#\mathrm{piPlaces}/(N_{\rm level}-1)$ in inverse-image
   fraction. Here $N_{\rm level}$ is the level prime. The
   [parameter bounds and identification of maps](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FillingTheorem.lean#L22-L42)
   give $12h+2r\le19h+2r\le 2/b^2$. This is the `Scale` input.

The same frame inequality therefore suffices with $\eta=1/b^2$.
The unitarity, amplitude identities, local estimates, dimension and
parameter bounds in these four steps are external inputs. Checking a
finite rational frame does not supply them for the full family.
