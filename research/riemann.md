# Riemann hypothesis via the returning adder

**Status.** A reduction to cited results in the Alpöge–Claude proof,
using the [compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
by Sernau and collaborators. The argument below uses intermediate
theorems from that edition. The [analytic derivation](analytic.md)
supplies the window and the analytic part of the
[nearest-pole argument](rays.md). The trajectory library checks the central
inequality deduction in [Bend](../bend/rh/check.bend). It has no native
proof yet of the existence of the required geometric data or the analytic
zero-exclusion theorem. No theorem in this repository certifies all of RH.

[The direct endgame](endgame.md) carries the selector's unrounded column
count into the signed prime inequality. Under the stated local and height
estimates it gives $R\le16L$ eventually, hence
$R_M(x)\le x^{6\epsilon-1/2}$ at the same scales. The symbolic route
below uses the weaker $R\le W$ and records its individual assumptions.

## The scalar that has to come back

Take $M=18480$, $a_0=9239$ and any prime $d\equiv a_0\pmod M$.
Then $a_0^2\equiv1\pmod M$, $d\equiv7\pmod8$ and $(d,M)=1$.
Use the [weighted prime error](fourth-powers.md) $R_M$, with normalization
$\kappa_M=\Re(\operatorname{logDerivMean}_{d,M}(1))$. Keep this same $d$
in $R_1$.

Fix $k\ge13$ and $\epsilon=1/(16k)$. For all sufficiently large $x$,
[exists_data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Data/DataExist.lean#L49)
gives admissible data with $l=\log b=x^\epsilon$, $m\ge\sqrt{x}$, $T$
top places and $J\ge T/l$ thick places. Put $t=10^6\log x$.
Apply the [weighted window calculation](analytic.md#a-second-scale-in-every-sufficiently-long-window)
to the two prime errors in logarithmic coordinates with multiplier $T/J$.
It is in $[0,e^t]$. Choose a minimizer $u\in[t,t^2]$ so that
$S=R_M(e^u)-(T/J)R_1(e^u)\le e^{-t}$. Replace the secondary log scale
by $u$ **before** choosing rows. The original scale is at least $t^2$,
so all upper limits on the secondary scale survive, and $u\ge t$ keeps
the lower limit. This is the admissible shift of
[Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L148-L168).

Use the shifted data throughout. Write $D$ for the dimension of the rows,
$H$ for the main height, $a$ for the long order, $f=T\varphi(M)$,
$B=fa l^3$, $L=lB$, $W=l^2 B$, $w=maJ$, $R=m\,\mathrm{remainder}$,
$h=H-R+L$, and $Y=x^{8\epsilon-1/2}$. Here are the exact inputs of
`prime_bound`.

| Inputs | Interpretation and justification |
|---|---|
| Dimension, Width | $D>0$ by positive row rank, $w>0$ by the scale conditions. |
| Multiplicity, Order, Tops, Stirling, Level, Correction | The [height calculation](short.md#height-before-projection) uses $m,a,T\ge0$ and bounds the height before projection by $H-R+B$. |
| Floor, Loss, LocalNorm, Projection, Allowance, RowCount | The [same normalization](short.md#one-normalization-for-size-and-index) gives one exponent $y\le h$ for all squared row norms. Set $V=ny$ by Hadamard for $n\ge0$. |
| Rank, Filling, TranslateCount, Translates, BaseBudget, LocalIndex | Choose the [independent family](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L78-L92) of rank $n$ and index bound $\delta$. Independence and [filling](filling.md) give $0\le D-n\le C=4D/b^2$. The [local index calculation](short.md#one-normalization-for-size-and-index) yields $\delta\le I=3DjB$. |
| Determinant, ExtraCost, Completion, ReverseLifts, Normalization | The [common height reading](heights.md) identifies these five inputs. For **that family** the two [volume heights](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L71) give $V+2\delta+Db+D(2L-H)\ge0$. Indeed, square the forward ratio, multiply by its inverse, apply nonnegativity of the height bound on 1 and divide by 2. This uses the fit twists and nonvanishing of the volumes. |
| LocalCost, Cost, Crude | $b\le L$ since $a\ge xb$. Take $K=b^2x^{99}\ge0$. The [absolute height bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L74-L81) gives $K+h\ge0$. |
| LargeScale, BatchLimit, RankCost | By [halving the rank deficit](filling.md), the selected blocks have a certificate $j$ with $2^j\le1+b^2$. Thus $j\le5l$ for $l\ge35$. Also $(4/b^2)K=4x^{99}\le L$ eventually since $B\ge xb l^3$ and $b=\exp(x^\epsilon)$. |
| Remainder | $R+wS-wR_M(x)=0$ by the [prime sum identity](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/ShortAndEnough.lean#L86-L88). |
| Multiplier, MultiplierCap, Accuracy, MeanBudget | For $X=T/J$ and $z=e^{-3t}$, use $X\ge0$, $X\le e^t$, $z\ge0$ and $2(1+e^t)z\le e^{-t}$ eventually. |
| FullLevel, OutsideLevel, FullBase, OutsideBase, Minimum | The [normalized integrals](analytic.md#a-second-scale-in-every-sufficiently-long-window) satisfy $F_M,-B_M,-F_1,B_1\le z$ and $S\le F_M-B_M-X(F_1-B_1)$. The certificate derives $e^{-t}-S\ge0$. |
| ScaleLimit | $W/w+e^{-t}\le Y$ eventually, since $W/w\le\varphi(M)x^{6\epsilon-1/2}$ and $x^{2\epsilon}\to\infty$. |

The [signed calculation](../bend/rh/volume.bend) makes the return explicit.
The residual budget now follows from the three scale bounds above.
With $C=4D/b^2$ and $I=3DjB$,
$$
D(W-4L)-CK-2I
=D\left((l-35)L+6(5l-j)B+L-(4/b^2)K\right)\ge0.
$$
The volume contributions add to $nh+2\delta-D(H-3L)$. Add
$(C-D+n)K+(D-n)(K+h)+2(I-\delta)$ and the budget. The result is
$D(W-R)$. Add $D$ times the last three gaps
$wY-W-we^{-t}$, $w(e^{-t}-S)$ and $R+wS-wR_M(x)$.
Every internal word cancels. The sole surviving displacement is

$$
Dw(Y-R_M(x))\ge0.
$$

Cancelling the two positive factors gives $R_M(x)\le Y$.
This proof uses the compact edition's intermediate estimates, without
using its final RH or GRH theorem as a premise.

## From the bound to zeros

Suppose $\zeta(\rho)=0$ with $\Re\rho>1/2$ and $\rho\ne1$. Choose an
integer $k\ge13$ so $\beta=1/2+1/(2k)<\Re\rho$. The bound just obtained
is $R_M(x)\le x^{\beta-1}$ eventually for each prime in the chosen
class. The threshold may depend on $d$ and $k$. Choose the [same twist](analytic.md#choosing-one-twist)
for the geometry and the transform. The [prime-window version](transform.md)
of the [nearest-pole argument](rays.md)
excludes a zero of the regularized principal L-function modulo $M$ there.
But raising the level from 1 just multiplies ζ by the finite Euler factors
$1-p^{-s}$ at primes dividing $M$, and the regularization factor is finite
at $\rho$. This is a contradiction.

If $\Re\rho<1/2$, exclude the negative even integers as in the
[statement](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean#L3-L4).
Zero itself has value $-1/2$ by the [Hasse calculation](series.md).
At every remaining candidate the gamma factor of completed ζ is regular
and nonzero, and so is the factor at $1-\rho$. The functional equation
would put a zero at $1-\rho$, already excluded. Hence the real part must
be $1/2$ under the cited results.

## What remains to reproduce inside N

The universal sign inputs need constructions, especially the common
family and both heights. The [moment argument](moment.md) now uses a
[sieve of arbitrary length](sieve.md) and a [finite Fourier filter](poisson.md).
The local kernel, frequency, packet and cut estimates still depend on the
external construction. The [frame test](spread.md)
also needs the amplitude, local floor and kernel estimates at every
required scale. [The projection calculation](projection.md) derives the
combined loss and compression bounds from these inputs and the operator
identities. [The finite coordinate argument](spread.md#from-paired-coordinates-to-a-choice)
proves the square inequality and combines compression with the frame and
scale estimates. From the resulting mean bound and the rank and
successor witnesses at each live span, [Bend selects blocks and
checks the terminal rank and batch bound](../bend/volume/offers.bend).
[The arithmetic proof](../bend/rh/endgame.bend) uses that state directly
given the family, two height bounds and window data.
The [local determinant calculation](heights.md#computing-the-local-test)
now constructs both height bounds from mixed pairings, individual
loss allowances and the global auxiliary, lift and normalization
estimates. The [rational product formula](heights.md#checking-the-auxiliary-norms)
derives these last three estimates from auxiliary norm factorizations,
local inequalities and total prices. The [finite embedding proof](heights.md#summing-the-embeddings)
derives the prices from individual allowances, proves nonnegativity
for the constant family one and checks a quadratic example with
two images per prime. [The logarithm proof](logarithms.md) supplies
convergent prime readings and a product law for those readings,
including signed fractions. Bend checks a second run of the selector
with these weights and a finite rounding allowance. For rational
losses and gains [one constructed scale](short.md#constructing-the-scale-in-bend)
now controls the row and index bounds in the direct calculation.
The [integer index check](short.md#when-each-translate-needs-an-integer-index)
also shows why an aggregate bound can pass while an individual
translate cannot pay its fee. For the [rational two-axis example](lattice.md),
Bend now constructs the local changes and derives the fees from
their determinants. [The field calculation](lattice.md#changes-in-a-power-basis)
also constructs the changes for the two conjugate families in the
quadratic example. The [selector](short.md#paying-for-both-changes)
uses the measured weights, the mixed determinant at each embedding
and separate integer budgets for the two families. The
[orbit proof](short.md#measuring-the-projection) derives the finite
projection cost from a checked inner product identity and local input
bounds. The [finite chain proof](short.md#building-the-inputs-to-projection)
builds those inputs in the quadratic example. For arbitrary finite
class counts, [the expansion](short.md#generating-the-paths) proves
agreement of the direct class sums with the individual paths and
counts their weights. [Finite averaging](short.md#averaging-at-an-intermediate-level)
now reduces a level to representatives when the action covers its
points once and the combined integrand is invariant.
[Two proofs of invariance](short.md#deriving-invariance-before-evaluation)
use paired sign changes or permutations preserving cover multiplicities.
The first supplies the invariance needed by the quadratic selection.
[Finite unfolding](short.md#unfolding-a-finite-sum) constructs a
weighted table and proves its agreement with the full sum for every
vector input. [Cut selection](short.md#choosing-the-finite-cut-and-its-denominator)
also bounds the total weight and rules out a whole family of denominators
when the action has a common fixed point.
[Composition](short.md#composing-finite-cuts) applies at arbitrary
finite depth to inputs depending jointly on all labels. It multiplies
the weight bounds and clears the denominators to a common power
given the local divisibility witnesses.
[Symmetry of the joint sum](short.md#symmetry-of-the-joint-sum)
lifts actions checked on whole tuples through all stages. Each
generator can permute different inputs. Cancelling the common
denominator transfers the result to the original domain.
[Paired translations](short.md#projecting-paired-translations)
give a finite residue projection and a bound on the expanded
path weight for supplied linear maps. The order of the maps matters.
[The phase calculation](short.md#the-phase-of-a-translation)
derives the finite Heisenberg product and generates signed matrices
in a split residue model. [Phase energy](short.md#measuring-a-phase-change)
is invariant for every word in that model. Bend bounds the squared
coefficient norm over an arbitrary chain by a single input cost.
[The weighted sum](short.md#bounding-the-weighted-sum) uses this
cost and supplies the quadratic example's two orbit bounds.
The [two-input proof](short.md#keeping-the-relative-phase) preserves
the full product in signed phase coordinates and gives an exact
norm at the fourth root i. Evaluation at general complex roots
remains in prose. [Signed Fourier inversion](short.md#which-positions-can-the-probes-distinguish)
recovers a signal from all probes when the local weights are units.
[The unit restriction](short.md#why-only-units-contribute) removes
nonunit groups on ramified inputs and constructs the surviving
residue matrices. The two expressions for a lifted group still use
the indicator expansions and action identities.
Identifying the action and inner product with
the adelic ones and deriving the required height estimates remain open.
[The matrix count](short.md#counting-the-reduced-matrices) derives
the uniform bound for the empty set of twist places when the supplied
representatives reduce to distinct matrices. It also bounds the
exponent by counting entries at the actual ranks.
[Selection from an action](short.md#selecting-representatives-from-the-action)
now constructs these representatives and proves separation for a
finite supply of lifts covering the scan. The construction handles
independent coordinates at places of equal residue size.
Bend checks each matrix step, prices the weighted sum and recovers the
savings from cancellation. Deriving the class data and actions from
the geometry, expanding the invariant tensor with the required bounds,
obtaining the projections and proving the fees at all required places
remain open.
Identifying the limit with the real logarithm is in prose. The actual fields,
embeddings and analytic estimates at every scale remain open inside N.
The link to actual complex subspaces and the real tolerance is in
[the selection argument](filling.md). The [analytic window](analytic.md), [twist](twist.md)
and functional equation still need native proofs. For the one-sided
criterion, Bend checks the [sequence obstruction](rays.md) on
[waves computed from prime powers](../bend/analytic/transform.bend).
The [convergence argument](transform.md) uses a fixed schedule and a
measured maximum. Its estimates and the two analytic limits are in prose.
The [historical integer-window implication](anchor.md) also has a
written proof, conditional on the integer estimate. The [prefix reduction](../bend/flow/README.md) needs the geometric estimate
only at the running masses. The [fourth-power variant](fourth-powers.md)
uses a fixed countable set of scales instead. Neither a finite list of
good scales nor the zero of a chosen predicate supplies those proofs.
