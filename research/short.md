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
Thus $\delta\le zA$ (`LocalIndex`). With $Z=5D\log(1+b^2)$,
`index_bound` checks
$$
ZB-\delta=(Z-z)B+z(B-A)+(zA-\delta).
$$
Here $B,z\ge0$ and $z\le Z$ by [filling](filling.md).

The word equalities and the use of nonnegative factors are checked in
Bend. The input estimates, existence of the columns and the interpretation
of the Gram bound remain outside that check.
