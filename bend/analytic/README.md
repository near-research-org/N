# Two readings of one rotating series

Run `bend bend/analytic/check.bend --verdict` with the recorded adder
or `python3 -B python/orbits.py` to verify the library with a fresh encounter.

Given rational complex numbers $h,z$ and a finite list of signed rational
amplitudes $a_j$, [the evaluator](rays.bend) follows $u_j=a_j h z^j$.
The two sums are $\sum\Re(u_j^2)$ and $\sum |u_j|^2$. For instance
take $h=1$, $z=(3+4i)/5$ and three unit amplitudes.

| Term | Projected | Radial |
|---|---:|---:|
| First | 1 | 1 |
| Second | −7/25 | 1 |
| Third | −527/625 | 1 |
| Total | −77/625 | 3 |

The [examples](check.bend) also cover equal readings, an empty series,
different denominators on each axis and negative amplitudes. These are
exact arithmetic operations on the spin table. No new interaction rule
or display path is required.

## Where the scale goes

Write $h=H/P$ and $z=R/D$ by cross-multiplying the two signed axes of
each input. $H,R$ have integer coordinates. For either observation
$f$, homogeneity gives
$$
 \sum_j f(a_j h z^j)=P^{-2}
 \left[f(a_0 H)+D^{-2}\left(f(a_1 H R)+D^{-2}(\cdots)\right)\right].
$$
Advance the integer coordinates on the way down the list. Apply $D^{-2}$
to each nonempty suffix when returning, then $P^{-2}$ once at the end.
This avoids repeatedly multiplying the same two coordinate denominators.

[The scale proof](scale.bend) checks the two integer coordinates, their
common scale, preservation of integral coordinates, and the exact
denominator of both outputs. For $m$ terms with amplitude denominators
$A_j$, the unreduced denominator is
$$
 P^2 D^{2\max(m-1,0)}\prod_{j<m} A_j^4 .
$$
With fixed inputs and bounded amplitude denominators its bit length
grows at most linearly with $m$. For the example above, $D=25$ and
the denominator is $25^4$, taking 19 significant bits. Evaluating the
same series directly with rational complex multiplication at
`417e536` produced a 149-bit denominator. Neither count includes
high zero padding. The homogeneity argument above is in prose.

## What makes this useful for RH

[The order proof](../math/cuts.bend) does not divide by a spin or
require a positive amplitude. Every rational upper bound on the radial
reading applies to the projection. [The tail proof](../math/tails.bend)
chooses an observation shared by both eventual inequalities. This is the
obstruction used in [the nearest-pole argument](../../research/rays.md).
[The line identity](line.bend) applies the same two readings to the
Euler factors in the [twist argument](../../research/twist.md).
The continuous analysis linking those statements to L-functions remains
outside the kernel.
