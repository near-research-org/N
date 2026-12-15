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

## From an integer interval to a wave

[The sampler](transform.bend) takes an auxiliary prime, an exponent
parameter and an integer center. At each index it determines the integer
interval, binary precision and number of terms. Only the initial and
step spins are supplied separately. The [prime scan](../primes/sums.bend)
counts a power of a prime with the logarithm of its base. Each amplitude
comes from the [gap below the maximum](../primes/record.bend) in that
interval. The [convergence proof](../../research/transform.md) explains
why this also works without knowing the limiting constant.

For the [tests](samples.bend) take $d=9239$, $k=13$, center 2.
At index 3 the program visits 3 through 6. Starting at 1 and stepping
by $i$, the kernel checks projection $1417/262144$ and radial reading
$9609/262144$. These observations are too early to include a prime
contribution. Run `bend bend/analytic/samples.bend` for a larger test
that includes the first nonsplit prime in the progression.

| Order | Weights at 258720, 258721, 258722 | Amplitude numerator |
|---|---|---:|
| 0 | 0, 532, 868 | 160702961090 |
| 1 | 0, 3315, 5409 | 401160061944 |
| 2 | 0, 10329, 16853 | 708109735430 |

Here $u=1$ and the common denominator is $2^{64}$. The contribution
at 258721 has factor $1/r-1/n=0$ on arrival and changes the next row.
The three numerators are the integer square roots of the row totals
times $2^{64}$. The executable compares the entire amplitude list
with these fractions. It returns `True{}` and is also run with the
fresh spin table by `python/orbits.py`. Evaluating that whole equality
in the Bend 2.0.41 kernel exceeded its reduction limit. This is a
runtime check. The choice of 9239 tests arithmetic only.
