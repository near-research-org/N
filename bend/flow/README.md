# One point per prefix is enough

The bound needed by the [analytic argument](../../research/analytic.md)
concerns every sufficiently large **real** position. It can be reduced to
one point per nonempty prefix of a positive trajectory, even if that point
is far outside the interval during which the prefix was active. This
reduction works for each fixed twist separately.

## The trajectory

Use $\phi=\varphi(M)$ and $c=\phi\kappa_M$. At the increasing locations
$r_i$ where $\lambda_M(r_i)>0$, deliver mass $a_i=\phi\lambda_M(r_i)$.
Start both totals at zero. Each arrival increases $A$ by $a_i$ and $B$
by $a_i/r_i$. At position $x$ observe the current prefix as $B-A/x$.

The new reading minus the old reading at any $x$ is
$a_i(1/r_i-1/x)$. In particular the reading is continuous at an arrival.
Before that arrival the new prefix would read lower, afterwards higher.
Consequently
$$
\phi F(x)=\max_{i\ge0}(B_i-A_i/x).
$$
The empty prefix accounts for positions before the first arrival.
[`prefix.bend`](prefix.bend) implements both readings on rational samples.
[`check.bend`](check.bend) checks the universal jump identity and compares
the two algorithms before, at, and after arrivals. Those tests use rational
inputs so the location of the peak can be placed on either side of a gap.
For the prime trajectory the masses are logarithmic, interpreted in the
limit of [rational samples](../../research/series.md). The envelope
argument needs the inputs to be ordered and the masses nonnegative.

## The exact point to test

Write $E(x)=\phi R_M(x)=\phi F(x)-\log x-c$. For each nonempty prefix set
$H_i=B_i-\log A_i-1-c$. Then
$$
E(x)=\max\left\{-\log x-c,\ \sup_{i\ge1}
   [H_i-P(A_i/x)]\right\},\qquad P(t)=t-1-\log t .
$$
The penalty is nonnegative by integration of $1-1/t$, and vanishes only
at 1. The maximum of the individual curve occurs at $x=A_i$.
In particular $H_i\le E(A_i)$ even when some other prefix dominates there.

For every $\alpha>0$, with positive part denoted by $[\ ]_+$,
$$
\boxed{\limsup_{x\to\infty}x^\alpha[E(x)]_+
  =\limsup_{i\to\infty}A_i^\alpha[H_i]_+.}
$$
Indeed $A_i\to\infty$ since the Dirichlet series of the nonnegative
weights has a pole at 1. The preceding evaluation proves ≥ and settles
an infinite right side. For a finite right side $[H_i]_+\to0$. Along any
sequence going to infinity with $E(x)>0$ the active index tends to infinity,
and $0\le P(A_i/x)<H_i\to0$. Thus $A_i/x\to1$ (the penalty diverges at
both ends). Now $x^\alpha E(x)\le(x/A_i)^\alpha A_i^\alpha[H_i]_+$.
This proves the other inequality, also covering eventual nonpositivity.

In particular only the points $x=A_i$ are needed from the geometric
estimate, with a little exponent slack to absorb constants. No density
assumption on the arrival times was used.

## Eliminating the constant from a sufficient condition

Put $Z_i=B_i-\log A_i$. It suffices to prove, for some $C$ and all large
$i$, that **all sufficiently late** $j$ satisfy
$$
\log(A_j/A_i)-\sum_{i<h\le j}a_h/r_h\le C A_i^{-\alpha}.
$$
The left side is $Z_i-Z_j$. To see why, take arbitrarily large $x$ with
$E(x)\le o(1)$ from the [window argument](../../research/analytic.md)
at multiplier zero. Let $j$ be the first index with $A_j\ge x$. Then
$$
Z_j\le B_{j-1}+a_j/r_j-\log x
\le E(x)+c+A_{j-1}/x+a_j/r_j\le1+c+o(1)
$$
because $a_j\le2\phi\log r_j$. This supplies $\liminf Z_j\le1+c$,
hence the proposed condition bounds $H_i$ as required. It is an open
sufficient estimate in the trajectory system. The equality of limsups
alone supplies no rate.

For $M=18480$, take $\alpha=1/2-1/(2k)$ and one good twist as in the
[fourth-power route](../../research/fourth-powers.md) for each $k\ge13$.
A finite limsup then yields $R_M(x)\le x^{-1/2+1/k}$ eventually.
The two reductions are alternatives. Neither needs a finite sample to be
interpreted as a statement about every later time.

## Two other operations on trajectories

[Telescope](telescope.bend) takes a bound on the first observation and
a path of certified transitions. Each transition must use the preceding
observation as its input. Its output can exceed the input by at most its
own allowance. The final certificate retains the sum of all allowances.
The proof cancels intermediate readings for every word, even when the
readings are arbitrary signed expressions. The [projection](../rh/check.bend)
uses one step. The [sieve](../rh/pivots.bend) uses a variable number.

[The Fejér filter](fejer.bend) weights each frequency by a count of
overlapping positions. The [Poisson argument](../../research/poisson.md)
uses its bound on all finite weighted sums and its exact one-step loss.
The positions, offsets and weights use the same binary arithmetic as
the prime counts. Run the examples with this directory's check file.

For example, the following call takes an absolute shift of one along
the first of two axes. Its result is $17/18$.

```bend
import Base
import ./fejer.bend as W
import ../adder/binary.bend as B
import ../math/rational.bend as Q

def first_mode() -> Q.Q:
  side = W.side(1n,B.encode(2n),B.End{},B.End{})
  W.coefficient(side,2n,[B.encode(1n)])
```

`side` takes dimension, modulus, radius parameter and accuracy,
all encoded one below their positive values. Here they are 2, 3, 1
and 1. The output is 17, representing side length 18. In
`coefficient` only the side uses this convention. The dimension
and shift magnitudes have their ordinary values.
