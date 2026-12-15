# Constructing both readings directly from prime powers

The [two-ray proof](rays.md) uses the Taylor coefficients of a continued
transform. Here is a version for the zeta benchmark that computes all the
amplitudes from integers. The same [Bend program](../bend/analytic/transform.bend)
works for every auxiliary prime $d$, exponent parameter $k$ and integer center
$a$ in the ranges below. It never takes the value of an L-function as input.

**Scope.** Bend checks the impossibility of two specified tails of this
program. It also checks [the integer recurrence](../bend/analytic/rounding.bend)
from an arbitrary list of gaps through all the amplitudes. The argument
below derives the two tails from a hypothetical pole,
conditional on the [prime estimate](riemann.md#the-scalar-that-has-to-come-back)
and the [analytic continuation and residue formula](analytic.md).
This derivation, including the error bounds, is in prose.

## Replacing an unknown constant by a measured maximum

Fix $M=18480$, $\phi=3840$, a prime $d\equiv9239\bmod M$, $k\ge13$ and
$\beta=1/2+1/(2k)$. Use the [historical sum](anchor.md) and write
$$
 B(x)=\phi\sum_{r\le x,\ r\equiv1\bmod M}\Lambda(r)(1-(r/d))
          (1/r-1/x)-\log x,\qquad c=\phi G_M(1).
$$
Then $B(x)-c=\phi E_M(\log x)$. We need only the eventual upper bound
$E_M(\log n)\le n^{\beta-1}$ at integers. Put
$$
 H_n=2^{-\lfloor\lfloor\log_2 n\rfloor(k-1)/(2k)\rfloor},
 \qquad A_n=B(n)-\phi H_n,\qquad \Delta_n=c-A_n.
$$
The two floors give $n^{\beta-1}\le H_n<3n^{\beta-1}$.
In particular $\Delta_n\ge0$ for $n\ge N_0$ for some unknown $N_0$.

For $\Re s>1$ define $D(s)=\sum_{n\ge N_0}\Delta_n n^{-s}$.
On $\Re s>\beta$ it differs from $-\phi A_M(s)$ by a holomorphic function.
Indeed, the $H_n$ series converges locally absolutely there and finitely
many initial cells make an entire correction. On the remaining cells
$B(x)=O(1+\log^2 x)$ and $B'(x)=O((1+\log x)/x)$ between integers,
by $\Lambda(r)\le\log r$. Each arriving term starts at zero, so $B$ is
continuous. Replacing the integral of $(B(x)-c)x^{-s}$ over $[n,n+1]$
by its left endpoint costs $O_K((1+\log^2 n)n^{-1-\Re s})$ on each
compact set $K$. Thus the cell corrections converge locally absolutely.
In particular $D$ has only simple poles, with **negative** residues at
the real ones when the [avoiding twist](twist.md) is used.

There is a disk of radius greater than 1 about 2 on which $D$ is
holomorphic, by compactness and regularity on $\Re s\ge1$. Take
$0<\delta<1-\beta$ with $1+\delta$ inside that radius. Expand at 2
towards $1-\delta$. Every term of the double sum is nonnegative, so
$$
 D(1-\delta)=
 \sum_{j\ge0}\sum_{n\ge N_0}
 \frac{\Delta_n}{n^2}\frac{((1+\delta)\log n)^j}{j!}
 =\sum_{n\ge N_0}\Delta_n n^{-1+\delta}<\infty .
$$
The derivatives used here are taken at 2, in the region of absolute
convergence. It follows by averaging over the last half of the window that
for $N_0\le N\le m/2$,
$$
 0\le c-\max_{N\le n\le m} A_n
 =\min_{N\le n\le m}\Delta_n
 \le 2m^{-\delta}D(1-\delta).
$$
This gives the needed rate without requiring the sampler to know $c$,
$N_0$ or $\delta$.

## What a pole would force

If there is a pole $\rho$ above $\beta$, choose an integer $a\ge2$
so large that $|a-\rho|<a-\beta$. Take a nearest pole $p$ to $a$,
$r=|a-p|$ and $\omega=(a-p)/r$. Then
$$
 D(a-rw)=\sum_{j\ge0}c_j w^j,\qquad
 c_j=r^j\sum_{n\ge N_0}\Delta_n n^{-a}\frac{\log^j n}{j!}\ge0.
$$
The $c_j$ are bounded. Subtracting the principal parts of the finitely
many nearest poles leaves a function holomorphic in a larger disk, and
each simple principal part has bounded coefficients in $w$.

Choose a unit $\eta$ making $\eta\operatorname{Res}_p D/(a-p)$ positive
real. Then as $t\uparrow1$,
$$
 X=(1-t)\Re(\eta D(a-rt\omega))\longrightarrow
 |\operatorname{Res}_p D/(a-p)|>0,\qquad
 Y=(1-t)D(a-rt)\longrightarrow L\le0 .
$$
The real endpoint is either regular or a pole with negative residue.
These are the two [tail conditions](../bend/math/tails.bend). It remains
to produce them on the same stream of finite binary observations.

## A fixed schedule

At index $i\ge0$ the program uses
$$
 v=\lfloor\log_2(i+1)\rfloor,\quad u=1+\lfloor v^{1/4}\rfloor,\quad
 t=u/(u+1),\quad N=u+1,\quad m=i+u+1,\quad
 J=u^2,\quad b=(v+1)^2,\quad S=2^b .
$$
There are $i+1$ rows and $J+1$ orders. First consider exact arithmetic.

* Dropping orders above $J$ costs at most $\sup_j c_j\,t^{J+1}=o(1)$
  in either reading. Eventually $N_0\le N\le m/2$.
* Dropping $N_0\le n<N$ costs at most
  $O((1-t)N^{1-\beta}(1+\log^2 N))=o(1)$. Sum the positive exponential
  series first and use $a-rt>\beta$.
* Write $h=(a-1)/2>0$. For each retained $j$,
  $(r\log n)^j/j!\le (r/h)^j n^h$. Since $a-h=1+h$,
  the combined cost of dropping $n>m$ and replacing $c$ by the window
  maximum is
  $O((J+1)\max(1,r/h)^J(m^{-h/2}+m^{-\delta}))=o(1)$.
  Here $\Delta_n=O(1+\log^2 n)$ and $J=O(\sqrt v)$.

The remaining exact weight at row $n$, order $j$, before multiplying
by $r^j$, is
$$
 W_{n,j}=\frac{\max_{N\le l\le m} A_l-A_n}{(u+1)n^a}
              \frac{(t\log n)^j}{j!}.
$$
The radius is carried by the spin step. This is why no pole data enter
the prime sum or its recurrence.

## Integer arithmetic and error

[Logarithms](../bend/math/log.bend) reduce $n$ by $2^e$ with
$e=\lfloor\log_2 n\rfloor$. Use $z=(n-2^e)/(n+2^e)$ for the
reduced logarithm and $z=1/3$ for $\log 2$. The [range proof](../bend/math/range.bend)
checks $0\le z\le1/3$, and the [integer proof](../bend/math/log_proof.bend)
checks the coefficient and product floors below. Both evaluations use
$2z\sum_{l\ge0}z^{2l}/(2l+1)$ with $K=1+\lfloor b/3\rfloor$ terms.
The tail is at most $(3/4)9^{-K}\le(3/4)/S$. Horner evaluation floors
each coefficient and each multiplication by $z^2$, contributing at
most $(2/3)(2/S)/(1-1/9)$ after the final multiplication by $2z$.
Floor that last product too. Thus the integer logarithm $\ell(n)$ satisfies
$0\le\log n-\ell(n)/S\le4(e+1)/S$.

[The scan](../bend/primes/sums.bend) visits $1+jM$ for $j\ge1$,
preloading all earlier contributions. Euler's criterion gives the factor
$1-(r/d)$. Search up to at least the integer square root for the first
divisor, then test whether dividing out that prime leaves 1. The bit
length bounds the number of exact divisions needed. This implements
$\Lambda(r)$, including higher prime powers. With $p$ the base prime,
put $f_r=\phi(1-(r/d))\ell(p)$, zero for other rows. The two totals
through $n$ are $\sum f_r$ and $\sum\lfloor f_r/r\rfloor$.

The [signed row](../bend/primes/record.bend) subtracts
$\lfloor\sum f_r/n\rfloor+\ell(n)+\phi\lfloor SH_n\rfloor$ from
the second total. Its error after division by $S$ is uniformly
$O(m(1+\log m)/S)$ by the preceding log bound and at most one rounding
unit per division. A shared offset puts all rows in the naturals.
[Maximum and attainment](../bend/adder/peak.bend) and
[offset cancellation](../bend/primes/balance.bend) justify subtracting
each score from the largest. Taking the maximum cannot increase the
uniform error, so each gap has at most twice that error.

Divide the gap by $(u+1)n^a$ and floor to get $w_{n,0}$. Then set
$$
 w_{n,j+1}=\left\lfloor
 \frac{w_{n,j}\ell(n)u}{S(u+1)(j+1)}\right\rfloor,\qquad
 a_j=\frac{\lfloor\sqrt{S\sum_n w_{n,j}}\rfloor}{S}.
$$
The [rounding theorem](../bend/analytic/rounding.bend) checks the initial
division, the recurrence for each row, the exact sum and the numerator
and denominator of each amplitude. It uses [integer brackets](../bend/math/floor.bend)
derived from the [Euclidean invariant](../bend/primes/euclid.bend).
Identifying the input gaps with the logarithmic prime sum and bounding
real errors still require the arguments here.

For clarity, put $C_v=2+\log m$. Exact weights are
$O(C_v^{j+2})$. The error $|w_{n,j}/S-W_{n,j}|$ starts at
$O(m C_v/S)$. Each step multiplies the preceding error by at most
$C_v$ and adds $O(C_v^{j+3}/S)$ from the log and the floor.
Summing over rows and orders with factors $r^j$ gives an error bounded by
$2^{O_{a,r}(v+J\log(v+2))}/S=o(1)$. By the
[square-root invariants](../bend/math/isqrt.bend), replacing
$U=\sum_n w_{n,j}/S$ by $a_j^2$ loses at most $2\sqrt U/S$,
which fits the same bound after summation.

Finally choose dyadic complex inputs within $2/S$ of square roots
of $\eta$ and $a-p$ respectively. For fixed $p,a$, a telescoping sum
bounds the error in their squared spin factors through order $J$ by
$O((J+1)C^{J+1}/S)$ for a fixed $C>1$, also for squared moduli.
The preceding size bounds absorb this cost. Thus both readings of the
**actual finite program** approach $X,Y$ with errors tending to zero.

The [exclusion theorem](../bend/analytic/transform.bend) accepts any
sequence of initial and step spins. The two limits above would supply
incompatible tails for one such sequence. This rules out the pole
under the stated inputs. No finite run decides the limit, and the
schedule is designed for convergence rather than practical pole search.
