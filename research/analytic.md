# From a weighted prime error to zero exclusion

This gives the analytic part of the [reduction](riemann.md) for fixed
modulus. It replaces two appeals to the compact endgame by a calculation
with the same transform and a [finite Fourier estimate](twist.md).
The [two directions of the same series](rays.md) give a Bend proof of
the order obstruction. The analytic statements use the cited results
and the written arguments here. The historical comparison is
`6305be4:math/rh/grh/Landau.lean`, especially lines 368–372, 3319–3325
and 3907–3911. The definitions agree with
[PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L24-L41).

## One transform gives both signs

Fix $q\ge1$ and take $d$ prime congruent to $9240q-1$ modulo
$18480q$. Use $M=18480q$ or $1$, with $q=1$ for the zeta benchmark.
Put $\psi(n)=(n/d)$, and let $L^*$ be the Dirichlet
L-function with its pole removed by multiplication by $s-1$ for a
principal character. The twists $\chi\psi$ are nonprincipal. For either modulus use
$\lambda_M(r)=\mathbf1_{r\equiv1\bmod M}\Lambda(r)(1-\psi(r))$
in $R_M$. For $M=1$ the indicator is always one. Define

$$
G_M(s)=\frac{1}{\varphi(M)}
\left(\sum_{\chi\bmod M}
\left[\frac{(L^*)'}{L^*}(s,\chi\psi)-
\frac{(L^*)'}{L^*}(s,\chi)\right]-1\right).
$$

Conjugate pairing makes $G_M(1)$ real. Write $E_M(v)=R_M(e^v)$ with
constant $G_M(1)$. For $\Re s>1$ a term $(1/r-1/x)_+$ has Mellin
integral $r^{-s}/(s(s-1))$ against $x^{-s}dx$ on $[1,\infty)$.
By character orthogonality and the Euler products,
$\sum_r\lambda(r)r^{-s}=G_M(s)+1/\varphi(M)+1/(\varphi(M)(s-1))$.
The last two terms divided by $s(s-1)$ give exactly the transform of
$\log(x)/\varphi(M)$. Hence

$$
A_M(s)=\int_0^\infty E_M(v)e^{(1-s)v}\,dv
      =\frac{G_M(s)/s-G_M(1)}{s-1}.
$$

Absolute convergence here follows already from $0\le\lambda(r)\le2\log r$,
which gives $E_M(v)=O(1+v^2)$. The standard nonvanishing of Dirichlet L
on the line 1 makes $A_M$ holomorphic on a neighborhood of every point
with $\Re s\ge1$, including the removable point 1. For $0<\Re s<1$,
its only possible singularities are simple poles with residue

$$
\frac{\sum_\chi(\operatorname{ord}_s L(\cdot,\chi)-
                  \operatorname{ord}_s L(\cdot,\chi\psi))}
     {\varphi(M)s(1-s)} .
$$

For the ingredients see [the Hasse continuation](series.md),
[nonvanishing on the line](twist.md#the-line-and-the-prime-class),
[NIST DLMF §25.15](https://dlmf.nist.gov/25.15) and the
[archived analytic development](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L69).
The [integer anchor](anchor.md) shows how the normalization follows
from the historical estimate even when no constant is specified.
At level 18480 the [integer transform](transform.md) uses the same
continuation to compute the two readings from prime powers alone,
given a twist, exponent, center and spin directions.

## A second scale in every sufficiently long window

Take $N=\lfloor t^2/2\rfloor$ and the nonnegative unit-mass weight
$g(v)=e^{-v}v^N/N!$. The closed disk of radius 1 about 2 has a slightly
larger concentric disk of analyticity for each of $A_M,A_1$ by compactness.
Cauchy's derivative estimate at 2 gives
$|\int g E|=|A^{(N)}(2)|/N!\le C(1+\delta)^{-N}$ for both functions.
The integral of $g(1+v^2)$ outside $[t,t^2]$ is exponentially small in
$t^2$. On the left multiply by $e^{t-v}\ge1$, on the right by
$e^{(v-t^2)/4}\ge1$. The two bounds are respectively
$O((N+1)^2 e^t 2^{-N})$ and $O((N+1)^2 e^{-t^2/4}(4/3)^N)$.

Normalize all four readings by $m=\int_{[t,t^2]}g$, which tends to
one by the same tail estimate. For $j=M,1$, let $F_j$ be the integral
of $g E_j$ over the whole half-line divided by $m$, and $B_j$ the
integral over the omitted part divided by that same $m$.
The bounds above decay like a polynomial times $e^{-ct^2+O(t)}$ for
some fixed $c>0$. In particular each absolute value is at most
$\delta=e^{-3t}$ eventually. For $0\le X\le D=e^t$, choose $u$
minimizing the continuous $E_M-XE_1$ on the window. Its value $S$
is at most the weighted mean $A=F_M-B_M-X(F_1-B_1)$. Thus
$$
\begin{aligned}
 e^{-t}-S={}&(\delta-F_M)+(\delta+B_M)
   +X[(\delta+F_1)+(\delta-B_1)]\\
 &+2(D-X)\delta+[e^{-t}-2(1+D)\delta]+(A-S)\ge0 .
\end{aligned}
$$
The bracket on the second line is eventually nonnegative since
$2(1+e^t)e^{-2t}\to0$. This choice of $u$ works for the requested
multiplier. It need not work for all multipliers simultaneously.
[The window identity](../bend/rh/window.bend) and
[its sign proof](../bend/rh/check.bend) use the same four readings
in the mean and in the separate error estimates. The analytic bounds
and existence of a minimum are the inputs to that deduction.

## Why one side suffices

Fix $1/2<\beta<\Re\rho<1$. Choose a single $d$ whose twists have no zeros
for $\Re s\ge\beta$ and $|\Im s|\le |\Im\rho|$. Assume the geometric
argument gives $E_M(v)\le e^{(\beta-1)v}$ eventually for this $d$.
Apply the [nearest-pole argument](rays.md) to $A_M$. At a real pole
above $\beta$ the residue formula is strictly positive. The twist
orders vanish there, the untwisted orders are nonnegative, and the
denominator is positive since any such pole lies below 1. Consequently
there are no poles anywhere in $\Re s>\beta$. In particular the residue
at $\rho$ vanishes. There are no twist zeros to subtract there, so
every untwisted order vanishes. This excludes the alleged zero.

## Choosing one twist

The [finite Fourier argument](twist.md) finds such a prime for
every fixed $M=18480q$, $1/2<\beta<1$ and finite height. It also
supplies the twist for the principal character at level 1, since
removing Euler factors does not change zeros in $\Re s>0$.
Only the case $M=18480$ is needed in the [main reduction](riemann.md).
