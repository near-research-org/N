# Several glyphs: exact boundary operator and the pole subtraction

Mathematical derivations, not Lean-checked results. This studies the logarithmic
interval model `H_d = L²([0,d])`; it does not identify that model with Sonin space.

Let `Pset` be a finite set of primes, `q = product Pset`, `ell = log q`,
and `U_a f(u) = f(u-log a)`. Then

\[
T=\prod_{p\in\mathrm{Pset}}(I-p^{-1/2}U_p)
 =\sum_{a\mid q}\frac{\mu(a)}{\sqrt a}U_a.
\]

Here `q` is squarefree. The inverse is

\[
W=T^{-1}=\sum_{\substack{n\geq1\\n\ \mathrm{Pset\!\!-smooth}}}
 \frac1{\sqrt n}U_n.
\]

The latter converges in operator norm for each fixed finite set, since the sum
of its coefficients is `product_p (1-p^(-1/2))^(-1)`. The inverse coefficients
are positive smooth-number weights, **not** Möbius coefficients.

## Exact compressed inverse and boundary interaction

Write `P_d` for restriction to `[0,d]`. The compressed causal operator
`A=P_d T|H_d` has the exact inverse

\[
A^{-1}=P_dW|_{H_d}
 =\sum_{\substack{n\ \mathrm{Pset\!\!-smooth}\\n\leq e^d}}
 \frac1{\sqrt n}P_dU_n|_{H_d}.
\]

This is a finite sum. Products of sufficiently many strictly positive shifts
vanish after compression, so multiplication of the finite Neumann series
proves the identity. Terms at endpoints are immaterial in `L²`.

The image `T H_d` is the graph of `K=(I-P_d)T A^(-1)`. Its orthogonal
projection is given by the graph formula in `CODEX-OPERATOR.md`. Thus the full
Gram inverse also contains `(I+K* K)^(-1)`; it cannot be replaced merely by
the causal inverse `W`.

For an input point `v` and output point `u=v+log n>d`, the coefficient of
`f(v)` in `Kf(u)` is exactly

\[
\boxed{\displaystyle
\frac1{\sqrt n}
\sum_{\substack{a\mid\operatorname{rad}(n)\\\log a\geq u-d}}\mu(a).}
\]

This applies when `n` is `Pset`-smooth and `0 <= v <= d`; otherwise that
term is absent. Equivalently, with `x=exp(d-v)` and `n>x`, the sum is over
`a | rad(n)` with `n/a <= x`. It is a truncated Möbius divisor sum.

To derive it, expand `T P_d W P_d`: its `n=ab` coefficient is
`mu(a)/sqrt(n)`, and the intermediate cutoff is `v+log b <= d`.
The full divisor sum would vanish for `n>1`; the moving cutoff prevents
that cancellation.

There is a second exact formula, often better for estimates. Put `delta=u-d>0`.
Since `TWf=f=0` at `u>d`,

\[
\boxed{\displaystyle
Kf(u)=-\sum_{\substack{a\mid q\\\log a<\delta}}
 \frac{\mu(a)}{\sqrt a}\,Wf(u-\log a).}
\tag{1}
\]

Every argument of `Wf` in (1) is strictly greater than `d`. These identities
hold almost everywhere; choices at the finitely many boundary endpoints do
not affect the operators.

### Two independent shifts: 2 and 3

For `n=6`, the unweighted divisor coefficient is

\[
\sum_{\substack{a\mid6\\6/a\leq x}}\mu(a)
=\begin{cases}
1&1\leq x<2,\\
0&2\leq x<3,\\
-1&3\leq x<6.
\end{cases}
\]

Thus the same product word has positive, zero, or negative boundary weight
depending on the cutoff. In particular the exact integer certificates are
`b(1,6)=1`, `b(2,6)=0`, and `b(3,6)=-1`.

More generally, for `n=2^i 3^j>1`, the coefficient before `1/sqrt(n)` is:

| Output strip | Coefficient, when the input point lies in `[0,d]` |
| --- | --- |
| `0 < delta < log 2` | `-1` for every such `n` |
| `log 2 < delta < log 3` | `-1` for pure powers of 3, otherwise `0` |
| `log 3 < delta < log 6` | `+1` when both `i,j >= 1`, otherwise `0` |
| `delta > log 6` | `0` |

These are genuine mixed-shift effects, not a sum of the separate single-prime
updates. The last strip is produced entirely by the product term.

## What fails without the pole constraint

On the first strip `0 < delta < log(min Pset)`, (1) reduces to
`Kf(u)=-Wf(u)`. There is no coefficient cancellation there.

For example, suppose `Pset` contains every prime at most an integer `N>=2`,
put `d=log N`, and take `f=1_[0,d]`. For `d<u<d+log 2`, all integers
`2 <= n <= N` contribute positively to `Wf(u)`. Therefore

\[
\|K\|^2\geq
\frac{\log2}{\log N}
\left(\sum_{n=2}^N\frac1{\sqrt n}\right)^2
\geq\frac{\log2}{\log N}\frac{(N-1)^2}{N}.
\]

This rules out polynomial-in-`log N` control of the **unconstrained** graph
norm. It is not an obstruction on the pole-annihilating subspace: this test
has a nonzero pole functional.

There is also a pointwise-density obstruction to a naive uniform limit.
Since `kappa_Hd=d` and the new projection has nonnegative density,
`Delta kappa_d(0)>=-d`. The proposed limiting prime density at zero is

\[
-2\sum_{p\in\mathrm{Pset}}\frac{\log p}{\sqrt p-1}.
\]

Thus uniform absolute error at most `epsilon` requires

\[
d\geq2\sum_{p\in\mathrm{Pset}}\frac{\log p}{\sqrt p-1}-\epsilon.
\]

This is exact and does not use a prime-counting asymptotic. It concerns raw
pointwise density, not a trace after retaining pole cancellation.

## Pole subtraction removes the first-strip exponential example

Define the all-integer operator

\[
W_{\rm all}f(z)=\sum_{n\geq1}\frac1{\sqrt n}f(z-\log n),
\qquad I_f=\int_0^d f(v)e^{-v/2}\,dv.
\]

Let `f` be `C¹` with compact support in `[0,d]`, so its endpoint values
vanish. For `z>=d`, apply Euler summation to
`F_z(x)=x^(-1/2)f(z-log x)` on `x>=1`. Its integral is
`exp(z/2) I_f`. With `g=f'+f/2`,

\[
\left|W_{\rm all}f(z)-e^{z/2}I_f\right|
\leq e^{-z/2}\int_0^d e^{v/2}|g(v)|\,dv
\leq e^{(d-z)/2}\|g\|_2.
\tag{2}
\]

The first inequality follows from `|sum F-integral F|<=integral |F'|`;
the second uses `integral_0^d exp(v) dv <= exp(d)`. One can gain a factor
`1/2` by using the centered sawtooth formula below. No RH estimate is used.

If `I_f=0`, the exponential main term vanishes. Hence the previous constant
function does **not** disprove boundedness after imposing this constraint.

### When smooth-number and all-integer operators agree

For a given `z`, only `n<=exp(z-eta)` can contribute when `f(v)=0` for
`v<=eta`. Thus `W=W_all` there if `Pset` contains every prime at most
`exp(z-eta)`.

In particular, throughout the first strip `d<z<d+log2`, agreement holds if
the prime set contains all primes up to `2 exp(d)`. Alternatively, primes
through `exp(d)` suffice when `f` vanishes on `[0,log2]`.

Without one of these conditions, applying (2) directly to `W` is incorrect.
Writing

\[
R_{\mathrm{Pset}}f(z)=
\sum_{\substack{n\geq1\\n\text{ is not Pset-smooth}}}
 \frac1{\sqrt n}f(z-\log n),
\]

the exact relation is `Wf = W_all f - R_Pset f`.

For primes through `N`, when `N<exp(z)<N²`, each excluded contributing
integer has exactly one prime factor `p>N`, with exponent one. Consequently

\[
R_{\mathrm{Pset}}f(z)=
\sum_{m<e^z/N}\frac1{\sqrt m}
\sum_{N<p\leq e^z/m}\frac1{\sqrt p}f(z-\log m-\log p).
\]

Here `m<N` and is automatically smooth. This is an exact large-prime/cofactor
term; it must be retained, not classified as numerical error.

## Later strips and the precise remaining cancellation

Even when `W=W_all` for every argument in (1), applying (2) separately to
each summand gives only

\[
|Kf(u)|\leq e^{-\delta/2}
 \#\{a\mid q:a<e^\delta\}\,\|g\|_2
\leq e^{\delta/2}\|g\|_2
\qquad(I_f=0).
\]

Thus pole cancellation is effective on the first strip, but the elementary
triangle bound loses exponentially on later strips. The Möbius signs in
(1) must be kept.

The Euler remainder makes their role explicit. With
`psi(x)={x}-1/2`, integration by parts gives

\[
W_{\rm all}f(z)-e^{z/2}I_f
=-e^{-z/2}\int_0^d e^{v/2}g(v)\psi(e^{z-v})\,dv.
\]

Substitution into (1), including the missing nonsmooth numbers, yields

\[
\begin{aligned}
Kf(u)={}&-e^{u/2}I_f
 \sum_{\substack{a\mid q\\a<e^\delta}}\frac{\mu(a)}a\\
&+e^{-u/2}\int_0^d e^{v/2}g(v)
 \sum_{\substack{a\mid q\\a<e^\delta}}
 \mu(a)\psi(e^{u-v}/a)\,dv\\
&+\sum_{\substack{a\mid q\\a<e^\delta}}
 \frac{\mu(a)}{\sqrt a}R_{\mathrm{Pset}}f(u-\log a).
\end{aligned}
\tag{3}
\]

Formula (3) is exact almost everywhere. It separates the pole, the actual
moving Möbius/sawtooth sum, and the finite-prime exclusion term.
When the prime set includes every prime below `exp(delta)`, the middle sum
is the ordinary Möbius sum over integers `a<exp(delta)` (nonsquarefree
terms have zero coefficient).

### A proposed uniform estimate can already assume RH

For integer `Y>=1`, set

\[
S(Y,X)=\sum_{a\leq Y}\mu(a)\bigl(\{X/a\}-\tfrac12\bigr).
\]

The apparently technical bound
`|S(Y,X)| <= C_epsilon Y^(1/2+epsilon)` uniformly for **all** `X>=Y`
already implies the RH-equivalent Mertens bound. Indeed take
`X=lcm(1,...,Y)`. Every `X/a` is integral, and exactly

\[
S(Y,X)=-\tfrac12\sum_{a\leq Y}\mu(a).
\]

If the sawtooth is assigned a different value at integers, the same conclusion
follows by taking `X=lcm(1,...,Y)+h` and letting `h` decrease to zero.

This does not rule out bounds using the actual integral in (3), or restricted
`X`-ranges with carefully tracked constants. It prevents silently replacing
the remaining arithmetic estimate by a uniform square-root hypothesis.

The next substantive target is therefore the **combined, smoothed expression
in (3)** on the pole-annihilating subspace, together with its finite-prime
exclusion term and the projection's Gram normalization. The unconstrained
graph-norm obstruction does not settle that target. Neither does the
single-prime limit supply its needed uniform bound.
