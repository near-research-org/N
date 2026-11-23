# The single-glyph projection update

These are elementary Hilbert-space identities derived from the proposed semilocal map
`T = I - p^(-1/2) U`, where `U` is unitary dilation. They are mathematical proofs, not
Lean-checked results. They do not identify the Sonin trace with Weil's prime term.

## Exact graph and a quadratic remainder

Let `P` project onto a closed subspace `H`, let `Q = I-P`, and put

\[
r=p^{-1/2},\qquad A=PU|_H,\qquad B=QU|_H,\qquad X=I-rA.
\]

Because `0 < r < 1`, `X` is invertible by its Neumann series. The subspace
`(I-rU)H` is the graph, over `H`, of

\[
K=-rBX^{-1}=-\sum_{j\geq0}r^{j+1}BA^j.
\]

Writing `D = (I+K* K)^(-1)`, its orthogonal projection is exactly

\[
P_p=\begin{pmatrix}D&DK^*\\KD&KDK^*\end{pmatrix}
\quad\text{on }H\oplus H^\perp.
\]

Since `A* A+B* B=I`,

\[
X^*X-(1-r^2)B^*B=(A-rI)^*(A-rI)\geq0.
\]

Congruence by `X^(-1)` therefore gives `||K|| <= r/sqrt(1-r^2)`.
In particular the two diagonal blocks of `P_p-P` have norm at most `r^2`.
For the off-diagonal block, with `K_0=-rB`,

\[
\|KD-K_0\|
\leq\|K-K_0\|+\|K(D-I)\|
\leq\frac{r^2}{1-r}+\frac{r^3}{\sqrt{1-r^2}}.
\]

Here the first term uses the Neumann series; the second follows from the increasing
function `x^3/(1+x^2)` applied to the singular values of `K`. Consequently

\[
\boxed{\displaystyle
\left\|P_p-P+r(QUP+PU^*Q)\right\|
\leq r^2\left(1+\frac1{1-r}+\frac r{\sqrt{1-r^2}}\right)
\leq\frac{4+\sqrt2}{p}.}
\]

The last inequality holds for every prime `p`, because `r <= 1/sqrt(2)`.
Thus **the projection update has a genuinely quadratic remainder**. Its linear term
is the part of dilation that crosses the boundary of the old subspace.

For a sequence of primes, update the subspace after each step. The linear terms then
telescope up to these errors:

\[
\left\|\sum_{j=1}^m p_j^{-1/2}
 (Q_{j-1}U_{p_j}P_{j-1}+P_{j-1}U_{p_j}^*Q_{j-1})\right\|
\leq1+(4+\sqrt2)\sum_{j=1}^m\frac1{p_j}.
\]

The `1` bounds the difference of two orthogonal projections. Even the elementary
harmonic-sum bound makes this `O(1+S)` when all `p_j <= exp S`, with distinct primes.
This controls vector quadratic forms in the ambient Hilbert norm. It is **not** a
bound for the localized trace appearing in the Weil problem.

## Exact formula for the finite-basis experiment

Let `h_i` be an orthonormal basis of the current finite subspace. Set
`C=A+A*`, `v(t)=(hat h_i(t))`, `c(t)=cos(t log p)`. The Gram matrix after applying
`T` is

\[
G=(1+r^2)I-rC,\qquad G\geq(1-r)^2I.
\]

The density of the reorthonormalized image is

\[
\kappa_p(t)=|1-r e^{-it\log p}|^2\,v(t)^*G^{-1}v(t).
\]

No expansion or smallness approximation is needed for the following identity:

\[
\boxed{\displaystyle
\kappa_p(t)-\kappa(t)
=r\,v^*(C-2cI)v
+r^2\,v^*(C-2cI)(C-rI)G^{-1}v.}
\]

Proof: `|1-r exp(-it log p)|^2 I-G = r(C-2cI)`. Multiply by `G^(-1)` and use
`G^(-1)-I=r(C-rI)G^(-1)`. All these matrix factors commute. This is a direct
way to measure the actual second-order correction without subtracting nearby small
eigenvalues. Its absolute value is at most

\[
4r^2\frac{2+r}{(1-r)^2}\,\kappa(t),
\]

using `||C|| <= 2` and `|c| <= 1`. The bound is relative to the old density;
it does not supply a support-uniform absolute trace bound.

Equivalently, if

\[
\mathcal K(t,s)=\sum_i\widehat h_i(t)\overline{\widehat h_i(s)},
\]

the linear term is exactly

\[
2r\int_\mathbb R
 [\cos(s\log p)-\cos(t\log p)]\,|\mathcal K(t,s)|^2\,\frac{ds}{2\pi}.
\]

This follows from Parseval and the fact that dilation is multiplication by
`exp(-is log p)` after the logarithmic Fourier transform. It displays the necessary
coupling: the prime acts through the existing subspace's reproducing kernel, not
through its Euler multiplier alone.

## Where this stops

1. A nonzero Euler multiplier does not force a nonzero projection change. If
   `UH` is contained in `H`, the Neumann series gives `(I-rU)H=H` exactly.
   Therefore identifying the linear boundary term with a Weil prime term requires
   a special identity for the actual Sonin subspace.
2. The Weil expression uses a localized or regularized trace. An `O(1/p)` operator
   norm bound cannot be inserted into that trace without a trace-class estimate:
   small norm can coexist with infinite trace. The logarithmic Fourier convolution
   on the full ambient space is not trace class merely because its multiplier is
   smooth or integrable.
3. A finite box and a thresholded projector do not certify that trace estimate or
   the infinite-dimensional limit. They can test the exact Gram identity above.

The concrete next analytic target is a trace identity for the linear boundary
commutator, together with a summable-in-primes bound for the **localized trace** of
the quadratic remainder. The operator estimate makes the proposed second-order
route precise; it does not prove either missing trace assertion or RH.

## An interval model gives the prime term exactly in the limit

The following verifies the proposed toy calculation. Its space is
`H_d = L²([0,d])` inside `L²(R,du)`, **not the Sonin space**. Let
`ell = log p`, `r = p^(-1/2)`, and let `U h(u) = h(u-ell)`.

Decompose the real line by `u = y+j ell`, `0 <= y < ell`. If a fiber of `H_d`
has `n` consecutive points, the corresponding fiber of `(I-rU)H_d` is spanned
by `e_j-r e_(j+1)`, `0 <= j < n`, in a space of dimension `n+1`. Its
orthogonal complement is the single vector

\[
w_j=r^{n-j},\qquad 0\leq j\leq n.
\]

Indeed `w_j-r w_(j+1)=0`. Thus the change in Fourier trace density on this
fiber, at `theta=t ell`, is exactly

\[
D_n(\theta)=1-
\frac{\left|\sum_{j=0}^n r^j e^{ij\theta}\right|^2}
     {\sum_{j=0}^n r^{2j}}.
\]

This includes `n=0`, for which `D_0=0`. Writing `d=m ell+beta`,
`0 <= beta < ell`, there are `m+1` points for `0 <= y < beta` and `m`
points for the other residues. Consequently the full density change is

\[
\Delta\kappa_d(t)=\beta D_{m+1}(t\ell)+(\ell-\beta)D_m(t\ell).
\]

The geometric series gives

\[
D_\infty(\theta)
=1-\frac{1-r^2}{|1-r e^{i\theta}|^2}
=-2\sum_{k\geq1}r^k\cos(k\theta).
\]

In particular `ell D_infinity(t ell)` is the full prime-power Weil density
for the prime `p`, with the sign and `log p` weight required in `sonin.py`.
For `a=r^(n+1)` the exact defect is

\[
D_n-D_\infty
=\frac{2(1-r^2)}{|1-r e^{i\theta}|^2}
  \frac{a(\cos((n+1)\theta)-a)}{1-a^2}.
\]

Hence

\[
|D_n-D_\infty|
\leq 2\frac{1-r^2}{|1-r e^{i\theta}|^2}\frac{a}{1-a}.
\]

Since `r^(m+1) <= exp(-d/2)`, uniformly in `t`,

\[
\boxed{\displaystyle
|\Delta\kappa_d(t)-\ell D_\infty(t\ell)|
\leq2\ell\frac{1+r}{1-r}
\frac{e^{-d/2}}{1-e^{-d/2}}\qquad(d>0).}
\]

Thus convergence is `O_p(exp(-d/2))`. The first-order coefficient in `r`
(holding the shift `ell` fixed) is exactly
`-2 min(d,ell) cos(theta)`. It agrees with the first prime term once
`d >= ell`. This is a coefficient statement, not an exact formula for the
full density at nonzero `r`.

An alternative exact formula displays every Fourier coefficient:

\[
D_n(\theta)=-2\sum_{k=1}^n
r^k\frac{1-r^{2(n-k+1)}}{1-r^{2(n+1)}}\cos(k\theta).
\]

The defect's cosine coefficients are positive: for `1 <= k <= n` they are
`2 r^(2n+2-k) (1-r^(2k))/(1-r^(2n+2))`, and for `k>n` they are `2 r^k`.
Positive cosine coefficients do not mean an everywhere-positive function.

### A genuine relative trace consequence in the toy model

Let `w(t)` be nonnegative, even, bounded, and integrable, and let `A_w` be
the operator with Fourier multiplier `w`. Both compressed traces below are
finite. Set

\[
g(u)=\frac1{2\pi}\int_\mathbb R w(t)e^{itu}\,dt.
\]

Integrating the uniform bound proves

\[
\begin{aligned}
\lim_{d\to\infty}\bigl[
\operatorname{Tr}(P_{(I-rU)H_d}A_wP_{(I-rU)H_d})
-\operatorname{Tr}(P_{H_d}A_wP_{H_d})\bigr]
=-2\log p\sum_{k\geq1}p^{-k/2}g(k\log p).
\end{aligned}
\]

The series is absolutely convergent because `g` is bounded. For
`w=|F|²`, `g` is the test function's autocorrelation, with the Fourier
normalization used by the numerical files.

This establishes the proposed prime term as a relative trace of two positive
projections in the interval model. Each trace itself grows with `d`; their
difference can have either sign. It does not prove positivity of Weil's form.
Nor does it identify `d` with `log(t/(2 pi))` for the genuine Sonin space.
That identification would require a uniform comparison of the actual Sonin
reproducing kernel with this interval model, including control when primes
and support grow. The fixed-prime error estimate above cannot simply be
summed over every prime: its constants contain `log p`, and the number of
primes grows.
