# Finding the twist with finite Fourier sums

This gives the twist used in [zero exclusion](analytic.md). The target
is the fixed-height case of [ZeroFreeTwist](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean)
and of `6305be4:math/rh/grh/Landau.lean:3907–3911`.
Here the long part of the L-series is handled by a finite Fourier
transform on residue classes. This proof in ordinary analysis needs
only a subsequence of intervals containing enough primes.

## The line and the prime class

For any fixed modulus $m$, put $h=\varphi(m)$ and
$Z(s)=\prod_{\chi\bmod m} L(s,\chi)$. The [series argument](series.md)
continues the factors, with just one possible pole of $Z$, simple at 1.
By finite character orthogonality the local factor for $p\nmid m$ is
$(1-p^{-es})^{-h/e}$ where $e$ is the order of $p$ modulo $m$.
Indeed the character values there run through the $e$th roots equally
often. Thus the Dirichlet coefficients $b_n$ are nonnegative and
$b_{n^h}\ge1$ for $(n,m)=1$.

If any nonprincipal factor vanished at 1, $Z$ would be entire. Expand
$Z(2-w)$ at $w=0$. Its coefficient at $w^j$ is
$\sum b_n n^{-2}(\log n)^j/j!$. At $w=2$, retaining only $n\le N$
in each coefficient would give $Z(0)\ge\sum_{n\le N}b_n$ for every $N$,
impossible. Hence $Z$ has its simple pole. For real $\sigma>1$, the
logarithm of
$$
 Z(\sigma)^3 |Z(\sigma+it)|^4 |Z(\sigma+2it)|
$$
is nonnegative by the local expansion and
$3+4\cos x+\cos(2x)=2(1+\cos x)^2$. A zero at $1+it$, $t\ne0$,
would make the product tend to zero as $\sigma\downarrow1$. This
proves nonvanishing on the line for all the factors away from the
principal pole.

[The Bend identity](../bend/analytic/line.bend) uses the same readings
as the [two-ray proof](rays.md). Write $A=u^2+v^2$, $B=u^2-v^2$.
It derives $3A^2+2(AB+BA)+(2B^2-A^2)=8u^4\ge0$. For the unit
half-angle spin $(u,v)$ these are exactly the three terms above.
The power-series and Euler-product arguments here remain in prose.

Fix $M=18480q$, $q\ge1$, and a unit class $a=M/2-1$. Euler logarithms
and orthogonality now give, as $\sigma\downarrow1$,
$$
 \sum_{p\equiv a\bmod M}p^{-\sigma}
 =\frac1{\varphi(M)}\log\frac1{\sigma-1}+O_M(1).
$$
The higher prime powers sum absolutely at 1. Each nonprincipal
logarithm stays bounded there by local nonvanishing, since two
continuous branches on the interval differ by a fixed multiple of
$2\pi i$. Hence the reciprocal primes in this class have divergent sum.
For arbitrarily large dyadic $Y$ there must be at least
$Y/(\log Y)^2$ such primes $d$ in $(Y,2Y]$. Otherwise the tail of that
sum would be bounded by a constant times $\sum j^{-2}$.

## A short character sum in mean square

Throughout write $\psi_d(n)=(n/d)$ and
$\|u\|=(Y^{-1}\sum_d |u_d|^2)^{1/2}$ over these primes.
For any fixed complex coefficients $|c_n|\le1$,
$$
 \left\|\sum_{n\le U}c_n\psi_d(n)\right\|
 \ll \sqrt{U\log(2U)}(1+U/\sqrt Y),\qquad U\ge1.
$$
Extend the sum of squares to all odd denominators in the interval,
using Jacobi symbols. After expansion, pairs $n,m$ with $nm$ square
number at most $\sum_{l\le U}\lfloor\sqrt{U/l}\rfloor^2\ll U\log(2U)$
by their common squarefree part. For each other pair the sum over
denominators costs $O(U\log(2U))$.

Here are details of the latter estimate. For a nonsquare $b=nm$, write
$b=s v^2$ with $s>1$ squarefree. By
[quadratic reciprocity](https://people.math.harvard.edu/~siu/math213a/quadratic_reciprocity.pdf)
the symbol $(s/h)$ on odd $h$, extended by zero on even $h$, is a
nonprincipal character of period $D=8\prod_{p\mid s,\ p>2}p$.
It is a product of a factor modulo 8 and one Legendre character at
each odd prime dividing $s$. For $s=2$ the factor at 8 is nonprincipal.
Every unnormalized Fourier coefficient is $O(\sqrt D)$ by the
Chinese remainder theorem. At each odd prime the zero frequency
vanishes, the other frequencies have the same magnitude by substitution,
and finite Parseval gives magnitude $\sqrt p$. The factor at 8 costs
at most 8. The full constant coefficient vanishes. Inverting and
summing each geometric progression over an interval costs at most
$D/(2\min(j,D-j))$ at frequency $0<j<D$. Thus the character sum is
$O(\sqrt D\log(2D))$. To impose $(h,v)=1$, inclusion-exclusion over
primes of $v$ outside $D$ costs at most $v$ terms of this size, each
by multiplicativity. Since $D\le8s$ this gives the asserted bound.
This is the finite Fourier proof of the needed special case of
[Pólya–Vinogradov](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf#page=24).
Summing the square and nonsquare contributions proves the norm bound.

## The long blocks

Fix $1/2<\beta<1$, height $H$, and a compact rectangle $K$ containing
the disks specified below, with $\Re s\ge\sigma_0>1/2$ on $K$.
For each $\chi\bmod M$ define
$$
 P_d(s)=\sum_{n\le\sqrt Y}\mu(n)\chi(n)\psi_d(n)n^{-s}.
$$
Partial summation in the preceding estimate gives
$\|\sup_K|P_d|\|\ll_K\sqrt{\log(2Y)}$. Indeed the derivative of
$x^{-s}$ is bounded by $C_K x^{-1-\sigma_0}$ and the endpoint term
satisfies the same estimate.

We claim the same norm bound for $\sup_K|L(s,\chi\psi_d)|$.
The product character has mean zero by the Chinese remainder theorem.
Its series converges for $\Re s>0$. Use smooth dyadic blocks of size
$N=1,2,4,\ldots$ with weight $\theta(u)=w(u)-w(2u)$ where $w=1$
on $[0,1]$ and $w=0$ on $[2,\infty)$. These weights at $u=n/N$
telescope to 1 for integer $n\ge1$. The smoothed partial sums tend
to the series by partial summation against bounded character sums
for fixed $d$. Each block with $N\le\sqrt Y$ has norm of the supremum
at most $C_K N^{1/2-\sigma_0}\sqrt{\log(2Y)}$ by the same derivative
argument with the cutoff.

For the other blocks put $Q=Md$, $e(x)=\exp(2\pi i x)$. Finite inversion gives
$$
 \chi(n)\psi_d(n)=\frac{\gamma_d}{\sqrt d}
    \sum_{-Q/2<j\le Q/2} a_j\psi_d(j)e(jn/Q),\qquad |\gamma_d|=1,
 \qquad
 a_j=\frac1M\sum_{b\bmod M}\chi(b)e(-j a^{-1} b/M).
$$
Indeed the Fourier coefficient factors over $M$ and $d$. The
inverse of $d$ modulo $M$ is fixed by the progression. The other
factor is a Legendre Gauss sum with a unit multiplier independent
of $j$, and vanishes at $j=0$. In particular the $a_j$ are independent
of $d$ and have modulus at most 1, even for imprimitive $\chi$.

Set $g_s(u)=\theta(u)u^{-s}$ on the positive axis, extended by zero,
and $W(\alpha)=\sum_n g_s(n/N)e(\alpha n)$.
Uniformly on $K$, for $|\alpha|\le1/2$,
$$
 |W(\alpha)|+N^{-1}|W'(\alpha)|
 \ll_K N(1+N|\alpha|)^{-4}.
$$
Both sums have the trivial bound $O_K(N)$ after scaling. For the
decay multiply each by $(1-e(\alpha))^4$. This takes four finite
differences of the smooth weights $g_s(u)$ or $2\pi i u g_s(u)$,
each bounded by $C_K N^{-4}$ by four integrations of derivatives.
There are $O(N)$ nonzero terms and $|1-e(\alpha)|\ge4|\alpha|$.

On each side of zero sum by parts in $j$, with
$S_d(j)=\sum_{l=1}^j a_{\pm l}\psi_d(\pm l)$. Write $u=Y/N$.
For the block multiplied by $N^{-s}$, the endpoint costs at most
$C_{K,M} N^{1-\sigma_0}Y^{-1/2} Y(1+N)^{-4}$, using the trivial
bound at the **varying** endpoint near $Q/2$. The other terms cost
in norm at most
$$
 C_{K,M}\frac{N^{1-\sigma_0}}{\sqrt Y}\,
 \frac1u\sum_{1\le j\le MY}(1+j/u)^{-4}\|S_d(j)\|.
$$
The estimate uses the derivative bound over each interval of length
$1/Q$. One may extend the majorant by zero past the endpoint before
bounding by the fixed summation range. The negative side obeys the same
norm estimate since $\psi_d(-1)$ is independent of $l$.

The sum including $1/u$ is $O_M(\sqrt{u\log(2Y)})$. For $u\ge1$
split at $u$ and sum the powers $j^{1/2}$ and $j^{3/2}/\sqrt Y$,
using $u\le\sqrt Y$. For $u<1$ the bound is even
$O_M(u^3\sqrt{\log(2Y)})$. The endpoint also satisfies
$Y(1+N)^{-4}\ll\sqrt u$. Thus the same
$O_{K,M}(N^{1/2-\sigma_0}\sqrt{\log(2Y)})$ bound holds for the long
blocks. The dyadic series converges since $\sigma_0>1/2$.

## One prime for the whole rectangle

On the dyadic intervals found above, sum the squared estimates for
the finitely many characters. Some eligible $d$ has all the suprema
bounded by $C_{K,M}(\log Y)^{3/2}$. Consider disks centered at
$2+it$, $|t|\le H$, of radii
$$
 r_0=1/2,\qquad r_1=2-\beta,\qquad
 r_2=3/2-(\beta-1/2)/2.
$$
Take $K$ large enough to contain all the largest disks.
On the smallest disks $L(s,\chi\psi_d)P_d(s)-1=O(Y^{-1/4})$ by the
absolutely convergent inverse Euler series. On the largest disks its
size is $O_{K,M}((\log Y)^3)$. Cauchy's estimates for its Taylor
coefficients give on radius $r_1$ the bound
$$
 O_{K,M}\!\left(Y^{-1/4}(r_1/r_0)^J+
                  (\log Y)^3(r_1/r_2)^J\right)
$$
by using the first estimate for degrees below $J$ and the second
thereafter. Taking $J=\lfloor\sqrt{\log Y}\rfloor$ makes this $o(1)$
uniformly in $t$ and $\chi$. A zero on the middle disk would give
modulus 1. These disks cover $\beta\le\Re s\le1$, $|\Im s|\le H$.
Euler products give the remaining half-plane. This proves the
simultaneous twist claim.
