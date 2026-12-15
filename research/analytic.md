# From a weighted prime error to zero exclusion

This gives the analytic part of the [reduction](riemann.md) for fixed
modulus. It replaces two appeals to the compact endgame by a calculation
with the same transform, using a quadratic-twist estimate proved [below](#choosing-one-twist).
It is written mathematics. It uses the classical theorems cited here and
is not a Bend kernel check. The historical comparison is
`6305be4:math/rh/grh/Landau.lean`, especially lines 368–372, 3319–3325
and 3907–3911. The definitions agree with
[PrimeError.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L24-L41).

## One transform gives both signs

Take $M=18480$ or $1$, and $d$ prime in the progression
$9239\bmod18480$. Put $\psi(n)=(n/d)$, and let $L^*$ be the Dirichlet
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

Here we use the classical Euler products, zero-free line and continuation,
as in [NIST DLMF §25.15](https://dlmf.nist.gov/25.15) and the
[archived analytic development](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/PrimeError.lean#L69).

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

Even after multiplication by $1+e^t$, all errors are $o(e^{-t})$.
Consequently for every $0\le X\le e^t$ the weighted integral of
$E_M-XE_1$ over the window is $o(e^{-t})$ uniformly. The mass on that
window tends to one. Some $u\in[t,t^2]$ must satisfy
$E_M(u)-X E_1(u)\le e^{-t}$. No numerical fitting of the scale enters.

## Why one side suffices

Fix $1/2<\beta<\Re\rho<1$. Choose a single $d$ whose twists have no zeros
for $\Re s\ge\beta$ and $|\Im s|\le |\Im\rho|$. Assume the geometric
argument gives $E_M(v)\le e^{(\beta-1)v}$ eventually for this $d$.
After omitting a finite interval the difference on the right minus left
is nonnegative. Its transform is
$1/(s-\beta)-A_M(s)$ up to an entire correction. Any real pole above
$\beta$ would be simple with **negative** residue, by the formula above.

If the abscissa of convergence $c$ exceeded $\beta$, a negative residue
there would force negative values from the right. A regular point is
also impossible. Take $s_0>c$ sufficiently close to $c$ for the Taylor
series around $s_0$ to reach a real point slightly to the left of $c$.
Each Taylor term there is an integral of a nonnegative term. Monotone
convergence implies convergence of the original integral at that point,
contradicting the definition of $c$. Thus the transform is holomorphic
for $\Re s>\beta$. In particular the residue at $\rho$ must vanish.
There are no twist zeros to subtract there, so every untwisted order
vanishes. This excludes the alleged zero.

## Choosing one twist

Here is a fixed-height version of the mean-square argument in
[ZeroFreeTwist.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean).
It uses disks in the $s$ plane to keep all constants on a compact set.
Fix $1/2<\beta<1$ and height $H$. Reduce each character mod $M$ to its
primitive character $\xi$ of conductor $f\mid M$. For primes $Y<d\le2Y$
in the chosen class, $\xi\psi$ is primitive of conductor $Q=fd$.
Removed Euler factors have no zeros for $\Re s>0$.

For any complex $|c_n|\le1$, expand the square and extend the nonnegative
sum to all odd denominators $h\in(Y,2Y]$:
$$
\sum_h \left|\sum_{n\le U}c_n(n/h)\right|^2
\ll (YU+U^3)\log(2U).
$$
Indeed $nm$ square gives at most $O(U\log(2U))$ pairs by extracting the
common squarefree part. Otherwise $h\mapsto(nm/h)$ on odd arguments,
extended by zero on even ones, is a nonprincipal character of modulus
$8nm$ by quadratic reciprocity. The [Pólya–Vinogradov inequality,
Theorem 18](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf#page=24)
bounds its interval sum by $O(U\log(2U))$. This estimate includes
imprimitive characters.

Use the norm $(Y^{-1}\sum_d |\cdot|^2)^{1/2}$ over the eligible primes.
Fix a compact rectangle $K$ with $\sigma=\Re s\ge1/2+\delta$, $\delta>0$,
and containing the disks used below. By partial summation the norm of
the supremum over $K$ of
$P_d(s)=\sum_{n\le\sqrt Y}\mu(n)\xi(n)\psi(n)n^{-s}$ is
$O_K(\sqrt{\log Y})$. In fact for $U\le\sqrt Y$ the norm of its unweighted
partial sums is $O(\sqrt{U\log Y})$, and the integral has weight at most
$C_K U^{-3/2-\delta}$.

The same bound holds for $\sup_K |L(s,\xi\psi)|$. For clarity let
$j\in\{0,1\}$ be its parity, fixed on the progression, and
$G_d(v)=\sum_{n\ge1} n^j\xi(n)\psi(n)e^{-\pi n^2v}$.
By dyadic splitting or integrating the partial-sum bound against the
absolute derivative of $u^j e^{-\pi u^2 v}$ its norm is
$O_M(\sqrt{\log Y}\,v^{-j/2-1/4})$ on $1/(2MY)\le v\le1$.
Indeed the two terms from the bound have relative factor
$Y^{-1/2}v^{-1/2}\le\sqrt{2M}$ after substituting $u\sqrt v$.
For $v>1$ use exponential decay. This also holds for the conjugate sum.

The [theta transformation and Mellin formula](https://personal.math.ubc.ca/~gerg/teaching/613-Winter2023/ACDLMT.pdf)
split the completed integral at $1/Q$. After removing the gamma and π
factors, bounded on $K$ in the needed direction, the two integrals from
$1/Q$ to infinity use weights $v^{(s+j)/2}$ and
$\varepsilon_d Q^{1/2-s}v^{(1-s+j)/2}$ against $dv/v$, with conjugated
coefficients for the second and $|\varepsilon_d|=1$.
For $1/Q\le v\le1$ both weights have modulus at most
$v^{(1/2+\delta+j)/2}$. Extend the integrals by zero below $1/Q$.
The norm bound follows from the triangle inequality for integrals since
$\int_0^1 v^{\delta/2}dv/v<\infty$.

There are $\gg_M Y/\log Y$ eligible primes by the prime number theorem
for a fixed progression. Summing the finitely many squared bounds gives
one prime where all the suprema are $O_{K,M}(\log Y)$. For that prime take
disks centered at $2+it$, $|t|\le H$, with radii
$1/2$, $2-\beta$, $3/2-(\beta-1/2)/2$.
Choose $K$ in advance to contain all these disks. On the smallest disk
$L(s,\xi\psi)P_d(s)-1=O(Y^{-1/4})$ by the absolutely convergent inverse
Euler series. On the largest disk it is $O((\log Y)^2)$.
Hadamard's three-circle theorem makes it $o(1)$ on the middle disk,
uniformly in $t$ and the finite family. A zero there would give modulus 1.
The disks cover $\beta\le\Re s\le1$ up to height $H$ and the Euler product
covers the remaining open half-plane. This is the promised simultaneous
choice of $d$.
