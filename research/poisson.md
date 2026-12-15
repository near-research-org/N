# One-sided Poisson from overlaps of finite boxes

The [sieve](sieve.md) needs an upper bound at finitely many points.
This version of the [Poisson inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/OneSidedPoisson.lean#L13-L19)
uses only finite character sums. It lets us compute the coefficients
and the concentration error with the same binary arithmetic as the adder.

Let $E$ be the totally complex number field in the construction.
Use the [standard Haar measure and character](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/AdditiveCharDefs.lean#L18-L35).
Write $X=\mathbb A_E/E$ and $\chi_y(x)=\psi(yx)$ for $y\in E$.
We will use explicit coordinates on $X$.

Suppose $F\ge0$ is integrable on $\mathbb A_E$ and lower semicontinuous
at every point of a finite $V\subset E$. Put
$\widehat F(y)=\int F(x)\overline{\chi_y(x)}\,dx$. We show
$$
 \sum_{u\in V} F(u)\ \le\
 \sup_{Y\subset E\ {\rm finite}}\sum_{y\in Y}|\widehat F(y)|.
$$

## Where the frequencies come from

Let $e_i$ form an integral basis, $d=[E:\mathbb Q]$, and let $a_i$
be its trace-dual basis. The trace pairing is nondegenerate since
$\operatorname{Tr}(x/x)=d$ for $x\ne0$. Write a representative in
the form
$
  \left(\sum_i t_i e_i,\ z\right),\qquad
  -1/2\le t_i<1/2,\quad z\in\widehat{\mathcal O}_E.
$
Indeed one can first clear all finite denominators by a common
integer $C>0$, choose an integral representative for the cleared
finite part modulo $C$ by the Chinese remainder theorem, and
subtract that representative divided by $C$ diagonally. Two choices
differ by an algebraic integer. Subtracting integral basis multiples
now puts the real coordinates in the indicated intervals uniquely.

The square of the determinant of the full embedding matrix is the
discriminant. Replacing each conjugate row pair by real and imaginary
parts divides the absolute determinant by 2. Thus the real box has
volume $\sqrt{|\mathrm{disc}(E)|}/2^{d/2}$. The normalized finite
volume is its reciprocal, so this is a volume-one fundamental domain,
as in [the compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/RationalPoints.lean#L101-L109).

The character is trivial on diagonal elements because their real and
finite traces cancel. For $L\ge1$ integral and $b_i=a_i/L$, take
$z\equiv\sum z_i e_i\bmod L\widehat{\mathcal O}_E$ with $z_i$ integers.
Then
$
\chi_{b_i}(x)=\exp(2\pi\mathrm i(z_i-t_i)/L).
$
To compute the finite character even if $a_i$ has a denominator, choose
the representative modulo $LC'$ with $C'a_i$ integral. Multiplication
by $b_i$ now leaves integral error. The trace gives $z_i/L$ modulo one.
The characters for different $y$ are distinct already by varying the
real coordinates and using the trace pairing. This is the part of
[adelic duality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/AdeleSelfDual.lean#L26-L33) needed here.

## The finite calculation

Fix $L$ and let $W$ consist of the sums $\sum n_i b_i$
with $0\le n_i<m$, $m$ a positive integer. On $X$ form
$$
 K(x)=\frac1{m^d}\left|\sum_{w\in W}\chi_w(x)\right|^2.
$$
The constant coefficient is 1 by independence of the $b_i$.
A nonconstant character has integral zero by translation invariance,
so $K$ has integral 1. Its coefficient at $\sum u_i b_i$, $u_i\in\mathbb Z$,
is $c(u)/m^d$, where
$$
 c(u)=\prod_i (m-|u_i|)_+ .
$$
Indeed each factor counts the possible first entries of an ordered pair
whose difference is $u_i$. Distinct differences correspond to distinct
characters. In particular $0\le c(u)\le m^d$, $c(0)=m^d$ and
$c(e_i)+m^{d-1}=m^d$. Thus
$$
 \int_X |1-\chi_{b_i}|^2 K = 2-2c(e_i)/m^d=2/m.
$$

[The finite filter](../bend/flow/fejer.bend) computes the count with
saturating subtraction, then multiplies along the axes.
The proofs cover arbitrary side, dimension and offsets. The face identity
takes the moved axis first and any positive side. For any finite list
of nonnegative integer weights $w_u$, the code also proves
$\sum c(u)w_u\le m^d\sum w_u$. This extends to rational weights by
clearing denominators, then to real weights by taking limits in a finite
sum. With $w_u=|\widehat F(-\sum u_i b_i)|$ over the distinct differences,
finite expansion and the triangle inequality give
$$
 \int_{\mathbb A_E} F(x) K(x)\,dx
 \le\sum_{y\in W-W}|\widehat F(y)|.
$$

## Why these particular frequencies suffice

Fix $0<z<\sum_{u\in V}F(u)$, the zero sum being immediate.
Lower semicontinuity gives a neighborhood of zero where
$\sum_{u\in V}F(x+u)>z$. Its image $U$ in $X$ is open.
The periodization $P(x)=\sum_{u\in E}F(x+u)$ is at least $z$
on $U$ by nonnegativity, regardless of the representative.

Choose positive integers $L,r$ so that the box
$|t_i|<1/(2r)$, $z\in L\widehat{\mathcal O}_E$ lies in that neighborhood.
Such congruence subgroups form a neighborhood basis since each finite
list of prime power conditions is implied by divisibility by a single
positive integer.

For $x$ outside $U$, some coordinate either has $z_i\not\equiv0\bmod L$
or $|t_i|\ge1/(2r)$. In the first case $z_i$ is at least one unit from
every multiple of $L$, while $|t_i|\le1/2$. In the second case with
$z_i\equiv0\bmod L$, the distance of $z_i-t_i$ to $L\mathbb Z$ is
$|t_i|$. Thus in both cases
$$
 |1-\chi_{b_i}(x)|\ge 4\,\mathrm{dist}((z_i-t_i)/L,\mathbb Z)
 \ge 2/(Lr)
$$
by the chord bound for sine. Sum the $d$ face estimates to get
$$
 \int_{X\setminus U}K\le\frac{d(Lr)^2}{2m}.
$$
For any positive integer $n$, choose $m=dn(Lr)^2$. Integration over
the fundamental domain and its translates gives
$$
 z(1-1/(2n))\le\int_X P K=\int_{\mathbb A_E}F K
 \le\sum_{y\in W-W}|\widehat F(y)|.
$$
Let $n$ grow with $L,r$ fixed and then increase $z$ to the sampled sum.
This proves the inequality using only finite Fourier expansions.

[The filter](../bend/flow/fejer.bend) verifies the side formula and
returns exact rational coefficients with denominator $m^d$. It uses
[positive integer products](../bend/math/positive.bend) from the
fraction representation in `3bf9ddd:nc/nt/grh/rational_slice.n`.
The field coordinates, local continuity, integrals, chord bound and
limit argument are in prose. The choice of $L,r$ uses the given
function and requested lower threshold. The side formula does not
supply a modulus of continuity for an unspecified function.
