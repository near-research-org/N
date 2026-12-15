# One-sided Poisson from overlaps of finite boxes

The [sieve](sieve.md) needs an upper bound at finitely many points.
This version of the [Poisson inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/OneSidedPoisson.lean#L13-L19)
uses only finite character sums. It lets us compute the coefficients
and the concentration error with the same binary arithmetic as the adder.

Let $E$ be the totally complex number field in the construction.
Use the [volume-one lattice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/RationalPoints.lean#L101-L109)
$E\subset\mathbb A_E$ and the [separating characters](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Adelic/Adeles/AdeleSelfDual.lean#L26-L33)
$\chi_y(x)=\psi(yx)$ for $y\in E$ on the compact quotient
$X=\mathbb A_E/E$. They are distinct and multiply by adding indices.

Suppose $F\ge0$ is integrable on $\mathbb A_E$ and lower semicontinuous
at every point of a finite $V\subset E$. Put
$\widehat F(y)=\int F(x)\overline{\chi_y(x)}\,dx$. We show
$$
 \sum_{u\in V} F(u)\ \le\
 \sup_{Y\subset E\ {\rm finite}}\sum_{y\in Y}|\widehat F(y)|.
$$

## The finite calculation

Choose a rational basis $a_1,\ldots,a_d$ of $E$ and an integer $L>0$.
Set $b_i=a_i/L$, and let $W$ consist of the sums $\sum n_i b_i$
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

Each point of $X\setminus U$ is distinguished from zero by some
$\chi_y$. Compactness gives a finite list of such characters with no
common value 1 there. Choose $L$ clearing the denominators of the
coordinates of **that list** in the rational basis. If all
$\chi_{b_i}$ equal 1, all the listed characters equal 1. Therefore
on $X\setminus U$ the continuous sum $\sum_i|1-\chi_{b_i}|^2$
has a strictly positive minimum $\delta$, unless this set is empty.
It follows that $\int_{X\setminus U}K\le 2d/(m\delta)$, with zero
loss for empty complement.

By integration over the fundamental domain and its translates,
$\int F K=\int_X P K$. Hence the finite upper bound dominates
$z(1-2d/(m\delta))$ for every $m$. Keep $L$ fixed and let $m$ grow,
then let $z$ approach the sampled sum. This proves the inequality.
Only finite Fourier expansions entered the calculation. Compactness,
the character and measure facts, integration and the limiting argument
are mathematical inputs outside the Bend proof.
