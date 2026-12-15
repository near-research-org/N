# A single maximum for the translated energy

The [spread proof](spread.md) needs an upper bound for a sum over a
finite group. I use the local cut and link estimates below to obtain
$M\le 1+2h$. The [compact estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L101-L108)
gives $1+9h$. The calculation replaces induction over restricted kernels
in [the compact proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L222-L258)
by maximizing over stabilizer subgroups of the original kernel.

## What to maximize

Let $G$ be the level group. Put
$\Theta(s)=\|P^*\rho(s)P\|_{HS}^2$. This is nonnegative and of
positive type. Indeed the operators
$u_a=\rho(a)PP^*\rho(a)^*$ satisfy
$\langle u_a,u_b\rangle_{HS}=\Theta(a^{-1}b)$.
Write $A=V^2/(\text{Bessel degree}\cdot\text{mass})>0$,
$h=b^{-4}$ and $L=b^{6k}$, with $b,k$ the filling parameters.

At each of a subset $S$ of the places above the first level prime,
specify a nonzero vector in the frame, either for the ordinary action
or for the inverse adjoint. Let $H$ be the subgroup fixing those
vectors. Among all these choices maximize
$$
Z=\frac{L^{|S|}}{A}\sum_{s\in H}\Theta(s).
$$
There are finitely many choices including the empty one. Fix a maximizer
and put $T=\sum_H\Theta$. For any unused place and any admissible
additional vector, the mass of its stabilizer inside $H$ is at most
$T/L$. Otherwise adding that condition would increase $Z$.

The normalized frame energy $M$ in [the preceding argument](spread.md)
is at most $Z$. In detail, dropping the orthogonal projection increases
or preserves the squared Hilbert–Schmidt norm of the summed operator.
Expanding and grouping pairs by $a^{-1}b$ gives
$M\le D\sum_G\Theta/(|G|V^2)\le\sum_G\Theta/A\le Z$.
The middle step uses the [dimension estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/RowDimension.lean#L15-L16).

## The cost of a singular minor

If an unused place exists, fix **one** of them. Write $q$ for its
residue field size, $n=k+2r+1$ for the full dimension and $r+1$ for
the frame length. Denote the local action on the full space by $U_s$.
For $1\le m\le r+1$ let $E$ include the first $m$ frame vectors
and $B=JE$ for the symmetric nonsingular Gram matrix $J$. The leading
minor in question is the determinant of $C_s=B^t U_s E$.
A vector $B y$ in the dual action corresponds under $J$ to $E y$
in the inverse-adjoint action. Both additional constraints are
[permitted frame constraints](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/CrudeBoundDefs.lean#L25-L40).

For nonzero $y,v\in\mathbb F_q^m$ and a nontrivial additive character
$\psi$, consider the two vectors
$$
\sum_{a\in H} f_{U_a^{-t}B y}\otimes u_a,\qquad
\sum_{a\in H} \delta_{U_a E v}\otimes u_a,
\qquad f_w(z)=q^{-n/2}\psi(-w^t z).
$$
Each family of first factors uses an orthonormal basis. Expanding the
two squared norms therefore gives $|H|$ times the respective stabilizer
masses, each at most $|H|T/L$ after multiplication. With the inner
product conjugate-linear in the first slot, the cross term is
$|H|q^{-n/2}\sum_{s\in H}\Theta(s)\psi(y^t C_s v)$.
Cauchy–Schwarz bounds the absolute value of this character sum by
$q^{n/2}T/L$.

Sum over all $y,v$, including zeros, and divide by $q^m$. Character
orthogonality gives $\sum_s\Theta(s)|\ker C_s|$. The pairs with at
least one zero contribute at most $2T$. The others contribute at most
$q^{m+n/2}T/L$. Every singular matrix has at least $q$ kernel vectors.
This recovers the [determinant estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L28-L31)
on $H$ directly.

By the [size conditions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L32-L53),
$b^{10}\le q\le b^{11}$ and $1000(2r+2)\le k\le b$.
Thus $11(m+n/2)\le 6k$, so each singular minor costs at most $3T/q$.

## Splitting the energy on the fixing set

The fixing set contains the elements of $H$ with all leading minors
nonzero at the chosen place. If all places were already used, it is
$H$. With the same normalization as $Z$, let $B_0$ be the mass outside
the fixing set but inside $H$. The union bound gives $B_0\le a Z$
with $a=3(r+1)/q\le b^{-8}=h^2$, since $r+1\le b$ and $b\ge 1000$.

Set $d=|S|$, $f$ the total number of places in question, $C=A/L^d$
and $X=q^d$. Each element of the fixing set fixes vectors with product
of norms at least $X$. To check the size hypotheses, write $D_1$ for
the Bessel energy and $\tau$ for the tail scale. By
[admissibility](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L289-L312),
$\tau^4=b^{kf}$ and $\tau^{44}D_1\le A$. Hence
$L^d\le\tau^{24}$ and $\tau^{20}D_1\le C$. If $d=f$ then
$\tau^{12}L^d=b^{9kf}\le X^k$, so $\tau^{12} A/X^k\le C$ as well.

View the amplitudes on this set as one vector, with the energy
normalization of [SchurTest](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/SchurTest.lean#L17-L24)
and an additional division by $\sqrt C$. Thus the squared norm is
$Z-B_0$. Write it as $u+v+w$ with squared norms $U,V,W$.

* $u$ is the top level of the cut amplitude. Let $J$ be the cut link
  energy on that level divided by $C\nu^2$, where $\nu$ is the
  unipotent covolume. Use all links for $d<f$. Here $J\le1+h$ is
  the [local sieve step](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L115-L182)
  inside the compact proof. For $d=f$ use no links, so $J=0$.
  The extra size condition for omitted links was checked above.
  [The level-pair estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/CrudeEnergy.lean#L101-L112)
  gives $U\le J+b^{-30}$.
* $v$ is the rest of the cut amplitude. The
  [lower-level bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/CrudeEnergy.lean#L163-L172)
  gives $V\le b^{-30}$.
* $w$ restores the terms removed by cutting. By the
  [cut error bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/SchurTest.lean#L40-L46),
  $W\le b^{-30}D_1/C\le b^{-30}$.

These are the analytic inputs. The following recombination uses only
their individual bounds. In particular it does not use a bound for the
already combined amplitude. Write $t=h^2>0$ and use $b^{-30}\le t^2$.
Then
$$
\begin{aligned}
(1+2t)(tU+V+W)-t\|u+v+w\|^2
&=\|tu-v\|^2+\|tu-w\|^2+t\|v-w\|^2\\
&\ge0.
\end{aligned}
$$
Thus $Z-B_0\le (1+2t)(1+h+t^2+2t)$. This fits the required budget
with an explicit nonnegative remainder for $0<h\le1/16$,
$$
\begin{aligned}
&(1-h^2)(1+2h)-(1+2h^2)(1+h+h^4+2h^2)\\
&\quad=h(1-16h)+h^2\left[4(1-h)+(7+2h^2)(1-h^2)\right].
\end{aligned}
$$

## Cancellation at the maximum

Add the three nonnegative gaps,
$$
[(1-h^2)(1+2h)-(Z-B_0)]+[aZ-B_0]+(h^2-a)Z
=(1-h^2)(1+2h-Z).
$$
Since $1-h^2>0$, we get $M\le Z\le1+2h$. There is no division by
$T$ and no lower bound on an individual stabilizer mass.

[`three_squares`, `fixing_bound` and `peak_bound`](../bend/rh/spread.bend)
check the signed calculation and the strict cancellations. The group,
Fourier, norm and maximum arguments are in prose. The sieve and local
amplitude estimates still require native constructions.
