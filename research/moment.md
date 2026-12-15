# A single maximum for the translated energy

The [spread proof](spread.md) needs an upper bound for a sum over a
finite group. The argument below uses the local
[fixing-set estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L101-L108)
as input. It replaces the induction over restricted positive-type kernels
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

## Cancellation at the maximum

The fixing set contains the elements of $H$ with all leading minors
nonzero at the chosen place. If all places were already used, the fixing
set is $H$. With the same normalization as $Z$, let $B_0$ be the mass
outside the fixing set but inside $H$. The union bound gives
$B_0\le aZ$ for $a=3(r+1)/q\le h$. The local fixing-set estimate,
using the amplitude identification of $\Theta$, gives
$Z-B_0\le(1-h)(1+9h)$. Adding the three nonnegative gaps yields
$$
[(1-h)(1+9h)-(Z-B_0)]+[aZ-B_0]+(h-a)Z
=(1-h)(1+9h-Z).
$$
Since $1-h>0$, we get $M\le Z\le1+9h$. There is no division by
$T$ and no lower bound on an individual stabilizer mass.

[`peak_bound` and `moment_bound`](../bend/rh/spread.bend) check the
signed calculation and the strict cancellation. The group, Fourier
and maximum arguments here are in prose. The remaining external
estimate at this step bounds energy on fixing sets, including the
case where every place is constrained.
