# A pole would separate two readings of one spin

Here is the zero-exclusion step of the [prime-error argument](analytic.md).
The [Bend proof](../bend/analytic/rays.bend) covers the order comparison
and the obstruction for infinite sequences. The argument identifying
those sequences with a transform uses ordinary complex analysis below.

## From a positive tail to two radii

Let $1/2<\beta<1$. Suppose $E(v)$ is real, locally integrable, grows at
most polynomially and satisfies $E(v)\le e^{(\beta-1)v}$ for $v\ge V$.
Let $A(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv$ for $\Re s>1$.
Suppose $A$ extends meromorphically to $\Re s>\beta$ with only simple
poles. At every real pole in that half-plane assume its residue is
positive. Then **there are no poles in that half-plane**.

Indeed form
$$
 F(s)=\int_V^\infty (e^{(\beta-1)v}-E(v))e^{(1-s)v}\,dv
 =\frac1{s-\beta}-A(s)
  -\int_0^V (e^{(\beta-1)v}-E(v))e^{(1-s)v}\,dv .
$$
The integral on the right is entire. The equality holds initially
to the right of 1 and gives the continuation. Every real pole of $F$
has negative residue.

If $\rho$ were a pole, take real $a>1$ so large that
$2a(\Re\rho-\beta)>|\rho|^2-\beta^2$. This puts the closed disk
of radius $|a-\rho|$ about $a$ inside the half-plane. Of the finitely
many poles there take a nearest one $p$, and put
$r=|a-p|>0,\ \omega=(a-p)/r$.
In $|w|<1$ the Taylor series is
$$
 G(w)=F(a-rw)=\sum_{j\ge0} c_j w^j,\qquad
 c_j=\int_V^\infty (e^{(\beta-1)v}-E(v))e^{(1-a)v}
                      (rv)^j/j!\,dv\ge0 .
$$
The coefficient calculation only differentiates at $a>1$. Exponential
decay dominates every fixed derivative there. Holomorphy up to the
nearest pole gives convergence throughout the open disk.

For $0<t<1$ read the rotating and real directions with the same
factor $1-t$. The simple pole gives
$$
 (1-t)G(t\omega)\ \longrightarrow\
 L=\frac{\operatorname{Res}_p F}{r\omega}\ne0 .
$$
Choose a unit $\eta$ with $\eta L=|L|$. The projected reading
$X(t)=(1-t)\Re(\eta G(t\omega))$ therefore tends to a positive number.
The other reading $Y(t)=(1-t)G(t)$ tends to zero if $a-r$ is regular,
or to $\operatorname{Res}_{a-r}F/r<0$ otherwise. This includes ties
among nearest poles. No choice of a pole-free strip above the real
axis is required.

## A single sequence in the trajectory library

Take $t_i=1-1/(i+2)$. At a fixed $i$ truncate both series together
where the remaining sum of $(1-t_i)c_j t_i^j$ is below $1/(i+2)$.
That sum also bounds the absolute projected tail. Choose square roots
$h^2=\eta$ and $z^2=\omega$ of modulus one. For each retained term use
$$
 u_j=\sqrt{(1-t_i)c_jt_i^j}\ h z^j.
$$
Its two readings are $\Re(u_j^2)=(\Re u_j)^2-(\Im u_j)^2$ and
$|u_j|^2=(\Re u_j)^2+(\Im u_j)^2$. They add up separately to
the truncated $X$ and $Y$. This is where the sign of the Taylor
coefficients enters. A negative coefficient cannot be inserted as a
negative real amplitude because the amplitude gets squared.

At fixed truncation both finite outputs are polynomials in the real
amplitudes and the coordinates of $h,z$. By density and continuity
choose rational inputs changing **both** sums by less than $1/(i+2)$.
For instance take the first common dyadic refinement meeting this
tolerance. Exact unitarity of the rational approximations is unnecessary.
This constructs a sequence of finite rational waves, with both errors
at most $2/(i+2)$. This general argument uses the analytic coefficients.
For the zeta benchmark the [integer construction](transform.md) instead
obtains the amplitudes from prime powers and fixes all truncations in
advance. There the modulus of the spin step also carries the pole radius.

## What Bend excludes

On each wave two evaluations independently sum the contributions above.
Each rational uses a positive denominator and two nonnegative numerators
whose difference is the signed numerator. The [cut proof](../bend/math/cuts.bend)
checks that the projected sum has the same denominator, no larger positive
numerator and no smaller negative numerator. This property survives
addition with different input denominators. Therefore every rational
upper bound on the radial sum holds for the projected sum.

The [tail proof](../bend/math/tails.bend) uses the convention of
`3bf9ddd:nc/nt/grh/rational_slice.n`. A nonpositive limit lies
eventually below each $1/(k+1)$ including equality. A positive limit
lies eventually strictly above some $1/(k+1)$. If the two tails
start at $i$ and $j$, evaluate the same wave at $i+j=j+i$.
The comparison there is contradictory. This works for arbitrary
sequences, even when no limit exists but those two tail conditions hold.

Thus the nearest pole is impossible. The proof does not require
locating the abscissa of convergence. It uses a joint approximation
of two directions with the same input at each precision. Bend checks
the sequence implication. Meromorphic continuation, the Taylor integral,
rational approximation and the two limits are proved in prose here.
