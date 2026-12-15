# Identifying the constant in the integer-window implication

This proves the mathematical implication called
`LandauFromIntegerWindows` in `3bf9ddd:nc/nt/grh/landau.n`
under the usual interpretation of its rational names. The implication
does **not** prove the input estimate. The [main reduction](riemann.md)
only needs the modulus-one case and gets its estimate directly on real
scales. This note handles the stronger historical quantifiers.
For the zeta case a [window maximum](transform.md) recovers the
normalization from the one-sided bound alone and supplies a rate.

## What the input means

Fix any character modulo $q\ge1$. Set $M=18480q$, $a=M/2-1$.
Then $a^2\equiv1\bmod M$ and $a\equiv7\bmod8$. In
`3bf9ddd:nc/nt/grh/prime_sums.n` the indices for $q,M,d,x$ store
predecessors. The odd multiplier of $M/2$ in the condition on $d+1$
says exactly $d\equiv a\bmod M$. In particular $d$ is prime to $M$.

For any such prime $d$ write $\phi=\varphi(M)$ and
$$
 B(x)=\phi\sum_{r\le x}\mathbf1_{r\equiv1\bmod M}
    \Lambda(r)(1-(r/d))(1/r-1/x)-\log x,\qquad x\ge1.
$$
This is the inner limit of the archived weighted sum at every integer
$x$. The residue test uses $r-1$. The factor list contributes the
logarithm of its first prime just when the nonempty list consists
entirely of that prime. The empty list contributes zero. Counting
square hits gives weights $1,0,2$ at zero, nonzero squares and
nonsquares respectively. The logarithm and exponential limits follow
from [the series calculation](series.md).

The Cauchy name in Anchor gives a real $c$. Passing to the inner limit
at a fixed integer $x$ in the two inequalities defining proximity
gives $|B(x)-c|\le 1/(k+1)$ for all sufficiently large integers $x$,
for each $k$. Hence $B(n)\to c$. At a fixed sufficiently large integer
$n$ first take the inner limit in the one-sided estimate, then let the
tolerance tend to zero. For every integer $j\ge3$ this yields
$$
 B(n)-c\le \phi n^{-1/2+1/j}\qquad(n\ge N_{j,d,M}).
$$
Here the threshold precedes the tolerance in the archived definition.
No uniform rate in the inner truncation is assumed.

## The anchor is forced

$B(x)+\log x$ is nondecreasing. Thus for $n\le x\le n+1$,
$$
 B(n)-\log(1+1/n)\le B(x)\le B(n+1)+\log(1+1/n).
$$
This both extends the limit to the real axis and gives the upper
estimate there with an extra $1/n$. With $E_M(v)$ and $G_M$ as in
[the transform](analytic.md),
$E_M(v)=B(e^v)/\phi-G_M(1)$ therefore tends to $b=c/\phi-G_M(1)$.
For $t>0$,
$$
 t A_M(1+t)=\int_0^\infty E_M(u/t)e^{-u}\,du\ \longrightarrow\ b .
$$
Dominated convergence applies because the limit and local continuity
give a global bound. Regularity of $A_M$ at 1 makes the left side tend
to zero. This proves $c=\phi G_M(1)$, including the normalization
factor. It uses neither the prime number theorem nor a bound on how
fast the integer limit is attained.

## Change of level

For a candidate $1/2<\Re\rho<1$ choose $1/2<\beta<\Re\rho$ and
$j$ with $1/j<\beta-1/2$. Choose the [avoiding twist](twist.md)
at level $M$ and height $|\Im\rho|$. The input applies to this same
prime. The estimate above implies $E_M(v)\le e^{(\beta-1)v}$
eventually. The [two-ray proof](rays.md) and the residue formula
exclude a zero at $\rho$ for every character modulo $M$.

The character modulo $q$ induces one modulo $M$. Its L-series picks up
only the finite factors $1-\chi(p)p^{-s}$ for $p\mid M$, $p\nmid q$.
They are nonzero for $\Re s>0$. The [line argument](twist.md#the-line-and-the-prime-class)
and Euler products handle $\Re s\ge1$, using the ordinary series for
nonprincipal characters at 1.

Finally, the archived Cauchy values really do give a Dirichlet character.
Periodicity and multiplicativity pass to the limit. A unit and its
inverse have product 1, and every nonunit is covered by the vanishing
law. The spectral argument is $1/2+u-v$. Strict comparisons of Cauchy
names detect strict comparisons of their limits by taking a smaller
positive rational margin. Away from 1 the [Hasse limit](series.md)
is $q(s-1)L(s,\chi)$, with the same zeros as the L-function there.
This proves both clauses of the historical right-half-plane conclusion.
The argument is in prose. The Bend checks cover the paired readings
and their limiting order, with no native construction yet of this
whole family of Cauchy names.
