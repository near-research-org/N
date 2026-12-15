# Why the sampled function is the regularized L-series

This argument addresses the three comparison questions of
`3bf9ddd:nc/nt/grh/series_comparison.n` in ordinary analysis. It also
explains the exact finite specializations in [Bend](../bend/math/hasse.bend).
The argument here is mathematical prose. The kernel checks the listed
finite specializations separately.

Fix a period $q\ge1$ and a character $c$. Write
$\Delta f(k)=f(k)-f(k+1)$. For each residue $1\le a\le q$, the archived
construction takes the limit of

$$
H_{a,N}(s)=\sum_{j=0}^{N-1}\frac{\Delta^j[(a+qk)^{1-s}]_{k=0}}{j+1}.
$$

**The inner limit.** In `dirichlet_series.n`, the input $m$ to
`logNatApprox` denotes the integer $m+1$. With $r=m/(m+2)$ it computes
$2\sum_{j<I}r^{2j+1}/(2j+1)$. Its tail lies between zero and
$2r^{2I+1}/((2I+1)(1-r^2))$ by geometric summation. Integration of
$2/(1-r^2)$ identifies its limit as $\log(m+1)$. Finite sums therefore
also give the product-log identity in `scale_log.n` including the empty
product. The [Bend proof](logarithms.md) uses a different sequence with
the same limit and gives explicit thresholds. On bounded complex inputs
$|z|\le R$ the exponential truncation
has error at most $e^R R^{I+1}/(I+1)!$. For fixed outer truncations these
facts and continuity of finite arithmetic give the displayed samples as
the inner index tends to infinity. No interchange of truncation indices is
needed.

**Locally uniform convergence.** First take $\Re s>1$. The gamma integral
turns the numerator of row $j$ into

$$
\frac1{\Gamma(s-1)}\int_0^\infty t^{s-2}e^{-at}(1-e^{-qt})^j\,dt .
$$

For this fixed $j$ both sides are holomorphic on $\Re s>1-j$, so the
formula holds there by continuation. On a compact box with real parts
between $-R$ and $R$, begin the tail at an integer $J>R+1$.
Set $z=1-e^{-qt}$. For $t\le1$ the sum of $z^j/(j+1)$ over $j\ge J$
is bounded by $(qt)^J e^q$. For $t\ge1$ the full sum is
$-\log(1-z)/z=qt/z\le qt/(1-e^{-q})$. The respective integrable
majorants are constant multiples of $t^{J-R-2}$ and $t^{R-1}e^{-at}$,
since $1/\Gamma(s-1)$ is bounded on the box. Dominated convergence makes
the absolute tail uniformly small. This gives a single threshold for
both outer indices on that box. Choose a strict margin below the requested
tolerance before taking the inner limit at any fixed pair of indices.

**Identification.** Summing the same geometric integral for $\Re s>1$
gives $q(s-1)\sum_{k\ge0}(a+qk)^{-s}$, by expanding $1/(1-e^{-qt})$.
Summing over $a$ with weights $c(a)$ gives $q(s-1)L(s,c)$ there. The
locally uniform limit is entire and supplies its continuation. For $q=1$
this identifies the sampled function with $(s-1)\zeta(s)$.

**At one.** For a nonprincipal character the sum over a period vanishes
by multiplying the residues by a unit on which the character differs
from one. Partial sums are bounded, so summation by parts gives locally
uniform convergence of the ordinary series in $\Re s>0$. Thus the
regularized function vanishes at 1 with derivative $qL(1,c)$. By local
uniform convergence the derivatives of the outer approximations converge
there. Differentiating each finite row replaces the power by
$-\log(a+qk)$, exactly the archived derivative sample. This proves the
comparison at one without reading a forced regularized zero as an L-zero.
