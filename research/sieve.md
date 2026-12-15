# A bound for the cut links

The [moment calculation](moment.md) uses $J\le 1+h$. Here is the
deduction from individual kernel estimates. It applies to the same
fixing set as the moment calculation. Use $f$ infinite places,
$d$ fixed places, $k$ the weight, $r+1$ frame entries, and write
$$
y=b^{-6kd},\quad t=b^{-6},\quad h=b^{-4},\quad
J=\frac{\text{cut link energy}}{yA\nu^2}.
$$
$A$ is the main energy, $\nu$ the unipotent covolume and $D$ the
Bessel degree. For $d=f$ the set of links used is empty. Take every
kernel reading and price below to be zero. Suppose $d<f$.

## Two transitions

For a finite approximation use the [product system](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/EichlerFlag.lean#L78-L100)
of kernels $J_i$ at the infinite places and a finite set of places $T$.
Write $\ell_{va}$ for the frame scale called frameScaleSq, and set
$$
c_a=\mathrm{vol}(\widehat{\mathcal O})/\prod_v\ell_{va}^2,
\qquad P_i=\prod_{a<i}c_a.
$$
Take a finite set $B$ of $T$-units. Write $[p,u]$ for the tuple
beginning with $p\in B^i$, then $u$, padded with ones, embedded at
the places with the specified scales. Define two readings
$$
H_i=\frac{D}{yP_i}\Re\sum_{p,q\in B^i}J_i([p,1],[q,1]),
\qquad
G_{i+1}(V)=\frac{D}{yP_{i+1}}\Re
  \sum_{u\in V}\sum_{p,q\in B^i}J_{i+1}([p,u],[q,u]).
$$
Use $V=B$ except at the last step where $V=U\subseteq B$ groups
the packets. The [finite bottom bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FiniteSystem.lean#L235-L242)
is $(1+t)y$. The other factors multiply to at most
$(1+b^{-10})^f/D$. Thus $H_0\le(1+t)^2$.
Indeed $f\le b/1000$ and $b\ge1000$ by
[the size bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L41-L55), so the binomial series is
bounded by $1/(1-fb^{-10})\le 1+b^{-9}\le 1+t$.

Use the [head and frequency bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/GlobalSieve.lean#L86-L101).
The squared sum of the nonnegative head weights $\Lambda_i$ is at
most $\Gamma P_i$. Every eligible finite sum of nonzero frequency
weights $\beta$ is at most $\epsilon$. Put $e=D\Gamma\epsilon/y$.

* **Common entry.** $G_{i+1}(V)\le H_i+e$ for $0\le i\le r$.
  Sum the kernel over both heads and vary the shared entry. This
  gives a nonnegative integrable function, lower semicontinuous at the
  sampled units by [positivity and descent](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/EichlerFlag.lean#L116-L147).
  Apply [one-sided Poisson](poisson.md). In the
  [change of variables](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/GlobalSieve.lean#L105-L150) integration
  outside $T$ restricts the dual variables to the allowed lattice.
  The zero frequency integrates the common entry out, giving
  $c_i yP_i H_i/D$. The remaining absolute Fourier sum is at most
  $c_i\epsilon(\sum_p\Lambda_i(p))^2$. Division by $yP_{i+1}/D$
  gives the stated estimate.
* **Unequal entries.** $H_i\le G_i(B)+e$ for $1\le i\le r$.
  Split by equality of the last entries. The diagonal is exactly
  $G_i(B)$. For different units $u,v$ the frequency from
  $(u^{-1}-v^{-1})/g$ is nonzero and integral outside $T$, since
  $g^{-1}$ is integral there. The [off-diagonal estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/GlobalSieve.lean#L151-L165)
  and the singleton frequency bound give $\epsilon\Lambda_i(p)\Lambda_i(q)$
  for each such pair before normalization. Summing gives at most $e$.

There are $N=2r+1$ transitions from $H_0$ to $G_{r+1}(U)$.
The [band and frequency calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/GlobalSieve.lean#L171-L226)
uses [admissibility](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L301-L318) to bound
$N\Gamma\epsilon\le b^{-6kf-10}/D$. Consequently
$Ne\le b^{-6k(f-d)-10}\le t$ in every approximation.

Take the supremum of each reading over the same approximations,
including zero at all stages. These suprema are finite by induction
from the bottom, and the two inequalities survive with a common
price $t/N$ per step. The maxima need never occur at the same packet.
Number the resulting readings backwards with $X_N$ first. We have
$$
X_N\le(1+t)^2,\qquad X_i\le X_{i+1}+p_i,\qquad
\sum_{0\le i<N}p_i\le t .
$$
Unused higher indices may be padded with $X_N$ and price zero.
[The Bend proof](../bend/rh/pivots.bend) allows unequal prices too.
It gives $X_0\le(1+t)^2+t$ for every length.

## Packet normalization

Set $m=r+1$, let $o$ denote the open cell constant, $a$ the number of
Bessel coordinates, $F=\prod_{v,j<m}\ell_{vj}^{k+2(r-j)}$ and
$R=o^{f/2}F/(a\prod_{v,j<m}\ell_{vj})$.
For the approximating amplitudes $z_j$, group by common final entry.
The [packet inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/FiniteSystem.lean#L156-L169) summed over these groups yields
$$
R^2\sum_j|z_j|^2
 \le (1+t)\,\mathrm{packetConst}\;\frac{yP_m}{D}G_m(U).
$$
By the [packet size bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Setup.lean#L316-L318),
$$
\frac{\mathrm{packetConst}\;P_m}{R^2\nu^2 A D}
\le (1+b^{-9})
\frac{o^f F^2 P_m}{a^2\mathrm{vol}(\widehat{\mathcal O})^m R^2}
=1+b^{-9}.
$$
This checks the exponent shift by one in $R$. For any finite support
use the [coset approximation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Filling/Moments.lean#L121-L164). Enlarge the
truncations to contain the final entries, take sufficiently many places,
then a common sufficiently small compact open subgroup for the finitely
many groups. The bound is uniform in these choices. Passing through the
coset and truncation limits preserves it, and taking the supremum of
the finite sums of squares gives $J\le(1+t)^2 X_0$.

Finally
$$
1+h-(1+t)^2((1+t)^2+t)
 = h-19t+(1-t)t(14+t(6+t))\ge 0
$$
since $b^2\ge19$ and $0\le t\le1$.
[The frame proof](../bend/rh/spread.bend) consumes the individual
transitions, the total price bound, the bottom and the packet inequality.
Bend verifies their composition and this last sign calculation. The
kernel construction, Fourier bounds, packet estimates and limits above
remain outside that check.
