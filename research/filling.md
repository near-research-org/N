# Bounding the number of translates

This supplies a short real-arithmetic argument for the implication
`Spread → FewTranslates` in `3bf9ddd:nc/nt/grh/translate_span.n`.
It assumes the stated spread property. Showing it for the actual
Poincaré maps is a separate part of the replication.

Let the target dimension be $D>0$, each translate have $V>0$ columns,
and let $x>0$ be the limit of the inverse tolerance. With $x\le4$ the
empty family suffices. Otherwise, after each step take a basis of the
columns selected so far, of rank $f$. Use it as the input matrix $F$
of Spread. Its nonzero minor gives the required witness. The resulting
translate increases rank by at least $e$, where

$$
DVx\le(fV+2De)x+2DV.
$$

Set $q=V/(2D)$ and let $r=D-f$ be the missing rank. After adjoining
that translate the next missing rank satisfies
$$
r'-2D/x\le(1-q)(r-2D/x).
$$

The first step gives $D\ge e\ge V(1/2-1/x)>V/4$ and hence $V<4D$.
If $q\ge1$, the first step already gives $r'\le2D/x$.
Otherwise iterate until $r\le4D/x$. After at most
$N=\lceil\log((x-2)/2)/q\rceil$ steps the excess over $2D/x$ is at most
$(D-2D/x)e^{-qN}\le2D/x$. Counting every repeated translate still costs

$$
NV\le2D\log((x-2)/2)+V<5D\log(1+x),
$$

since $3\log(1+x)>4$. This last inequality also pays for one step when
$q\ge1$. The basis at the final step supplies a rank minor among the chosen
columns. The proof uses classical finite-dimensional rank at the limiting
complex matrix. The archived tolerant comparisons agree with these real
inequalities by convergence. In particular $x_i/(x_i+2)$ stays uniformly
below 1 eventually, so the geometric tail in [the log calculation](series.md)
applies to the varying inputs as well.
