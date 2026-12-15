# Carrying a selected family into the prime bound

[The Bend proof](../bend/rh/endgame.bend) takes the state returned by
[the block selector](../bend/volume/selection.bend) into the height
comparison. The two scale tests and the two height inequalities below
give a conditional improvement to the remainder estimate,
$$
                    R\le16L,\qquad L=B\log b .
$$
The proof uses the counting argument in `3bf9ddd:nc/nt/grh/translate_span.n`,
the cancellation in `3bf9ddd:nc/nt/grh/star.n` and the same volume in both
directions as in `6305be4:math/rh/grh/Scales.lean`.
The theorem in Bend is an implication on integer readings. The argument
for applying it to real data and the asymptotic estimates are below.

## What the selector supplies

Let $P/E>0$ be the rational inverse tolerance. Write
$k=\lfloor\log_2(1+P/E)\rfloor$, $D$ for the row dimension, $v$ for
the width of a block and $t$ for the number of blocks chosen. The cost
in columns is $z=tv$. At the stopping point with scaled deficit $r$,
`tight` returns the state, the batch check and the two bounds
$$
                r\le4DE,\qquad z\le D\,2(k+1).
$$
The second bound was already proved in [the last step of the selection](filling.md).
It is now retained before rounding the column count up to batches.
For a result saved with just the batch check,
[the alternative entry point](../bend/rh/batch_ceiling.bend) uses
$z\le3Dj$, $2^j E\le P+E<2^{k+1}E$ to obtain $z\le D\,3k$.
Both variants allow $t=0$.

Write $m_0$ for the column bound per dimension, either $2(k+1)$
or $3k$. A function `Finish` takes that actual terminal state and
provides the row data at its $t,r$. It must give $n$ selected independent
rows and $s$ missing directions, with
$$
           n+s=D,\quad sP\le r,\quad \delta\le zB .
$$
The selected span may grow when passing from ramified images to the
full short columns. The [inclusion](filling.md#returning-to-the-real-tolerance)
and [local index bound](short.md#one-normalization-for-size-and-index)
explain these inputs. The two heights must refer to this same $n,s,\delta$.

## The two costs and the common volume

Use the [shifted data](riemann.md) at a single scale. Put
$h=H-R+L$, take $K\ge0$ with $g=h+K\ge0$, and let $e_0$ be an upper
bound on the extra cost per completion row. Set $x_0=K+e_0$.
For the signed [logarithmic volume reading](heights.md) $Z$ put
$Y=Z+DK$. Its two bounds are
$$
 Y\le ng+s x_0+2\delta,\qquad D(g+R)\le Y+3DL .
$$
Indeed the forward direction uses $Z\le nh+s e_0+2\delta$ and
$n+s=D$. The reverse direction uses $Z\ge D(H-2L)$.
Adding $DK$ on both sides lets the proof compare $ng$ with $Dg$
even if the original height $h$ is negative.

For natural rates $q,c$ suppose
$$
                  4E x_0\le qLP,\qquad m_0B\le cL .
$$
[The cost proof](../bend/rh/selection_cost.bend) multiplies $sP\le4DE$
by $x_0$ and cancels $P>0$. Thus $s x_0\le DqL$.
Also $\delta\le zB\le DcL$.
[The return](../bend/rh/return.bend) cancels the signed $Y$, then the
same $Dg$ and finally $D>0$, giving
$$
                     R\le(3+q+2c)L .
$$
For a shift $S\le U$, a positive width $w$ and prime error $A$ with
$R=w(A-S)$, [the window calculation](../bend/rh/prime_window.bend)
proves $A\le T$ whenever $(3+q+2c)L+wU\le wT$.
Each of $Y,R,S,A$ is stored as a difference of two natural numbers.
No subtraction of unequal readings is truncated.

## Why the rates 1 and 6 suffice eventually

Write $\ell=\log b=x^\epsilon$. Use the [original scale choices](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L95-L135)
and take $\ell\ge42$. Choose the [rational inverse tolerance](filling.md#returning-to-the-real-tolerance)
so close to $b^2$ from below that the integer stopping threshold is
unchanged and $P/E\ge b^2/2$.

* With $K=b^2x^{99}$ and [completion cost](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L39-L58)
  $e_0\le b^3/4$, one has $4E x_0/P\le8x^{99}+2b\le L$ eventually.
  Here $L\ge xb\ell^4$ and $b=\exp(x^\epsilon)$ outgrows every fixed
  power of $x$.
* Put $u=\lfloor\ell\rfloor$. The integral
  $\log 2=2\int_0^{1/3}(1-t^2)^{-1}\,dt$ gives
  $\log 2\ge2(1/3+1/81)=56/81$ by integrating $1+t^2$.
  Hence $3u\log 2\ge(56/27)(\ell-1)>2\ell+1>\log(1+b^2)$.
  [The scale proof](../bend/rh/scale.bend) uses the strict test
  $1+P/E<2^{3u}$ together with $uB\le L$ to obtain $k+1\le3u$
  and $2(k+1)B\le6L$. At equality in the power test the conclusion
  about $k+1$ need not hold.

Thus $q=1,c=6$ give $16L$. Keeping just the rounded proof and using
$q=2,c=15$ recovers $35L$. With the same [choice of window](analytic.md)
and $w=maJ$, $B=T_{\rm top}\varphi(M)a\ell^3$,
$T_{\rm top}\le J\ell$ and $m\ge\sqrt{x}$, the tighter bound gives
$$
 R_M(x)\le 16L/w+e^{-t_{\rm window}}
 \le 16\varphi(M)x^{5\epsilon-1/2}+e^{-t_{\rm window}}
 \le x^{6\epsilon-1/2}
$$
eventually for fixed $\epsilon>0$. Here $t_{\rm window}=10^6\log x$.
This suffices for the [one-sided reduction](riemann.md#from-the-bound-to-zeros)
under the same external analytic and geometric inputs.

## Scope of verification

The integer proof also applies to rational scalar readings after
clearing one common denominator. For the real implication, keep the
discrete data fixed, including $D,n,s,P,E,t,v,w,q,c$ and $u$. All
remaining comparisons are linear in the scalar readings, with rational
coefficients. If a real counterexample existed, take the equalities and
the inequalities tight there as equations. Gaussian elimination over
the rationals expresses their solutions in rational affine coordinates.
Approximating the free coordinates by rationals preserves all strict
inequalities, including the failed conclusion. This would give a
rational counterexample. This extension is a written argument.

[The checks](../bend/rh/selected.bend) follow the two-axis history through
selection and the signed window. They derive the heights from
[two illustrative places](heights.md#from-individual-places-to-the-selected-family)
and use an illustrative window. Separate tests saturate the scalar
bounds at 35 and 16. These
are tests of the inequalities after selection. They make no claim that
a geometric family attains those extremes. Establishing the local and
height estimates for every required family remains open inside N.
