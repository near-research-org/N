# Logarithms from repeated multiplication

The archived [scale calculation](https://github.com/near-research-org/N/blob/3bf9dddcb54cda4f96834696a4157eb144c69dbd/nc/nt/grh/scale_log.n)
left the product law for prime logarithms as a conjecture. The Bend
library proves the law for a new sequence of rational readings. For
every positive integer the readings are Cauchy with an explicit
threshold. For any finite product the difference between its reading
and the sum of the factor readings tends to zero. Both statements
quantify over arbitrary accuracy. The identification with the usual
natural logarithm and with the archived series is in prose below.

## What the engine reads

At index $i$ let $m=i+1$, $S=2^i$ and $u_i$ be the existing fixed-point
[reading for $\log 2$](../bend/math/log.bend). Read the leading bit
position $e_m(x)$ of $x^m$, counting from zero. Return
$$
                 \ell_i(x)=\frac{u_i e_m(x)}{S m}.
$$
[The word implementation](../bend/math/word_log.bend) accepts the bits
of $x-1$, including leading zeros. It computes the power, multiplies
the two readings and constructs the denominator in binary. For a
positive ratio $x/y$ it returns both numerators over one denominator.
Bend checks equality with the integer formulas for every input word.

[The exponent proof](../bend/math/power_log.bend) gives
$2^{e_m(x)}\le x^m<2^{e_m(x)+1}$. Raising the two bounds at
denominators $m,n$ to the powers $n,m$ respectively puts both on
$x^{mn}$. It follows that $n e_m(x)\le m(e_n(x)+1)$ and conversely
with the indices swapped. In particular the intervals for $e_m(x)/m$
and $e_n(x)/n$, of lengths $1/m$ and $1/n$, always overlap.

## Controlling the common multiplier

The [integer polynomial proof](../bend/math/log_proof.bend) describes
the existing Horner evaluations exactly. At ratio $1/3$ each step adds
$\lfloor S/(2j+1)\rfloor$ and $\lfloor h/9\rfloor$. It starts from zero
and runs $1+\lfloor i/3\rfloor$ terms. The final result is
$\lfloor 2h_0/3\rfloor$. [Each intermediate value](../bend/math/log_two.bend)
satisfies $2h\le3S$, so $0\le u_i\le S$.

[The comparison proof](../bend/math/log_two_compare.bend) bounds the
output at any other index $q$, with $T=2^q$, by
$$
                    S u_q \le (u_i+5)T .
$$
For a first evaluation with $n$ terms left, pick any $d$ with
$S\le d\,9^n$. The induction bounds the second Horner value divided
by $T$ by the first divided by $S$ plus $(3+2d)/S$. One step uses
$9d$ in the tail, divides that error by nine, and pays at most two
units for flooring. The constant $3$ absorbs the two floors and the
remaining third of a unit. At the initial depth $d=1$ works because
[every three bits](../bend/math/log_depth.bend) multiply the scale
by eight and add a term. The last floor keeps the five-unit allowance.

Write $C_x=1+5(2+e_1(x))$. Since $m\le S$ and
$e_m(x)+1\le S(2+e_1(x))$, multiplying the two upper bounds gives
$$
       \ell_q(x)\le\ell_i(x)+C_x/(i+1).
$$
[The Cauchy proof](../bend/math/log_cauchy.bend) clears denominators
and uses this inequality in both directions. For accuracy $1/(k+1)$
it suffices to take both indices at least $(k+1)C_x$.

## The product law

Let $x=\prod_j b_j^{n_j}$, where $b_j\ge2$, and $c=\sum_j n_j$.
[Multiplying the intervals](../bend/math/product_log.bend) bounds the
leading bit of the product between $\sum n_j e_m(b_j)$ and
$\sum n_j e_m(b_j)+c$. The empty product has the exact interval $[1,1]$
before taking exponents. With $u_i\le S$ this proves
$$
    0 \le \ell_i(x)-\sum_j n_j\ell_i(b_j) \le c/(i+1).
$$
Consequently the archived tolerance of $1/(k+1)$ holds from index
$(k+1)c$ onward. The proof allows repeated factors and any integer
bases at least two. To interpret the multiplicities as actual local
orders use the separate [cofactor test](../bend/math/profile.bend).

For a fraction $x/y$, [the signed proof](../bend/math/log_formula.bend)
uses the orders read by binary division on each side. For complete
factorizations with multiplicities totaling $c_x,c_y$, the difference
between the direct signed reading and the signed sum of local orders
times the prime readings lies in
$$
             [-c_y/(i+1),\ c_x/(i+1)] .
$$
The start $(k+1)(c_x+c_y)$ covers both directions, even when $x$ and
$y$ have common factors. No arbitrary input weights survive in these
sums. A prime list or a factorization of the given integers must still
be supplied.

## Paying for a norm

[The height proof](../bend/rh/log_price.bend) needs an **upper** bound
on the signed sum of local orders. It can therefore use the direct
logarithm of the norm plus $c_y/(i+1)$. The denominator alone pays
the rounding allowance. Multiplicity scales both terms. This gives a
finite comparison that can be passed directly to the [selector](../bend/rh/log_example.bend).

At index 3 the unit is $1/32$. The measured weights for 2 and 3 are
20 and 30 units respectively. The numerator of the direct reading of
54 is 115, while the factor reading is $20+3\cdot30=110$.
The direct reading of $1/54$ would give $-115$, too small to bound
$-110$ from above. The four factors allow $4\cdot8=32$ units per copy.

| Norm | Copies | Direct signed units per copy | Local units per copy | Upper bound for all copies |
| --- | ---: | ---: | ---: | ---: |
| $243/16$ | 1 | 75 | 70 | 107 |
| $1/54$ | 2 | −115 | −110 | −166 |
| $64/3$ | 1 | 90 | 90 | 98 |

Bend checks the three prices, the mixed pairings with these same
weights, and the bound for the two-axis selector. The second budget
holds at equality since $366-166=200$. Increasing 366 by one fails
the budget test. This is a rounding allowance for arithmetic on the
samples. It does not cover errors in an independent geometric estimate.

## Identification with real logs

For the ordinary real interpretation, the power bounds imply that
$e_m(x)/m$ tends to $\log_2 x$. At ratio $1/3$ the odd series is the
integral of $2/(1-t^2)$ from 0 to $1/3$, equal to $\log 2$. The tail
tends to zero. In the Horner calculation the total rounding error
before the last floor is bounded by $2\sum_{j\ge0}9^{-j}$ integer
units. After division by $S$ the error vanishes. Thus $\ell_i(x)$
tends to $\log x$ and agrees in the limit with the
[archived series](series.md). This last identification is a written
argument. The finite certificate does not yet construct the required
embeddings or bound their sizes uniformly in the RH parameters.
