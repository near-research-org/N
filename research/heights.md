# Reading all heights on one set of places

The cancellation in `3bf9ddd:nc/nt/grh/integral_forms_long.n` starts
with a nonnegative product-formula bound. The [Bend calculation](../bend/rh/check.bend)
instead uses three separate readings. Here is why they can all be
taken at once. The field and determinant arguments are in prose.

## A common additive reading

Take finitely many nonvanishing families $y$ indexed by a prime $p$
and a field isomorphism $j:\mathbb C\to\overline{\mathbb Q}_p$.
For each use a [height bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/Heights.lean#L17-L23)
with auxiliary $H\ne0$, archimedean budget $a$ and local budgets $e_p$.
All complex conjugates under **field automorphisms** of $H$ have
modulus at most $e^a$, and $|j(H y_{p,j})|_p\le\exp(e_p)$. For
all sufficiently large cutoffs $P$, $a+\sum_{p<P}e_p\le c_y$.

Each $H$ is algebraic. If transcendental, put it in a transcendence
basis over $\mathbb Q$. Scaling that basis element by any positive
integer extends to a field automorphism of the algebraic closure,
contradicting the uniform bound. Choose one number field $K$ containing
the finitely many $H$. At each prime extend all $[K:\mathbb Q]$ embeddings
of $K$ in $\overline{\mathbb Q}_p$ to isomorphisms $j$ as above, using
transcendence bases. The two algebraically closed fields have the same
uncountable cardinality and hence the same transcendence degree over a
number field. Fix a single cutoff beyond all budget thresholds and all
prime divisors of the numerators and denominators of the nonzero rational
norms $N_{K/\mathbb Q}(H)$.

Use the signed reading
$$
Z(y)=\sum_{p<P}\frac{1}{[K:\mathbb Q]}
            \sum_{j}\log|j(y_{p,j})|_p .
$$
The corresponding sum on $H$ alone is
$-\log|N_{K/\mathbb Q}(H)|/[K:\mathbb Q]\ge-a$ by prime factorization
and the archimedean bounds. Thus $Z(y)\le c_y$. Pointwise multiplication
adds these readings **exactly**, even across different height witnesses.
Only finitely many families at a single fixed scale enter this argument.
A different scale can use a different cutoff.

## Forward and reverse

Write $Y=\mathfrak z(\theta)/\mathfrak z(1)$ for the squared-volume ratio.
Use the [row factorization](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Rows/RowVolume.lean#L33-L39)
for the very same twist in both directions. Put
$$
U=\sum_{j=1}^m Z(\lambda_j(1)/\lambda_j(\theta)),\qquad
C_0=\tfrac12 Z(|c(1)/c(\theta)|^2).
$$
Then $Z(Y)=-U-DC_0$. This is the substitution in `reverse()`.
The [individual lift and normalization bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L19-L32)
supply $U\le D(L-H)$ and $C_0\le L$ by summing the $m$ stage costs
and halving the bound on the squared constant, respectively.

For the forward direction, complete the selected independent rows to a
basis with $s=D-n$ extra rows. Let $H_0$ be the determinant of the
untwisted Gram matrix in that basis. Injectivity gives $H_0\ne0$.
The corresponding twisted determinant is $H_0Y$ by the determinant change
of basis formula. Suppose the complex conjugate bounds on $H_0$ have
log budget $V+s a_0$, and use the local recombination hypotheses of
[one_determinant](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Heights/OneDeterminant.lean#L123-L149).

In detail, choose one change matrix at $j$ and one at $j$ composed
with complex conjugation. Their mixed Gram matrix has integral entries
at $j$ by the local pairing property. Its determinant has local norm
at most one. The two change determinants together contribute norm at
least $\exp(-2e_p)|j(|\gamma|^2)|_p^s$. Dividing gives a local bound
$\exp(2e_p)$ on $H_0Y |\gamma|^{2s}$. The index bound sums these
$e_p$ to at most $\delta$. Applying the common reading and adding the
bound $g$ on the inverse squared scalar gives
$$
 Z(Y)\le V+2\delta+s(a_0+g).
$$
This is the `Determinant` input. The [crude completion estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/LongForms.lean#L39-L58)
allows a nonnegative cost $e\le b^3/4$ per added row. With $s\le4D/b^2$,
Bend's `complete_rows` pays at most $Db$ for completion. Finally
`settle` cancels $U$ and $DC_0$ and obtains
$V+2\delta+Db+D(2L-H)\ge0$.

The calculation requires the fit twists, local integral lattices,
bounded completion, actual factorization and individual lift estimates.
The general product formula alone cannot supply them.

## From individual places to the selected family

[The Bend proof](../bend/rh/places.bend) now performs the finite sum
on the way to the [selected family bound](endgame.md). Choose the
cutoff and the embeddings once as above. Each row of the table denotes
a place with its weight already applied. For a prime with several
embeddings, divide both its log readings and its index allowance by
the field degree before entering one row per embedding.

Write $Z_i$ for the contribution of place $i$ to $Z$. Choose any
$\kappa_i$ summing to $DK$. In the notation of the selected family,
$g=h+K$ and $x_0=K+e_0$, with $e_0$ covering the combined completion
and inverse scalar cost. Enter the following columns.

| Column | Signed reading |
| --- | --- |
| $V_i$ | Lift contribution $U_i-\kappa_i$ |
| $W_i$ | Normalization contribution $D C_{0,i}$ |
| $J_i$ | Auxiliary determinant $Z_i(H_0\lvert\gamma\rvert^{2s})-\kappa_i$ |
| $e_i$ | Nonnegative local index allowance |

The row factorization gives the shifted volume contribution
$Y_i=-V_i-W_i$. This is how the code computes it. The determinant
test requires $Y_i+J_i\le 2e_i$ separately at each place. The two
shifts cancel in this test. Write $Y,V,W,J$ for the column sums and
$\delta=\sum_i e_i$. The other three inputs are
$$
  -J\le ng+s x_0,\qquad V+D(g+R)\le 2DL,\qquad W\le DL .
$$
The first comes from the bound on $H_0$, the inverse scalar and
$n+s=D$. The second is $U\le D(L-H)$ after substituting
$g=H-R+L+K$. The third is the normalization bound. Summing the
local tests and using the first input gives $Y\le ng+s x_0+2\delta$.
Adding the last two gives $D(g+R)\le Y+3DL$. The proof constructs
both inequalities with the same signed $Y$ and uses the same
$\delta$ for the column count test.

In [the two-axis example](../bend/rh/selected.bend) the synthetic
triples $(V_i,W_i,J_i)$ are $(-16,1,-13)$ and $(2,3,7)$. Thus
$Y_1=15$ and $Y_2=-5$. Each place requires an allowance of one.
Moving the first allowance to the second leaves the sum unchanged
and makes the first test read $2\le0$. The proof of impossibility
in the example eliminates that case. These readings test the
implication. Obtaining them from actual number fields, lifts,
changes of basis and determinants remains outside this Bend proof.
