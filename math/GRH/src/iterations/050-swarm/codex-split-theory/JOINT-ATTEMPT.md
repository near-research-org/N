# Cubic-square attempt at the detector count

**Outcome:** a finite energy bound using the actual OAI cubic sieve is proved in
Lean. Applying it after square decomposition controls a large-square tail, but
leaves the small-square terms, including the whole unknown term at square index
1. No improved zero-free exponent or mixed-detector power saving is proved.

## Critical mixed moment and the rebalancing cost

At Liu's limiting parameters, the short adverse split is approximately

```text
delta = 0.38858335426603463
kappa = 0.7499140388401979
t     = 1.1242271467860845
r     = 0.7156336197825103
m     = 0.4085935270035742
z_I   = (1-r)/2 = 0.14218319010874486
```

For normalized detectors and the selected-prime inverse amplifier Q_I, a new
bound of the following form would improve the inverse counting branch:

\[
\sum_{u\in\mathcal B}|M_r(\psi_u)S_m(\psi_u)Q_I(\psi_u)|^2
 \ll U^{1+\delta m-\eta+\varepsilon}.
\]

This must hold uniformly near the adverse split, with the original character,
zero-extension, support, coefficient, smooth-weight and height hypotheses.
The exponent without the saving is 1.1587726432544385. The existing bound uses
the pointwise cap on S_m times the inverse second moment.

A raw saving eta does NOT become the same saving in the final count: optimizing
r again retains the factor

\[
\frac{2-c/2}{5/2-c/2}=0.7567507279606728,\qquad c=2/(3\kappa).
\]

Rebalancing the short and long branches in t retains another factor
0.7515457064278309. The combined first-order factor is 0.5687327604349791.
The exact scalar calibration supplied by the count audit for a relative
loss improvement rho is eta = rho*delta*(1-x)/2. At x=1/2 and rho=1/100 this is
eta = delta/400 = 0.000971458385665087.

An unselected joint-moment target, at the fixed short split, is

\[
\sum_{u\in\mathcal B}|M_rS_m|^2
 \ll U^{2/3+\delta t-\eta+\varepsilon}
 = U^{1.1035226223217371-\eta+\varepsilon}.
\]

A bound stated only at one exact r is insufficient for the uniform class count.

## What square folding really supplies

For a fixed completely multiplicative ideal character presentation, including
its zero extension, write

\[
\Lambda_X(\psi)=X^{-1/2}\sum_a\lambda(a)\psi(a)W(Na/X).
\]

The square-convolution identity gives exactly

\[
M_X(\psi)=\sum_b\frac{\mu(b)\psi(b)^2}{Nb}\,
 \Lambda_{X/(Nb)^2}(\psi).
\]

The variable part of psi squared is cubic when psi is the sextic detector.
For complete Dirichlet series, the other folding identity gives
Lambda(s,psi)*L(s,psi)=L(2s,psi squared), whose right-hand Euler product is
absolutely convergent at the critical real part (1+delta)/2 > 1/2.
These are classical convolution identities, not a new moment estimate.

The obstruction to directly applying a cubic sieve to the square index is that
Lambda at the rescaled length also depends on the outer character u. The
coefficient sequence in the actual sieve theorem must be independent of u.
Allowing arbitrary row-dependent coefficients would make that inequality false:
choosing coefficients to conjugate each character row aligns all its terms.

## Proved finite cubic energy estimate

`CubicTail.lean`, theorem `DetectorCubicTail.cubic_tail_energy`, uses
`OAI.SevenEighths.CubicSieve.ideal_initial_cubic_sieve` directly. Let A be a finite
set, F a set of good squarefree ideals of norms at most B, and R outer Eisenstein
elements of norm at most U. For arbitrary fixed coefficients w(a,b) and phases
v(u,a) with absolute value at most 1, it proves

\[
\sum_{u\in R}\left|\sum_{a\in A}v(u,a)
       \sum_{b\in F}w(a,b)\chi_b(u)^2\right|^2
\le |A|\,C(U+B^2)\sum_{a\in A,b\in F}|w(a,b)|^2.
\]

C is OAI's actual fixed `initialSieveConstant`. The Lean statement retains all
squarefreeness, nonzero-ideal, good-prime and outer-range hypotheses. There are
no assumed analytic moment bounds. The dependence of w on a and b is allowed;
dependence on u is not. `#print axioms` reports only propext, Classical.choice,
and Quot.sound.

## What this estimate does and does not save

Here is the exponent calculation, separately from the finite Lean theorem.
For a square-index block Nb about B=U^beta, the remaining lambda index has
length A about X/B^2, where X=U^r. With bounded fixed smooth weights, ideal counts
of order their norm length, and the normalization X^(-1/2), the proved estimate
has size

\[
\sum_u |M_{X,B}(\psi_u)|^2
 \ll \frac{X}{B^3}(U+B^2).
\]

Since B is at most sqrt(X) and r<1, this is at most
U^(1+r-3*beta+epsilon). Multiplying by the zero-class pointwise bounds for S_m
and Q_I gives exponent

\[
1+r-3\beta+\delta m+\delta z_I+\varepsilon.
\]

Thus it reaches the desired selected mixed-moment exponent only for
beta > (r+delta*z_I+eta)/3, approximately **0.257285** for eta=delta/400.
This controls a tail; it says nothing comparably strong for 0 <= beta <= 0.257285.
In particular, b=1 has coefficient 1 and contributes Lambda_X(psi)*S_Y(psi).
No cubic oscillation exists in that square-index term.

The asymptotic substitutions, fixed smooth-weight bounds, dyadic summation and
uniform treatment of the varying norm-twist heights have NOT been formalized
here. The finite energy theorem is the proved result. Standard maximal/Mellin
arguments may handle heights with the allowed polynomial height losses; they
do not repair the small-square obstruction.

## Where a further attempt must work

Cauchy in the lambda index was the expensive step: it introduced |A| and removed
all correlation between that index and the cubic square index. Retaining the
mixed character kernel, rather than applying the cubic sieve to one index at a
time, is the next concrete candidate. With the unweighted detector also opened,
this is the Gram kernel of the products a*b^2*c against a'*b'^2*c'. A saving must
control its off-diagonal terms with the moving dyadic cutoffs.

A second attempt was to keep the square-index cancellation exact instead of
using Cauchy. Write the lambda index as a=r*v^2 with r squarefree. Its direction
is lambda(r), and its character is psi(r)*psi(v)^2. Grouping b*v=d in the
square convolution produces the coefficient sum over b dividing d of mu(b).
Every d>1 then vanishes, leaving exactly the original squarefree Möbius
polynomial. This exact regrouping is valid with W(N(r*d^2)/X); it preserves the
cutoff but introduces no new bound. Full square cancellation returns the
original detector, while estimating square terms separately loses cancellation.

Full mu*1 cancellation is already used in Liu's zero-detection construction.
For one dyadic product its coefficient is a restricted divisor sum, and it can
be -1 on products of two primes in separated blocks. Consequently the full
convolution identity does not provide a power saving in the coefficient energy.
The diagonal scale does not rule out the desired mixed estimate, but neither
does it prove it.

Sources: [Liu, sections 5, 29 and 34.1](https://arxiv.org/html/2610.12234v2);
local OAI `NumberTheory/DirichletL/CubicSieve/Initial.lean` (theorem
`ideal_initial_cubic_sieve`) and `CubicSieve/Norm.lean`
(`idealSymbol_eq_idealSexticRow_sq`).
