# FTN exploration: translated correlations, prime-toggle geometry, and feedback

Status: partial research, not an RH proof. No change to FTN, no proposed new axiom,
and no `proof_claim.json`. The most developed mechanism is an exact translated
correlation calculation. Its useful conclusion is both positive and limiting:
finite-prime FTN has an elementary square-root **ensemble variance limit**, but
that limit does not select the actual arithmetic initial window.

## Context and source assumptions

Only this working directory was accessed for source material. Initially it contained
`AGENTS.md`; the FTN.lean, RH.lean and AUDIT.md texts in the prompt were supplied
references. I use the supplied identification `spin(n)=mu(n)` for positive integers,
and its exact ordinary-prime births. I did not independently compile or audit those
Lean references, inspect the larger repository, or verify literature or novelty.
No network, installed dependencies, external model calls, or child agents were used.
All computations below use Python's standard library and are deterministic.

The following paper arguments concern the actual coefficient 2, not interpolation
from trace one. General finite prime sets are auxiliary ensembles; where they do
not represent the born-by-tick execution this is explicitly stated. Classical
elementary facts used below are divergence of the sum of prime reciprocals and
the Euler product for zeta(2). The latter is only needed to name a limiting constant;
neither fact is an RH premise.

## Three different mechanisms considered

1. **Arithmetic translation ensemble.** Translate a finite-prime FTN window over
   a complete CRT period, compute all pair correlations, and ask what additional
   arithmetic statement could control the distinguished start at zero. This was
   chosen for the main calculation because its average can be computed exactly
   without assuming any Mobius correlation conjecture.
2. **Sign-reversing combinatorial pairing.** View squarefree integers as faces of
   a complex of prime subsets with product at most N. Try to cancel opposite signs
   by toggling one prime. A small matching experiment exposes a general leaf
   obstruction, rather than merely an unsuccessful numerical fit.
3. **Delayed feedback between force and prime-power births.** Use a logarithmic
   convolution identity to express the force through its smaller-scale values
   and Lambda. This is a different, analytic energy target; it was derived on
   paper but not numerically tested here.

## 1. Exact translated-window mechanism

Let S be a finite set of ordinary primes and write

\[
 a_p(n)=1-2[p\mid n]+[p^2\mid n],\qquad
 f_S(n)=\prod_{p\in S}a_p(n),\qquad Q_S=\prod_{p\in S}p^2.
\]

These are exactly the FTN local arrows and class arrow, periodically extended to
integer arguments. Let t be uniform modulo Q_S, and set

\[
 B_{S,H}(t)=\sum_{n=1}^H f_S(t+n),\qquad
 m_S=\prod_{p\in S}(1-1/p)^2.
\]

This is a finite averaging device, not a randomness postulate for FTN. CRT gives
independent residues at the different primes, hence E B = H m_S.

### Local correlation identity, with proof

For every integer displacement h,

\[
 c_p(h)=\mathbb E_{r\bmod p^2}a_p(r)a_p(r+h)
 =1-\frac4p+\frac2{p^2}
  +\left(\frac4p-\frac4{p^2}\right)[p\mid h]
  +\frac1{p^2}[p^2\mid h]. \tag{1}
\]

To verify it, write A(r)=[p|r], D(r)=[p^2|r]. Expand
(1-2A(r)+D(r))(1-2A(r+h)+D(r+h)). The single means are
1/p and 1/p^2. The AA mean is [p|h]/p, each of the two AD means is
[p|h]/p^2, and the DD mean is [p^2|h]/p^2. Substitution gives (1).
In particular c_p(0)=1-1/p^2, while some off-diagonal local correlations are
negative: c_2(h)=-1/2 for odd h, and c_3(h)=-1/9 when 3 does not divide h.
Consequently, taking absolute values early discards real cancellation.

By CRT, C_S(h)=E f_S(t)f_S(t+h)=product of c_p(h). Therefore

\[
 V_S(H):=\operatorname{Var}(B_{S,H})
 =H C_S(0)+2\sum_{h=1}^{H-1}(H-h)C_S(h)-H^2m_S^2. \tag{2}
\]

This is an exact finite formula for a second moment of the +/-/zero rule.
Its nonnegativity follows from its variance interpretation, even though the
correlation summands need not be nonnegative.

### A square-root ensemble theorem and its quantifiers

Let S_y contain all primes at most y. For each **fixed H**,

\[
 \lim_{y\to\infty} V_{S_y}(H)=\kappa H,
 \qquad \kappa=\prod_p(1-p^{-2})=6/\pi^2. \tag{3}
\]

Proof: C_{S_y}(0) tends to kappa. For fixed nonzero h, all sufficiently large
primes do not divide h, so their factors are 1-4/p+2/p^2. Their product tends
to zero by divergence of sum_p 1/p. Also m_{S_y} tends to zero. Equation (2)
has only H-1 off-diagonal terms, so their limits can be taken term by term.
This proves (3). No interchange involving a growing H has been made.

Meanwhile B_{S_y,H}(0)=M(H) as soon as y>=H. The initial block has frozen while
its ambient mean and variance continue changing. Thus (3) is not an estimate
for M(H). Chebyshev's inequality controls the proportion of exceptional offsets,
not the exceptional status of t=0 modulo an enormous Q_S.

### Explicit obstruction to a generic transfer principle

Take instead S consisting only of primes greater than H. Every arrow on
1,...,H is +1, so B_{S,H}(0)=H exactly. Let S exhaust the primes above H.
The same argument proves

\[
 m_S\to0,\qquad V_S(H)\to\kappa_H H,
 \quad \kappa_H=\prod_{p>H}(1-p^{-2})>0.
\]

The distinguished block can therefore be linear while ensemble variance is
of order H. In particular no estimate
|B(0)-Hm| <= C_epsilon H^epsilon sqrt(V), uniform over arbitrary finite prime
sets and H, can hold for epsilon<1/2: take H large and then a sufficiently long
finite tail of primes. This is a counterexample to that **auxiliary transfer
principle**, not to actual FTN, whose births include the smaller primes.

The retained idea is that a useful proof must exploit the initial-segment prime
support or the birth chronology when selecting the origin. CRT decorrelation
alone cannot do that. The limits H->infinity and y->infinity encode different
questions and must not be silently exchanged.

### Calculations actually run

`experiment.py` saved its output in `experiment-output.json`.
It exhaustively checked (1) over all residues h modulo p^2 for
p=2,3,5,7,11: **208 exact rational checks**. It also enumerated every starting
offset in the period Q=900 for S={2,3,5}, verifying (2) with exact rational
arithmetic at H=1,16,64. Those variances were respectively
32144/50625, 365339/50625, and 275999/50625.

The larger table uses binary64 products and sums, not certified interval
arithmetic. At H=2048 the following selected rows illustrate origin stability:

| y | Initial tally | Ensemble mean | V/H |
|---:|---:|---:|---:|
| 31 | -34 | 47.849022 | 0.346964 |
| 509 | 229 | 16.315624 | 0.570690 |
| 2053 | 7 | 11.038947 | 0.590820 |
| 8191 | 7 | 7.936122 | 0.599071 |
| 32749 | 7 | 5.967640 | 0.602917 |

The tally at y=509 is a truncated class-arrow tally, **not** M(2048).
Only the rows with complete prime coverage have initial tally M(2048)=7.
The finite tail example H=128, 128<p<=32749 gives initial tally 128,
ensemble mean about 28.766823, and V/H about 0.914183.
This is a numerical illustration of the exact obstruction above.

### Missing steps and a discriminating next experiment

There is no origin-selection theorem here. A substantive next target would
compare t=0 with offsets constrained to agree modulo the squares of the early
primes. The conditional formula can already be derived on paper. Split S into
disjoint A and B, condition t=0 modulo Q_A, and write g_n=f_A(n). CRT gives

\[
 E(B_{S,H}\mid t=0\bmod Q_A)=m_B\sum_{n=1}^H g_n,
\]
\[
 \operatorname{Var}(B_{S,H}\mid t=0\bmod Q_A)
 =\sum_{n,m=1}^H g_ng_m\bigl(C_B(n-m)-m_B^2\bigr). \tag{4a}
\]

This keeps the actual early births instead of replacing all residues by
independent samples. If A contains all primes at most z and B exhausts the
primes above z, with fixed H, its limiting variance is
product_{p>z}(1-p^(-2)) times sum_{n<=H} g_n^2. In particular when z>=sqrt(H),
g_n^2=mu(n)^2: conditioning has retained the correct zero support, yet this
limiting variance still discards the signs. That distinguishes the zero mechanism
from the unresolved +/- cancellation without changing FTN.

A next experiment could measure progressively conditioned finite ensembles.
Eventually fixing every relevant prime residue fixes the entire window, so a
useful theorem must stop earlier and bound the remaining arithmetic error. That
last bound is unproved and must not be assumed as an RH bridge. The conditional
identities above are paper derivations; this conditional experiment was **not run**.

## 2. Prime-toggle geometry: a proved obstruction, with a surviving idea

Let K_N consist of finite prime subsets A with product(A)<=N, including the
empty subset. It is a simplicial complex, since removing primes decreases the
product. Squarefree integers label its faces and mu(n)=(-1)^|A|. Thus

\[
 M(N)=\sum_{A\in K_N}(-1)^{|A|}=-\widetilde\chi(K_N).
\]

This is a structural reformulation, not a topological bound. A pair of faces
differing by one prime has opposite signs. Any disjoint collection of such pairs
therefore cancels exactly, with |M(N)| bounded by the count of unmatched faces.
No acyclicity or discrete Morse assertion is needed for this observation.

`matching_experiment.py` tried the deterministic matching order of increasing
prime p, pairing unmatched m with pm whenever p does not divide m and both
integers are squarefree and at most N. It checked every pair's signs, conservation
of squarefree vertices, the residual signed tally, and maximality of the result.
The outputs are in `matching-output.json`.

| N | M(N) | Unmatched positive | Unmatched negative | Total unmatched |
|---:|---:|---:|---:|---:|
| 128 | -2 | 12 | 14 | 26 |
| 512 | -4 | 50 | 54 | 104 |
| 2048 | 7 | 211 | 204 | 415 |
| 8192 | 22 | 841 | 819 | 1660 |
| 32768 | 26 | 3332 | 3306 | 6638 |

The apparent failure has an exact explanation. The first prime, 2, already pairs
every odd squarefree m<=N/2 with 2m. The remaining vertices are exactly the odd
squarefree numbers in (N/2,N]. None has a prime-toggle neighbor among the others,
so later passes cannot help. Equivalently,

\[
 M(N)=\sum_{N/2<m\le N,\;m\text{ odd}}\mu(m). \tag{4}
\]

More generally, every prime p>N/2 is a leaf in the entire prime-toggle graph:
its only neighbor is 1. At most one such leaf can be paired. **Every** matching
using these edges leaves at least pi(N)-pi(N/2)-1 negative vertices unmatched.
This conclusion is independent of the greedy algorithm. Standard prime-counting
asymptotics make this order N/log N, too large for an N^(1/2+epsilon) bound when
epsilon<1/2. The finite leaf lower bounds are also recorded by the script.

Thus optimizing the order, even to a maximum matching, cannot give RH by merely
counting the unmatched faces. This rules out one proof strategy, not the FTN rule.
The unusual idea worth retaining is cancellation **between** residual topological
types: positive composite faces may compensate negative prime leaves. A useful
replacement needs controlled groups with several faces, or a quantitative signed
Euler-characteristic estimate, not just fewer critical faces. Arbitrary opposite
sign pairing would be circular, because its optimal residual is already |M(N)|.
No noncircular grouping rule or such estimate has been constructed here.

## 3. Force/birth delayed feedback: an untested energy route

Write M(x)=sum_{n<=x} mu(n), with the ordinary von Mangoldt function Lambda.
The exact convolution identity

\[
 \mu(n)\log n=-\sum_{dk=n}\mu(d)\Lambda(k)
\]

follows by applying the logarithmic derivation to mu*1=delta and using
Lambda*1=log. Summing and partial summation give, for real x>=1,

\[
 M(x)\log x=\int_1^x\frac{M(t)}t\,dt
             -\sum_{k\le x}\Lambda(k)M(x/k). \tag{5}
\]

Also sum_{k<=x} M(x/k)=1, by mu*1=delta. Isolating k=1 after centering
Lambda by 1 yields

\[
 (\log x-1)M(x)=\int_1^x\frac{M(t)}t\,dt-1
       -\sum_{2\le k\le x}(\Lambda(k)-1)M(x/k). \tag{6}
\]

No division by log x-1 is intended. The identity remains meaningful near x=e.
All force values on the right have smaller arguments; Lambda records the very
same prime powers used by FTN's product lift. This links the walk to birth
statistics rather than introducing unrelated physical dynamics.

**Research target, unproved:** find a signed energy estimate from (6) implying,
for every epsilon>0,

\[
 \sup_{X\ge1}\int_1^X M(t)^2t^{-2-2\epsilon}\,dt<\infty. \tag{7}
\]

Under x=e^u, (7) is exactly the integrability in FTN's `WalkLaw`. It is not a
new assumption allowed in accepted theory. A proof of (7) would need the usual
analytic bridge to RH, or a separately checked benchmark bridge; no such proof
is supplied. In particular I do not infer the desired pointwise power estimate
from weighted L2 integrability by an elementary pointwise inequality.

Naive absolute-value contraction is unavailable in the square-root range:
the kernel mass sum |Lambda(k)-1| k^(-sigma) diverges for sigma<=1, already
on the multiples of 6, where Lambda(k)=0. This does not exclude a signed
operator estimate; it identifies the cancellation such an estimate must use.
Nor would importing RH-scale error bounds for psi be an independent proof:
that would place the central difficulty in the input. The exact missing step
is a coercive signed estimate for the delay operator in (6), obtained from
ordinary prime births without an RH-equivalent premise. No energy estimate
or numerical feedback experiment was performed in this run.

## Evidence, reproduction, and scope

Run separately from this directory:

```sh
python3 experiment.py > experiment-output.json
python3 matching_experiment.py > matching-output.json
```

Both programs install a 55-second alarm. The observed runs were approximately
1.6 seconds and 0.03 seconds respectively; data structures are bounded arrays
of length at most 32769 plus small tables, far below 512 MB. The CRT period is
enumerated only at Q=900; no enormous product period is materialized. Larger
ensemble rows are evaluated through the proved product formula. There are no
random seeds because there is no random sampling. Timing fields may vary.
Both scripts also passed an in-memory Python syntax check and saved-output
consistency checks. A separate `py_compile` invocation was blocked because this
environment redirects bytecode caches outside the permitted directory; it was
replaced by the in-memory check without changing configuration.

Actually run: local exact correlation checks, exact full-period variance checks,
28 bounded ensemble table rows, one finite tail example, and six matching cutoffs.
Not run: conditional-offset ensembles, signed feedback energy calculations,
Lean formalization, source-repository builds, or literature checks.

The useful handoff is an exact second-moment tool, a clear origin-selection gap,
a rigorous obstruction to prime-toggle unmatched-count proofs, and a distinct
signed feedback identity to investigate. None supplies the missing uniform
sublinear bound in RH.lean, and none establishes a defect in the +/-/zero rule.
