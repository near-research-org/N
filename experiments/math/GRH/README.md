# RH and GRH from FTN

The RH and Dirichlet GRH benchmarks use the retained FTN foundation in
[`FTN.lean`](../../../inventions/n/lean/FTN.lean). The current N surface syntax is specified in
[`inventions/n/NOTATION.md`](../../../inventions/n/NOTATION.md).

```sh
nix run .#check -- --only rh
bash check.sh
```

Run the first command from the repo root for RH alone. Run the second from
this directory for both benchmarks.

## The remaining RH estimate

In [`RH.lean`](RH.lean), `rh_of_ftn_spin_horizon_bounded` proves RH from
uniform bounds on the finite-horizon integral `J q U` at arbitrarily large
prime bases `q`. The finite-sum identity `J_eq_spin_sum_sub_boundary` gives
the following weight in canonical N under the positive-real reading.

```text
n↓s ≅ a↑τ
X↓s ≅ b↑τ
ε↑a ε↓b ≅ ε↑c
```

\[
a=n^{-s},\qquad b=X^{-s},\qquad c=a-b,\qquad n,X>0.
\]

The open mathematical goal is to prove that for every natural number \(Q\)
there is a prime \(q\ge Q\) and a finite bound \(C_q\) such that

\[
\left|\sum_{n\le X}\mu(n)
  \left(n^{-\sigma_q}-X^{-\sigma_q}\right)\right|\le C_q
\quad\text{for every }X\ge1,\qquad \sigma_q=\tfrac12+\tfrac1q.
\]

The sum equals \(\sigma_q J(q,\log X)\), so this is exactly the horizon bound
up to the positive factor \(\sigma_q\). The weight scope describes an
individual summand's weight. The sum and the bound use ordinary mathematics.

The gate reports the open goal with exit 1 and build or setup errors with
exit 2. [`GRH.lean`](GRH.lean) has its own open estimate for the
character-weighted progression energy.

## Limits of two prime-birth approaches

### Omitting a fixed set of births

[`PrimeBirthBounds.lean`](PrimeBirthBounds.lean) proves that omitting any
fixed finite set of primes preserves the existence of an \(O(X^\alpha)\)
bound on the actual walk, for every \(\alpha>0\). Inserting one prime \(p\)
acts by applying the scale difference \(f(X)-f(\lfloor X/p\rfloor)\) twice.
The walk vanishes at zero. Iterating the reverse difference identity gives
a geometric series in the power bound, with ratio \(p^{-\alpha}<1\).
This proves equivalence of the two bounds, with constants allowed to
depend on the omitted set.

### Estimating the square-root split separately

Let \(M(t)=\sum_{n\le t}\mu(n)\), and let \(G_P(t)\) be the tally at reach
\(t\) with centers restricted to primes at most \(P\). Take \(P=\sqrt X\).
For a fixed \(0<\sigma<1\), write
\(J_\sigma(U)=\int_1^{e^U} M(t)t^{-1-\sigma}\,dt\). The late-prime term in
the square-root split, without its factor of two, is

\[
A_\sigma(X) = \sum_{\sqrt X<p\le X}p^{-\sigma}J_\sigma(\log(X/p))
= \frac12\int_1^X \bigl(G_{\sqrt X}(t)-M(t)\bigr)t^{-1-\sigma}\,dt.
\]

The equality follows from the [exact square-root split](RH.lean) at each
\(t\le X\). The difference is zero for \(t\le\sqrt X\). For larger \(t\),
each prime \(p>\sqrt X\) contributes the walk at \(t/p\), and changing
variables gives the weight \(p^{-\sigma}\).

The existing [partial-walk drift calculation](src/iterations/079-pair-floor/Drift.md)
gives \(G_{\sqrt X}(t)-M(t)=-2t/(\log t)^2+O(t/(\log t)^3)\) uniformly
on \(X^{3/4}\le t\le X\). In that interval the cofactor cutoff
\(t/\sqrt X\) lies between \(t^{1/3}\) and \(\sqrt t\), so the truncated
logarithmic moments in the drift calculation can be replaced by their full
values with error smaller than any inverse power of \(\log t\).
On the earlier interval, the elementary bound \(|G_{\sqrt X}(t)-M(t)|\le 2t\)
gives an integral of order \(O_\sigma(X^{(3/4)(1-\sigma)})\). Integrating the
leading term and its error over the upper interval gives

\[
A_\sigma(X)=
-\frac{X^{1-\sigma}}{(1-\sigma)(\log X)^2}
+ O_\sigma\!\left(\frac{X^{1-\sigma}}{(\log X)^3}\right).
\]

The prime number theorem bound on \(M(t)\) gives
\(J_\sigma(\log X)=o(X^{1-\sigma}/(\log X)^2)\), by the same split at
\(X^{3/4}\). Thus the truncated-center integral has the same leading term
as \(2A_\sigma(X)\). Both diverge individually. Any improvement through this
decomposition has to control their signed difference. This asymptotic uses
the classical estimates in the drift calculation, while Lean checks the
finite identities and the separate fixed-omission theorem.

### Choosing the cutoff to cancel the late-prime term

For a variable cutoff \(P\ge\sqrt X\), let
\(A_\sigma(X;P)=\sum_{P<p\le X}p^{-\sigma}J_\sigma(\log(X/p))\).
The same exact split holds with \(P\) in place of \(\sqrt X\). When
\(P=X/2\), every cofactor lies in \([1,2)\), where \(M(t)=1\). Therefore
\(A_\sigma(X;X/2)\ge0\). At the square-root cutoff, the asymptotic above
gives a negative value for all sufficiently large \(X\).

As \(P\) increases, the sum changes one prime at a time. By \(|M(t)|\le t\),
the jump at \(p\) has magnitude at most

\[
p^{-\sigma}\int_1^{X/p} t^{-\sigma}\,dt
\le \frac{X^{1-\sigma}}{(1-\sigma)p}.
\]

Choose the first cutoff \(P_*(X)\) with a nonnegative late-prime sum. Its
value is at most one jump, so for \(1/2<\sigma<1\),

\[
J_\sigma(\log X)
=\int_1^X G_{P_*(X)}(t)t^{-1-\sigma}\,dt
  + O_\sigma(X^{1/2-\sigma}).
\]

The cutoff can be chosen with \(P_*(X)\ge X/(\log X)^B\), where
\(B>\max(20,4/(1-\sigma))\). To see this, let \(H=(\log X)^B\) and start at
\(P=X/H\). For \(t\in[X/\sqrt H,X]\), the cofactor cutoff \(t/P\) is at
least \(\sqrt H\). Using the [retained power bound](src/iterations/048-littlewood/Results.lean)
\(M(t)=O(t^{9/10})\), the tail of the zeroth logarithmic moment in the
drift calculation is \(O(H^{-1/20})=o(1/\log X)\), and the first moment
approaches \(-1\) uniformly. The earlier interval contributes at most
\(O_\sigma(X^{1-\sigma}H^{-(1-\sigma)/2})\), which is
\(o(X^{1-\sigma}/(\log X)^2)\). Thus \(A_\sigma(X;X/H)\) has the same
negative leading term as at \(\sqrt X\). Starting the crossing there
improves the jump error to \(O_\sigma(X^{-\sigma}(\log X)^B)\).

At this cutoff the late-prime correction only reads cofactors at most
\((\log X)^B\). The open estimate is uniform boundedness of the adaptive
truncated integral. The cutoff argument is a classical deduction from the
finite split and the drift estimate.

`src/iterations/` retains the earlier arguments and diagnostic conjectures.
The 093 `N.lean` entry point now imports FTN, preserving its existing theorem
names and the derived PNT result without retaining a second core definition.
The `.n`/Nix adapters remain for legacy clients.
