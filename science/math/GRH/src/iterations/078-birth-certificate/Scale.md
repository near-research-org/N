# Why the finite tick norm does not pass to all centers

## N statement

Compare arrows by averaging their product over a complete joint cycle, including
each center's second depth. More centers preserve the old arrows at every fixed
tick once all its factors are present. Nevertheless, an old collection and a
sufficiently larger collection have almost no cycle correlation. Their squared
sizes stay positive. There is no limit in this cycle norm.

This distinguishes **one tick held fixed** from **the whole cycle averaged**.
Neither is the increasing initial segment on which RH asks for cancellation.

## Finite proof

For a prime p, write h_p(n)=1−2[p∣n]+[p²∣n]. On its p² positions there are
p²−p positive arrows, p−1 negative arrows, and one zero arrow. Therefore

    average(h_p) = (1−1/p)²,
    average(h_p²) = 1−1/p².

For a finite set S of prime centers, let f_S=∏_(p∈S) h_p and let

    A_S = ∏_(p∈S) (1−1/p)²,
    B_S = ∏_(p∈S) (1−1/p²).

Different prime-square cycles are independent over their complete joint cycle
by the Chinese remainder theorem. Consequently, for S⊆T,

    average(f_S) = A_S,
    average(f_S²) = B_S,
    average(f_S f_T) = B_S A_(T\S),
    average((f_T−f_S)²) = B_T + B_S − 2 B_S A_(T\S).

These are exact finite identities. Taking more positions within the same joint
cycle does not make the final expression small.

## The infinite conclusion and its assumptions

Interpret complete-cycle averages as Haar probability on the profinite integers.
The classical Euler products give B_T → 1/ζ(2)>0 and A_(T\S) → 0 as T exhausts
the primes, for each fixed finite S. The latter follows from divergence of the
sum of prime reciprocals. Thus

    ||f_T−f_S||₂² → 1/ζ(2) + B_S,

so the finite-center arrows are not L²-Cauchy. At each ordinary positive integer
their values eventually equal μ(n); those integer points form a Haar-null set.
Pointwise stabilization there does not supply the missing L² limit.

The invariant norm still exists for every finite collection. What fails is this
particular way of obtaining the full arrow observable from those collections.
This rules out the proposed direct limit argument, not every possible norm or
every possible proof using the birth rule.

## A finite martingale, and the wrong mean

Normalize Z_S=f_S/A_S. Averaging over the new prime-square coordinate in
Z_(S∪{p}) gives exactly Z_S. Thus these normalized arrows are a martingale for
the increasing independent coordinate sets, and

    average(Z_S)=1,    average(Z_S²)=B_S/A_S².

For centers up to y, Mertens' product theorem makes this squared norm grow only
on the order of (log y)^4. This is controlled average energy, but it is not yet
the required initial-segment estimate. At y=N the actual tick-window mean is

    (1/N) Σ_(n≤N) Z_N(n) = M(N)/(N A_N).

RH would make that approach zero, whereas its complete-cycle mean is one.
Concentration around the complete-cycle mean would target the wrong value:
the unnormalized discrepancy would need to cancel the positive N A_N term,
of size N/(log N)^2, before reaching square-root size.

This can be stated as an exact finite sampling problem. Put Q_y=∏_(p≤y) p².
For 1≤N≤Q_y, let ρ_(N,y) be Q_y/N on the N residue classes represented by
1,…,N, and zero elsewhere. Its full-cycle average is one. When y≥N,

    M(N)/N = average(f_y ρ_(N,y)),
    average((ρ_(N,y)−1)²) = Q_y/N − 1.

The missing estimate at y=N is therefore precisely

    average(f_N (ρ_(N,N)−1)) = −A_N + O_ε(N^(−1/2+ε)).

Generic Cauchy–Schwarz only bounds its absolute value by
√B_N·√(Q_N/N−1), which loses the enormous complete-cycle length. A useful
estimate has to use the actual initial-segment conditioning, including the
negative main term −A_N. The periodic martingale identities alone do not do that.

## Reversibility and the thermal interpretation

Reversibility alone does not imply bounded or oscillatory modes. For example
A=diag(2,1/2) is invertible and the swap J satisfies J A J=A⁻¹, yet A has an
exponentially growing direction. It even preserves the indefinite form xy.
A **positive definite** preserved form would exclude this; constructing the
appropriate form and bounded arrow observable is substantive work.
In fact a uniformly bounded readout of M(e^u)e^(−u/2) on a unitary orbit would
give M(x)=O(√x), stronger than RH. The target should retain every ε-loss, or
the weighted scale-energy criterion, rather than silently demand that stronger bound.

The ordinary convergent thermal sum Σ μ(n)e^(−n/T) is not identically −2.
It tends to zero as T tends to zero, since its absolute value is at most
1/(e^(1/T)−1). The −2 in 076 is a residue contribution; temperature-dependent
terms and zero contributions cannot be discarded to turn it into a conservation
law. Formulas dividing by ζ′(ρ) additionally require simple zeros or a version
that handles higher-order poles. A limiting mean-square formula also needs
convergence and interchange justifications beyond RH alone.

## Status

The finite calculations above are mathematical derivations, not yet Lean
certificates. The infinite passage uses the stated classical Euler-product,
prime-reciprocal, Mertens-product and Haar-measure facts. No claim of a new
classical theorem is made. The missing result is a quantitative relation between
complete cycles and the actual growing tick windows, exploiting the birth rule.

References for the analytic interpretations: [Euler products and reciprocal zeta](https://dlmf.nist.gov/27.4),
[Mertens' product theorem](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/),
[prime-reciprocal divergence in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumPrimeReciprocals.html),
and [Haar measure in Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Measure/Haar/Basic.html).
