# Actual Sonin comparison: audit of the growing-prime limit

2026-11-04. Source and mathematical audit only; no numerical jobs, no Lean certification of the analytic conclusions below.

## Current verdict

The interval-fiber formula in `ShiftFiber.lean` does not justify replacing the actual Sonin space by an interval of length `log(t/2π)`. The two limits, frequency tending to infinity and the set of primes tending to all primes, require different control.

There is a serious obstruction to the proposed raw convergence `Son_X(f) → Weil(f)`: the positive Sonin trace can acquire an increasing number of states concentrated near Mellin frequency zero. The lower-bound argument audited below survives a finite-order zero of the test transform at zero. Thus imposing `F(0)=0` does not remove that mechanism.

## Exact source statements

[Connes–Consani–Moscovici, 2310.18423v2](https://arxiv.org/html/2310.18423v2#S4.SS7), Theorem 4.6 and (58), identify the true semilocal range with

\[
H_X=D_XH_0,\qquad D_X(t)=\prod_{p\le X}(1-p^{-1/2-it}).
\]

This is an equality of spaces with a changing Hilbert norm, not an isometry in the original norm.

[Connes–Consani, 2008.10974](https://arxiv.org/pdf/2008.10974), Theorem 4.4 and (18), express the one-prime Hardy off-diagonal through coefficients `ρ∞(2πin/log p)`, of size `O_p(|n|^(-1/2))`. Theorem 4.8 gives compactness order `1/(2m)` for a fixed set of `m` finite primes. These are fixed-set operator estimates. They do not provide the localized trace comparison uniform in the prime cutoff needed here; compactness alone does not justify taking such traces.

[Burnol, src/math/0203120v7](https://arxiv.org/pdf/math/0203120v7), Proposition 4.3, Note 9, and the discussion after Lemma 7.4 establish nontrivial evaluators on the symmetry axis. Proposition 4.6 and the smoothing argument around Theorem 4.9/Lemma 7.5 provide the larger-gap smoothing mechanism used below. These facts concern classical Sonin spaces and do not assume RH.

## The new claim inspected

The anonymous [rStation manuscript, version 2, §6](https://rstation.ai/problems/riemann_hypothesis/papers/2) claims

\[
\operatorname{Tr}(|F|^2P_X)\ge
c_f\frac{\sqrt X}{(\log X)^{2k+2}},
\]

where `k` is the finite order of vanishing of a nonzero compact smooth test's Fourier transform at zero. Its sharper coefficient, strong-projection limit, and critical-prime increment estimate are additional claims. I have audited the lower-bound mechanism rather than treating the manuscript's reviewer report as certification. No logical gap was found in that mechanism; the sharper claims have not received a complete independent audit here.

The relevant hypotheses for the lower bound can be isolated and checked separately:

1. A fixed `H∈H₀` is nonzero at zero, and all polynomial multiples belong to `H₀`.
2. Its polynomial moments and tails obey Gevrey bounds.
3. The finite Euler weight has a strict exponential gap between a short peak interval and fixed frequencies away from zero.

## Independent checks of those ingredients

**The Gevrey vector needs no pointwise bound for an unsmoothed kernel.** Start with a nonzero evaluator in a Sonin space with gap `a>1`. Convolve its logarithmic physical representative with a compact Gevrey smoother supported in `[-h,h]`, `h<log a`, of integral one. Both gaps remain at least one: a dilation scales one gap by `e^v` and the Fourier gap by `e^(-v)`. All derivatives retain these gaps. On the Mellin side the new vector is `H=H_raw Ψ`, with `Ψ(0)=1` and `|Ψ(t)|≤C exp(-c√|t|)`. Since `H_raw∈L²`,

\[
\int(1+|t|)^{2n}|H(t)|^2dt
\le \|H_{\rm raw}\|_2^2
\sup_t (1+|t|)^{2n}|\Psi(t)|^2
\le \exp(Cn\log(n+2)).
\]

The same supremum argument bounds the far tail. This avoids relying on the manuscript's stronger intermediate assertion that the raw evaluator is `O(1/t)`.

**The twisted PNT uniformity is substantive but consistent.** Apply Perron to `Σ_{n≤y} Λ(n)n^(-it)` with height `y^(B+2)` for `|t|≤y^B`. After shifting inside the classical zero-free rectangle, the pole is at `1-it`; its contribution is `y^(1-it)/(1-it)`. Coefficient magnitudes are independent of `t`, so the truncation estimate is uniform. Partial summation must twist inside the summatory function; differentiating `y^(-it)` against an untwisted PNT error would introduce an unacceptable `|t|` factor. The manuscript uses the former arrangement.

**Uniformity over the entire trial space is preserved.** Polynomial restriction from the short peak interval costs `exp(Cn log(n+log X))`. Taking `n` a sufficiently small multiple of `√X/(log X)²` keeps that cost below the fixed exponential weight gap. The Gevrey tail absorbs polynomial growth beyond `X²`. This controls every vector in the trial space, not only the monomial basis; orthonormalizing in the weighted norm is legitimate. The trial dimension therefore remains available for the trace lower bound.

**Uniform weighted evaluation.** The manuscript's stronger upper-bound route uses Hardy evaluation above imaginary height one, where the Euler product is uniformly bounded below by `ζ(3/2)^(-1)`. Reflection through archimedean conjugation supplies the other strip boundary; a strip maximum principle removes the finite-set-dependent interior prefactor. I found this mechanism consistent, but have not checked every normalization and entire-kernel estimate needed for the sharp coefficient. It is not needed for the lower-bound obstruction.

## Consequence and scope

For a fixed smooth compact test, the arithmetic Weil form stabilizes once all visible prime powers are included. Any positive Sonin trace satisfying the displayed divergent lower bound cannot converge to that fixed finite value. This is a failure of the **raw auxiliary limit**, not a failure of RH and not an RH-equivalent assertion. A limit of positive forms equal to Weil would imply positivity; RH by itself does not imply convergence of this particular auxiliary family.

Accordingly, `converge.py` can test finite-cutoff behavior, but decreasing residuals at a few small prime sets cannot establish the proposed limit. The bound points toward keeping the generic two-projection contribution and its signed cancellation, or changing the auxiliary normalization. It argues against simply sending the positive Sonin component to all places.

The most important remaining verification is a fully detailed or formal proof of the lower-bound theorem with the three isolated ingredients. Until that is supplied, describe this as a source-audited obstruction with a coherent proof, not a newly Lean-certified theorem. In particular, do not import the manuscript's sharp constant `4`, its critical-prime asymptotic, or its global claims into Lean as assumptions advertised as established results.
