# 103 — Certifying the first birth: accurate matrices and what remains

Goal: turn 102 into a theorem. Weil positivity across the birth 2 (support ≤ log 3) is
(i) a spectral gap of the Markov part M of the jump-process form, plus (ii) the scalar inequality
2aᵀM⁻¹a ≤ −1 (102). This iteration computes both to high accuracy and states what a rigorous
certificate still needs.

## Accurate matrices (`accurate.py`, `converge.py`; outputs `accurate.txt`, `converge.txt`)

Changes from 102: the killing integral has logarithmic singularities at both ends of the reach, so it
uses tanh-sinh quadrature with the distances to the ends computed without cancellation, and the
killing function without cancellation near 0. Gram matrix, birth overlap and the u-integrals of the
jumps are exact Gauss rules for polynomials; home and mirror use the exact formula
B_k = √a √((2k+1)/2) · 2 i_k(a/2) (modified spherical Bessel), A_k = (−1)^k B_k. Even sector.

**Quadrature is converged:** doubling the jump nodes (800 → 1600) and the tanh-sinh nodes changes the
results by less than 10⁻¹³ (K = 64). With too few nodes for high-degree bases (K ≥ 64 at 400 nodes)
spurious negative eigenvalues appear; they disappear when the nodes are refined.

**Basis convergence** (L² = 3, the end of the first step):

| K | M lowest | (i) gap | (ii) 2aᵀM⁻¹a + 1 | lowest eigenvalue of Weil's form |
| --- | --- | --- | --- | --- |
| 32 | −2.1703952 | 9.5219·10⁻⁴ | −4.3194·10⁻⁸ | 5.6338·10⁻⁸ |
| 48 | −2.1704661 | 9.4817·10⁻⁴ | −4.2699·10⁻⁸ | 5.5695·10⁻⁸ |
| 64 | −2.1705005 | 9.4657·10⁻⁴ | −4.2540·10⁻⁸ | 5.5489·10⁻⁸ |
| 80 | −2.1705200 | 9.4607·10⁻⁴ | −4.2499·10⁻⁸ | 5.5436·10⁻⁸ |
| 96 | −2.1705288 | 9.4583·10⁻⁴ | −4.2475·10⁻⁸ | 5.5404·10⁻⁸ |

The changes shrink algebraically (64→80→96: 5.3·10⁻¹¹, then 3.2·10⁻¹¹ for the lowest eigenvalue),
as expected from the edge singularities. Extrapolated limits: gap ≈ 9.455·10⁻⁴, (ii) margin
≈ 4.24·10⁻⁸, lowest eigenvalue ≈ 5.53·10⁻⁸, about a thousand times the remaining basis change.
Connes–Consani report "below 6·10⁻⁸" at L² = 3. At L² = 2.6: gap 2.828·10⁻², (ii) margin 2.62·10⁻⁶,
lowest eigenvalue 3.29·10⁻⁶.

These are Rayleigh–Ritz values: they decrease toward the true values as K grows, so they are upper
bounds, not yet a proof.

## What a rigorous certificate needs

1. **A lower bound for the infinite-dimensional problem.** Rayleigh–Ritz gives upper bounds only.
   The standard tool is the Lehmann–Goerisch (or Temple) method: lower bounds from residuals of trial
   functions, with a shift below the next eigenvalue. For (i) the margin, ~10⁻³, is comfortable; (ii)
   then follows as a statement about one vector once (i) is certified.
2. **The tail lemma (proved here, on paper).** For r orthogonal to the polynomials of degree < K on
   the reach, its transform obeys |R(t)| ≤ √(2a) ‖r‖ (a|t|)^K / K!, since
   |e^(ix) − Σ_{n<K} (ix)^n/n!| ≤ |x|^K/K!. The negative part of Weil's symbol
   Ψ(t) = 2θ'(t) − √2 log 2 cos(t log 2) lives on |t| < 10.53 (084), where for K = 96 and a = ½ log 3
   the factor is (5.78)^96/96! ≈ e^(−177). Home and mirror on r are likewise bounded by
   √(2a)‖r‖ (a/2)^K e^(a/2)/K!. So **everything negative in the form acts on the polynomial part only,
   up to e^(−177)**: the remainder beyond the basis can only add positive energy, apart from the
   cross terms with the polynomial part. Bounding those cross terms is step 1's job.
3. **Interval arithmetic** for every matrix entry and for the eigenvalue and secular computations
   (e.g. Arb through python-flint: rigorous quadrature of analytic integrands, with the logarithmic
   endpoint terms handled analytically).

## Status

Numerical, high accuracy: across the birth 2, Weil's form has lowest eigenvalue ≈ 5.53·10⁻⁸ > 0, with
(i) ≈ 9.46·10⁻⁴ and (ii) margin ≈ 4.24·10⁻⁸, converged in quadrature and basis. Proved on paper: the
tail lemma. Not yet certified: the Lehmann–Goerisch lower bound and interval arithmetic. The rung is
not yet a theorem here. RH is not proved here.
