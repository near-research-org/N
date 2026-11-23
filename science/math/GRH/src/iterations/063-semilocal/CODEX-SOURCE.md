# Semilocal source check and box-state error bound

Read-only audit of the existing scripts, 2026-11-04. The bounds below are mathematical derivations, not yet Lean-certified or numerical interval certificates. No RH inequality is claimed.

## What the papers provide

[Connes–Consani–Moscovici, arXiv:2310.18423v2](https://arxiv.org/html/2310.18423v2#S4.SS6), §4.6 (57) and §4.7 (58), identify the semilocal amplification in Mellin coordinates as

\[
\widehat{T_S h}(t)=\widehat h(t)\prod_{p\in S\setminus\{\infty\}}(1-p^{-1/2-it}).
\]

Theorem 4.6 proves that it maps the archimedean Sonin space onto the semilocal one. This is a bounded invertible map, not a unitary map; §4.8 explicitly retains the dependence of the inner product on the places. Consequently the Gram correction in `boxsonin.kappa` is necessary. These statements do not identify the resulting positive trace with the Weil form or prove the sign of their difference.

[Connes–Consani, arXiv:2006.13771](https://arxiv.org/pdf/2006.13771), Theorem 4.7, equations (84) and (90), gives the archimedean identity `Son = W∞ + E`. Theorem 6.11, equation (141), gives `W∞(g*g*) ≥ Son(g*g*) − c|ĝ(0)|²` when `g` has multiplicative support `[2^(-1/2),2^(1/2)]` and the stated transform vanishing condition. Imposing `ĝ(0)=0` removes the correction. Thus the script's constrained small-support comparison is consistent with the source; its label “Thm 7” should be “Theorem 4.7.” The paper does not give the corresponding comparison after arbitrary finite primes enter.

## What the current box computation measures

In `boxsonin.py:42–45`, `C` approximates a finite compression `J* P J` of the true Sonin projection `P`, where `J` embeds the finite box basis in the ambient space. A compression of a projection is generally a positive contraction, not a projection. Selecting eigenvalues `c > 0.5` and replacing them by `1` produces a different projection. The returned `ck` is not used in `kappa`.

This is not merely a naming issue. A nonzero function with compact support in `[1,X]` cannot be an exact Sonin state: its Fourier transform is entire, so vanishing on the required real interval forces it to vanish everywhere. The selected box states approximate Sonin states. Their Gram-renormalized, shifted trace is a positive finite-dimensional surrogate; convergence to the canonical semilocal trace remains to be controlled.

## A usable reliability bound

Let `V : ℂ^k → Hambient` have orthonormal columns chosen from the box approximation, and suppose an error certificate gives

\[
G:=V^*PV\ \succeq\ c_0 I,\qquad 0<c_0\le1.
\]

Then the actual projected states

\[
W=PVG^{-1/2}
\]

are orthonormal and belong to the true Sonin space. Indeed `W*W=I`, and `V*W=G^(1/2)`. Let `Q_V=VV*`, `Q_W=WW*`. Their principal-angle formula gives

\[
\|Q_V-Q_W\|\le\sqrt{1-c_0},\qquad
\|Q_V-Q_W\|_1\le 2k\sqrt{1-c_0}.
\]

If the columns diagonalize the exact compression, the sharper trace-norm expression is `2 Σ_j √(1-c_j)`. For any bounded test operator `A`,

\[
|\operatorname{Tr}(AQ_V)-\operatorname{Tr}(AQ_W)|
\le2k\|A\|\sqrt{1-c_0}.
\]

If `A ≥ 0` and `AP` has a finite positive trace, the omitted Sonin directions contribute nonnegatively:

\[
\operatorname{Tr}(AP)
\ge\operatorname{Tr}(AQ_V)-2k\|A\|\sqrt{1-c_0}.
\]

The same construction works even when the numerical eigenvectors do not diagonalize the exact compression. If `||C_numeric − J*PJ|| ≤ η`, and the retained numerical eigenvalues are at least `c_min`, then take `c_0 = c_min − η`, provided it is positive. The error `η` must include quadrature, prolate truncation, and floating-point errors; no such certificate is supplied by the existing code.

## After adding primes

Write `T=T_S` and `κ=||T|| ||T^(-1)||`. The equal-dimensional image spaces `T ran(V)` and `T ran(W)` have projection distance at most

\[
\min(1,\kappa\sqrt{1-c_0}).
\]

To see this, approximate a normalized `Tv` by `Tw` with `w` the orthogonal projection of `v` onto `ran(W)`; the relative error is at most `||T|| ||T^(-1)|| √(1-c_0)`. Equal finite dimensions turn this one-sided gap into the norm of the projection difference. Therefore the trace error is bounded by

\[
2k\|A\|\min(1,\kappa\sqrt{1-c_0}).
\]

Here `T ran(W)` is a genuine subspace of the semilocal Sonin space. For a positive test operator its omitted directions again contribute nonnegatively. For one prime,

\[
\kappa\le\frac{1+p^{-1/2}}{1-p^{-1/2}};
\]

for several primes, multiply these upper bounds. At `p=2`, the bound is approximately `5.828`. Thus a bare `c_min > 0.5` gives no useful small-error guarantee after amplification. Retaining states much nearer eigenvalue one, with a certified compression error, is an actionable improvement.

For the autocorrelation test, `A` is the nonnegative Fourier multiplier `|F(t)|²`; hence `||A||=||F||∞²≤||f||₁²`. The bound applies directly to the same test functions used in the Weil form. It certifies approximation of the positive Sonin trace, not the remaining Weil comparison.

## Exact remaining comparison

For each smooth supported test function, put

\[
R_S(f)=2F(i/2)^2+\mathrm{Arch}(f)-\mathrm{Glyph}_S(f)-\mathrm{Son}_S(f).
\]

The semilocal Sonin construction supplies `Son_S(f) ≥ 0`. It does not supply `R_S(f) ≥ 0`, nor a bound controlling its negative part by `Son_S(f)`. That comparison must be established on the same test function. The source theorem and positive finite matrices alone do not imply it.
