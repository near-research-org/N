# Which phase correction can change the trace?

2026-11-04. Analytic/source audit; no numerical jobs or new Lean assertions.

**A frequency phase applied to the whole Sonin space leaves its positive trace unchanged. The rStation construction instead changes one member of the cutoff-projection pair.** Its pole correction survives this distinction, but it does not establish positivity or convergence of a corrected Sonin trace.

## 1. The exact invariance obstruction

Let `H` be a closed subspace of `L²(ℝ,dt)`, let `P_H` be its orthogonal projection, and let `U=M_v`, where `|v(t)|=1`. For a test multiplier `M_F`,

\[
P_{UH}=UP_HU^*,\qquad
M_F P_{UH}M_F^*=U(M_F P_HM_F^*)U^*.
\]

Therefore

\[
\operatorname{Tr}(M_F P_{UH}M_F^*)
=\operatorname{Tr}(M_F P_HM_F^*).
\]

This holds for the usual finite trace and for the extended positive trace. It requires no regularized cyclicity: the positive operators themselves are unitarily conjugate. The same conclusion follows by phase-multiplying an orthonormal basis, which leaves every `|h_j(t)|²` unchanged.

Two proposed normalizations consequently cannot help:

- Replacing the finite Euler multiplier `D_X` by a nonzero scalar multiple leaves its range exactly unchanged.
- Replacing `D_X` by its unimodular part `D_X/|D_X|` makes the image of the archimedean space a unitary frequency rotation of that space. Its localized positive trace is then exactly the archimedean trace; it has discarded the semilocal change rather than recovered the Weil form.

CCM's actual map is not either normalization. [2310.18423v2, (57)–(58), Theorem 4.6, and §4.8](https://arxiv.org/html/2310.18423v2#S4.SS6) identify the semilocal range with `D_X H₀`, where

\[
D_X(t)=\prod_{p\le X}(1-p^{-1/2-it}).
\]

The isomorphism is bounded with bounded inverse, not isometric. The changing inner product is explicitly retained in §4.8. CCM does not identify this positive trace with the Weil form; its introduction formulates their comparison as the remaining strategy.

## 2. What the manuscript actually changes

The anonymous [rStation manuscript, version 2, §7, (7.1)–(7.4)](https://rstation.ai/problems/riemann_hypothesis/papers/2) defines, for `L=log X`,

\[
\chi_L(t)=4\int_0^L\cosh(v/2)\frac{\sin(tv)}v\,dv,
\qquad \widetilde u_X(t)=e^{i\chi_L(t)}u_X(t).
\]

Its object is the cutoff of the **new Fourier involution**, not the unitary image of the old Sonin subspace. It claims an exact pole correction and a fixed-test estimate `o(√X)` for the squared smoothed overlap; it explicitly leaves the positivity estimate open. Its fixed-`X` Hilbert–Schmidt perturbation assertion concerns a different limit from `X→∞`.

Here is the independent operator calculation identifying the distinction. Work in logarithmic physical coordinates, or transfer all operators to Mellin coordinates. Let

\[
R=1_{(-\infty,0)},\quad P=I-R,\quad
\mathscr F_X^2=I,\quad Q_X=\mathscr F_XP\mathscr F_X,
\quad K_X=R\mathscr F_XR.
\]

In Mellin coordinates `𝓕_X=M_{u_X}J`, where `Jh(t)=h(-t)`. Put `U=M_{exp(iχ_L)}`. Since `χ_L` is real and odd,

\[
\widetilde{\mathscr F}_X=U\mathscr F_X,
\quad \widetilde{\mathscr F}_X^*=
\widetilde{\mathscr F}_X,
\quad \widetilde{\mathscr F}_X^2=I,
\quad \widetilde Q_X=UQ_XU^*.
\]

Crucially, `P` and `R` remain fixed. Thus

\[
\widetilde H_X=\operatorname{Ran}P\cap\operatorname{Ran}(UQ_XU^*)
\]

is generally **not** `UH_X`, whose first intersection factor would instead be `Ran(UPU*)`. The frequency multiplier `U` is a convolution operator in the physical coordinate and generally does not commute with the half-line cutoff.

The precise extra term is

\[
\boxed{\widetilde K_X=UK_X+[R,U]\mathscr F_XR.}
\]

Since `U` commutes with the test convolution `T_f`, the first summand has exactly the old smoothed Hilbert–Schmidt norm. All change comes from the cutoff commutator and its cross term. This is an actual change of auxiliary geometry, not a change of coordinates.

For the signed operator,

\[
A_X=P+Q_X-I,\qquad
\widetilde A_X-A_X=UQ_XU^*-Q_X.
\]

One must not split the localized trace of this difference into traces of the individual localized Hardy projections: those individual positive traces are infinite. The invariance argument from §1 applies to the finite positive Sonin trace, but does not make this relative trace zero. The manuscript's §4 explicitly localizes before applying trace-class cyclicity.

## 3. The pole correction checks directly

Take `F(t)=∫f(v)e^{-itv}dv`, `g=f* * f`, and `G(z)=F(z) overline(F(bar z))`. Differentiation and Fourier inversion give

\[
\chi'_L(t)=4\int_0^L\cosh(v/2)\cos(tv)\,dv,
\]

\[
\frac1{2\pi}\int_{\mathbb R}|F(t)|^2\chi'_L(t)\,dt
=2\int_{-L}^{L}\cosh(v/2)g(v)\,dv
=G(i/2)+G(-i/2)
\]

when `supp g ⊆ [-L,L]`. Fubini is legitimate for a compact smooth test. This is the full pole contribution in the Fourier convention above. For a real even test it is `2 F(i/2)²`; for a general complex test it is the sum of the two `G` evaluations, not automatically a squared absolute value.

The original scattering phase speed is

\[
\varphi'_X(t)=h(t)-2\sum_{p\le X}\log p
\sum_{k\ge1}p^{-k/2}\cos(kt\log p).
\]

The leading continuous prime background is

\[
-2\sqrt X\,\Re\frac{e^{it\log X}}{1/2+it}.
\]

Direct integration of `χ'_L` produces its opposite, plus lower-order terms. Thus the proposed cancellation of that leading background has the correct sign and normalization. This calculation does **not** prove a bounded residual, a power saving, or positivity. Those require estimates on the remaining arithmetic fluctuation and the cutoff commutator.

There is useful freedom here: once a test's autocorrelation is supported in `[-s,s]`, extending the compensating background from `s` to any `L≥s` does not change its pole functional. The added Fourier kernel lives outside the support visible to that test, while its multiplier still changes the cutoff geometry. That explains how one can let `X` grow and modify the auxiliary overlap without modifying the arithmetic target.

## 4. This is not inner-factor pole clearing

In the README's lower-Hardy convention the scattering symbol is `Θ_X=u_X⁻¹`. Thus the manuscript uses

\[
\widetilde\Theta_X=b_L\Theta_X,\qquad b_L=e^{-i\chi_L}.
\]

For `L>0`, direct integration gives

\[
\chi'_L(t)=
\frac{2\sinh(L/2)\cos(Lt)+4t\cosh(L/2)\sin(Lt)}{t^2+1/4}.
\]

It is positive at `t=0` and negative at `t=π/L`. Consequently the boundary phase derivative of `b_L` takes both signs. It cannot be a lower-half-plane inner function: the boundary phase of an inner function that extends smoothly across the real line has nonpositive derivative in this convention.

There is an even sharper distinction. The function `χ_L(z)` is entire, since the apparent singularity of `sin(zv)/v` at `v=0` is removable. Its exponential is entire and nowhere zero. **It does not remove any meromorphic pole of `Θ_X`.** The term “pole compensation” refers to the added pole *functional* in §3, not deletion of the finite Euler product's complex poles.

A genuine lower-half-plane Blaschke factor with a zero at `t₀−ia`, `a>0`, is

\[
b(t)=\frac{t-t_0+ia}{t-t_0-ia},
\qquad -\frac{d}{dt}\arg b(t)=\frac{2a}{(t-t_0)^2+a^2}.
\]

Multiplying `Θ` by this factor adds to the signed arithmetic trace the positive Poisson term

\[
\frac1\pi\int_{\mathbb R}|F(t)|^2
\frac{a}{(t-t_0)^2+a^2}\,dt.
\]

For the common point `t₀=0`, `a=1/2`, this is `∫g(v)e^{-|v|/2}dv`, not the Weil pole term `2∫g(v)cosh(v/2)dv`. In particular, the Poisson term remains strictly positive for a nonzero test even when both pole moments vanish. Such inner-factor clearing changes the target and cannot be silently substituted for the oscillatory compensation.

It also agrees with the root/operator agent's independent inclusion calculation: for an inner factor `b`, `bH_Θ ⊆ H_{bΘ}`. The inherited component has the old trace by §1, and the extra component has nonnegative trace. For a finite Blaschke product its dimension is at most the degree. This construction cannot lower the divergent raw positive Sonin trace. The manuscript's non-inner phase is not subject to that inclusion argument.

## 5. Exact remaining comparison

The two-projection block algebra gives the corrected decomposition

\[
q(f)=\widetilde{\mathcal L}_X(f)
-\widetilde{\mathcal N}_X(f)+\widetilde{\mathcal R}_X(f),
\]

\[
\widetilde{\mathcal L}_X(f)
=\|T_fP\widetilde{\mathscr F}_XP\|_{\rm HS}^2\ge0,
\qquad
\widetilde{\mathcal N}_X(f)
=\|T_fR\widetilde{\mathscr F}_XR\|_{\rm HS}^2\ge0.
\]

The cross term has the standard bound

\[
|\widetilde{\mathcal R}_X(f)|
\le\|R T_g P\|_{\mathcal S_1}.
\]

After including all prime powers visible to `g`, `q(f)` is the full Weil form. The needed inequality is

\[
\widetilde{\mathcal N}_X(f)
\le\widetilde{\mathcal L}_X(f)+\widetilde{\mathcal R}_X(f).
\]

Dropping the positive block yields only a negative lower bound. Even accepting the manuscript's `Ñ_X(f)=o(√X)` does not close it: that estimate may still diverge, is for each fixed test, and does not control the sign of the surviving difference. The actual corrected Sonin trace is only one part of the positive block; no convergence theorem for it follows from a phase rotation or the displayed estimate.

The [Connes–Consani archimedean paper, introduction and Theorem 1](https://arxiv.org/html/2006.13771) already illustrates why a signed remainder matters: its positive Sonin functional needs a separate comparison estimate on a restricted support and vanishing class. The phase adjustment does not supply the missing semilocal comparison for free.

## Audit status

The unitary invariance, fixed-cutoff commutator formula, and pole-functional calculation above are independent algebraic/analytic checks. The altered construction is coherent and is not ruled out by trace invariance. The manuscript's global asymptotics remain external claims; this audit does not upgrade them to Lean-certified or published results. A concrete next target is the **signed, compensated two-projection difference**, keeping both positive blocks and the cross term. Multiplying existing orthonormal Sonin states by a phase cannot test that target.
