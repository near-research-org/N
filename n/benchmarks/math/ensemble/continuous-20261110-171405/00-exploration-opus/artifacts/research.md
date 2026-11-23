# Arithmetic angles for FTN's ± rule: a signed zero detector, and why constant angles fail

Mode: exploration. Nothing here proves RH. Nothing here changes `FTN.lean` or any accepted
theory. The labels below matter. **[run]** means a calculation actually done in this directory.
**[paper]** means an argument written here and not formally audited. **[std]** means a standard
result quoted from memory; I did not check a source in this run. **[proposed]** means not done.

## 0. Setting and one reformulation

I use the audited trace family `a_c(p,n) = 1 - c_p[p|n] + [p²|n]` with `f_c = ∏ a_c` and
tally `G_c(N)`. On a prime power `p^k ∥ n` the local value is `1-c_p` (k=1) or `2-c_p` (k≥2).
The Euler factor is

  `F_c(s) = ∏_p (1 - c_p x + x²)/(1 - x)`, where `x = p^{-s}`.

Write `c_p = 2cos θ_p`. Then `1 - c_p x + x² = (1 - e^{iθ_p}x)(1 - e^{-iθ_p}x)`. In FTN's birth
update, `x` is the dilation `G ↦ G(N/p)`. So each center's arrow is a product of two
counter‑rotating first differences. The original rule, θ=0, is the point where the two roots
coincide: the arrow is `(1-D_p)²`, a Jordan block. Both phenomena below come from how the
interpolation leaves this degenerate point.

## 1. Mechanism A: constant angles cannot interpolate (an obstruction)

**Claim [std + paper].** For a constant trace `c_p ≡ c`,
`F_c = ζ(s)^{1-c} H_c(s)` with `H_c = ∏(1-cx+x²)(1-x)^{-c}`, which converges absolutely for
Re s > 1/2. By Selberg–Delange,

  `G_c(N) = N (log N)^{-c} [H_c(1)/Γ(1-c) + O(1/log N)]`.

`1/Γ(1-c)` vanishes exactly when c is a positive integer. Inside `[−2,2]` the only integer
traces with zero main term are **c = 1 and c = 2**. For every non‑integer c in (1,2), G_c has
order exactly `N/(log N)^c`, which is far above `N^{1/2+ε}`.

**Consequence.** No argument that keeps a bound of `O(N^{1/2+ε})` along a path of constant traces
from c=1 (the powerful-number count, about 2.17√N) to c=2 (Mertens) can work. The bound is false
at every interior point. Near c=2 the obstruction is `G_{2-η}(N) ≈ -η·N/log²N`, which is not
uniform in N. This independently explains the earlier "c=1→2 interpolation barrier". The
earlier argument was model-written and unaudited; this explanation rests on a standard theorem.
The cause is that `ζ^{1-c}` has branch points at s=1 and at every zero for non-integer c.

**Evidence [run]** (`scripts/exp1_uniform_trace.py` → `outputs/exp1_uniform_trace.txt`, N ≤ 10⁶):

| c | G_c(10⁶)/√N | 3-term Selberg–Delange/√N |
|---|---|---|
| 1 | 2.03 | 0 (powerful numbers) |
| 1.25 | −19.67 | −19.22 |
| 1.5 | −14.57 | −13.16 |
| 1.75 | −4.86 | −4.18 |
| 1.9 | −1.08 | −1.04 |
| 2 | 0.212 (M(10⁶)=212) | 0 |

The growth of `G_c/√N` for non-integer c matches the predicted main term.

## 2. Mechanism B: arithmetic angles θ_p = t·log p (the main idea)

Choose the angle of center p to be its log-clock phase: `c_p = p^{it} + p^{-it} = 2cos(t log p)`.
These traces are real and lie in [−2,2]. So the audited birth update and the mass identity apply
unchanged, and the masses `∏ k(2-c_p) = ∏ 4k·sin²(t log p/2)` are ≥ 0.

**Identity [paper; run check].** The local factors multiply to

  `F_t(s) = ζ(s) / (ζ(s-it) ζ(s+it))`,  equivalently `f_t = 1 * μ_{it} * μ_{-it}`, where `μ_a(n)=μ(n)n^a`.

t=0 recovers `1/ζ`, which is FTN's walk. `exp0_identity_check.py` confirms the convolution and
mass identities for n ≤ 3000 and four values of t (max error 3e-13, minimum mass 0).

Unlike constant angles, this family stays **meromorphic**. Its Perron main term is
`N/|ζ(1+it)|²`. The key feature is what a zero does:

> If `ζ(β+iγ)=0` (order m), then at `t=γ` **both** `ζ(s+iγ)` and `ζ(s−iγ)` vanish at the **real**
> point `s=β`. For real s the series is `F_γ(s) = ζ(s)/|ζ(s+iγ)|²`, and `ζ(s)<0` on (0,1).
> So the zero becomes a real pole of even order 2m with **negative** coefficient
> `ζ(β)/|ζ^{(m)}(ρ)/m!|²`.

Rotating each center by its log‑clock phase therefore turns an oscillating zero contribution into
a **signed, non‑oscillating debt** in the walk. In ± language, a zero at ordinate γ makes the
γ-rotated walk drift below its trend by about `N^β log N`.

**Proposition B1 [paper, unaudited; uses Landau's theorem [std]].** Fix a real t ≠ 0 and
σ ∈ [1/2,1). Suppose `G_t(N) ≥ N/|ζ(1+it)|² − C·N^σ` for all N ≥ 1. Then ζ has no zero
`β+it` with `β>σ`.

*Proof sketch.* Let `E(x) = G_t(⌊x⌋) − Ax` with `A=|ζ(1+it)|^{-2}`, and set

  `Φ(s) = ∫₁^∞ (E(x)+Cx^σ)x^{-s-1}dx = F_t(s)/s − A/(s−1) + C/(s−σ)`  for Re s>1.

The integrand is ≥ 0. On the real axis, Φ is singular in (σ,∞) only at real parts of zeros with
ordinate ±t. The point s=1 is removable, because t≠0 and the residue matches A. Let β* be the
largest such real part and assume β* > σ. Landau's theorem says the abscissa of convergence is a
real singularity, so it equals β*, and Φ(s) ≥ 0 for real s > β*. But as s↓β* we have
`F_t(s)/s = ζ(s)/(s|ζ(s+it)|²) → −∞`, while the other two terms stay bounded. That is a
contradiction. ∎

**Corollary [paper + std].** RH ⇔ for every real t≠0 and ε>0 there is C with
`G_t(N) ≥ N/|ζ(1+it)|² − C N^{1/2+ε}`. The ⇐ direction is B1. The ⇒ direction is the standard
Perron bound under RH (|1/ζ| ≪ T^ε for σ>1/2), which gives two-sided bounds; I did not re-derive it.
So the missing FTN bound becomes a **one-sided, per-angle lower bound**.

**Honest calibration.** One-sidedness does not add logical strength. Already at t=0, Landau plus
`ζ(s)≠0` on real (0,1) shows that `M(N) ≥ −C N^σ` excludes zeros with real part > σ (a classical
style of argument; source not checked). What B adds is a *local, sign-definite* mechanism: each
zero is detected at its own angle as a real pole of known negative sign, not through continuation
past complex singularities. This is a structural lever and a numerical instrument, not a shortcut.

**Evidence [run].**
- `exp2_arithmetic_angle.py B` (N=10⁶). At t=γ₁ the measured `G−main = −70996.7`. The predicted
  double-pole term `√N(a(2log N−4)+2h′(½))`, with a=−2.3213, is −71089.0 (ratio **0.999**).
  At t=γ₂ the ratio is **0.994**. Moving t by +0.5 shrinks the deviation about tenfold
  (−6.9√N and −2.2√N).
- `exp3_drift_profile.py`. At t=γ₁, the ratio of measured to predicted drift stays within
  0.98–1.04 for every N from 10³ to 10⁶, with a steady −40√N → −71√N descent. Over the same range
  `M(N)/√N` oscillates in [−0.23, 0.32].
- `exp2_arithmetic_angle.py A` (N=10⁵, t∈[10,40], step 0.05). The only local minima of
  `(G−main)/(√N log N)` below −1 are at t = 14.15, 21.00, 25.00, 30.45, 32.95, 37.60. The first
  six zero ordinates are 14.13, 21.02, 25.01, 30.42, 32.94, 37.59. All six are found and there are
  no false dips at this threshold.

An on-line zero gives a drift of about `−2|a|√N log N`. So the bound in the Corollary genuinely
needs the ε (or a log): a lower bound `−C√N` with no log fails at t=γ₁. The Perron expansion
behind this assumes a simple zero and the usual truncation; the numerics support it.

## 3. Mechanism C: why mass positivity alone cannot work (a barrier)

The masses `1*f_t ≥ 0` have series `ζ(s)²/(ζ(s−it)ζ(s+it))`. At t=γ an off-line zero produces a real
pole there too, but its coefficient is `ζ(β)²/|ζ'(ρ)|² > 0`, which has the *same* sign that
positivity allows. **[paper]** So nonnegative FTN masses (for any trace with |c_p|≤2) are
unconditional facts that cannot see zeros. The useful sign comes from the single extra factor
`ζ(s)` with `ζ<0` on (0,1): it separates the spin walk from its mass walk. Any proposed
"positivity ⇒ RH" route has to use the spin walk itself, not the divisor masses.

## 4. Mechanism D: expanding around t=0 is RH-hard term by term (a barrier)

**[paper]** f_t is even in t, and `F_t = ζ^{-1}·(1 + t²(ζ'/ζ)′ + O(t⁴))`, where
`(ζ'/ζ)′ = Σ Λ(n)log n·n^{-s}`. So `½∂²_t G_t(N)|_{t=0} = Σ_{n≤N}(μ * Λlog)(n)`, which is again a
Mertens-type sum. The Taylor coefficients at the Jordan point carry no free information. This
matches the "polynomial expansion barrier" the brief mentions, for this family as well.

## 5. Proposed next steps, ordered by value

1. **[proposed, Lean]** Formalize the Euler-product identity `f_t = 1*μ_{it}*μ_{-it}` as a
   pointwise multiplicative identity in an isolated module (finite and elementary; the audited
   `TraceMass` machinery should adapt). Proposition B1 needs Landau's theorem for Mellin
   transforms of nonnegative functions. I did not check whether Mathlib has it, and this is the
   main formalization gap.
2. **[proposed, math]** Find a one-sided mechanism for `G_t − main` that is uniform near t=γ. A
   natural candidate is to average over t with a nonnegative kernel w. That gives
   `Σ μ(a)μ(b) ŵ(log a/b)⌊N/ab⌋`, a quadratic form in μ that is positive-definite in (a,b) but
   coupled through `⌊N/ab⌋`. Its Mellin side is `ζ(σ)∫w(t)|ζ(σ+it)|^{-2}dt`, which connects it to
   mean values of `1/|ζ|²` (from memory; not source-checked). Exact missing step: decouple `⌊N/ab⌋`
   without losing positivity.
3. **[proposed, numerics]** Measure the double-pole coefficient against `ζ(1/2)/|ζ'(ρ_k)|²` for
   k ≤ 20 at N=10⁶ (a sharper detector test), and test whether B's sign lever survives Dirichlet
   twists using FTN's χ phase (`ζ → L(s,χ)`; real-ness needs `c_p = χ(p)p^{it}+conj`).
4. **[proposed]** GL₂ analogue: c_p = normalized Hecke eigenvalues gives `ζ/L(f)`. The sign
   lever needs the twisted traces to stay real, which fails in general. Record this as an open
   design question.

## 6. Limitations and source assumptions

- Selberg–Delange, Landau's theorem, the Perron bound under RH, `ζ<0` on (0,1), and the
  mean-value remark are quoted from memory with no source check. I make no novelty claim: shifting
  by a zero ordinate and Landau-type sign arguments are plausibly classical.
- No Lean was run. No numpy is available (pure Python plus mpmath 1.4.1). All runs are
  deterministic with no seeds, and each takes under 10 s and well under 512 MB.
- Finite numerics (N ≤ 10⁶) are evidence about known zeros, not about RH.
- The trace definitions are taken from the reference AUDIT.md; `FTN.lean` was read as reference
  only. No accepted theory was edited.

## Files

`scripts/tracecore.py` (sieve and trace spin), `exp0_identity_check.py`, `exp1_uniform_trace.py`,
`exp2_arithmetic_angle.py [A|B]`, `exp3_drift_profile.py`. Outputs are in `outputs/`.
