# 063 — Connes' semilocal trace formula: the glyphs as vanishing conditions

Connes' semilocal trace formula (1999) replaces the adele class space by a finite piece
X_S = A_S / O_S^*: the archimedean place plus the glyphs p ∈ S, divided by the group of
words in those glyphs. On L²(X_S) the scaling action has a trace, and the trace formula
produces exactly one local term per place: the chain side for ∞ and the glyph term
log p Σ_k p^(−k/2)(…) for each p ∈ S. These are the semilocal Weil forms W_k of 062.

Connes–Consani (arXiv:2006.13771) found the root of archimedean positivity: a positive
trace on the **Sonin space** (functions vanishing on [0, 1] whose Fourier transform also
vanishes on [0, 1]), plus a small correction,

  Son_∞ = W_∞ + E   (their Theorem 4.7),   Son_∞ ≥ 0.

Connes–Consani–Moscovici (arXiv:2310.18423, Theorem 4.6) construct the semilocal Sonin space
Sonin_S = T_S · Sonin_∞, with T_S = Π_{p∈S} (1 − p^(−1/2) ϑ(p)). This note puts those
spaces in one closed form, tests them numerically, and records what Codex proved alongside.

## 1. The Sonin spaces are Toeplitz kernels of the scattering phase (exact)

Write x = e^u, φ(x) = x^(−1/2) h(u), ĥ(s) = ∫ h(u) e^(−isu) du. Then φ = 0 on [0, 1] means ĥ
lies in the Hardy space H² of the lower half-plane. Tate's local functional equation turns
the Fourier transform into (Fφ)^(s) = γ(−s) ĥ(−s), γ(s) = Γ_R(1/2 + is)/Γ_R(1/2 − is). Hence

  Sonin_∞ = H² ∩ Θ_∞ H̄²,   Θ_∞(s) = Γ_R(1/2 − is) / Γ_R(1/2 + is),

the kernel of the Toeplitz operator with symbol Θ̄_∞. T_S acts as multiplication by
m_S(s) = Π (1 − p^(−1/2−is)), which is bounded and invertible on H². Therefore

  **Sonin_S = H² ∩ Θ_S H̄²,   Θ_S(s) = Π_{v∈S} L_v(1/2 − is) / L_v(1/2 + is),**

with L_∞ = Γ_R and L_p(z) = (1 − p^(−z))^(−1). Θ_S is the semilocal scattering phase, the
ratio of the local factors across the critical line. Three facts follow.

- **Weil's symbol is its phase speed.** −(arg Θ_S)'(s) = 2θ'(s) − 2 Σ_{p∈S} Σ_k log p p^(−k/2)
  cos(ks log p), which is exactly the integrand of Weil's form (055 `weilform`).
- **Inner ⇒ no correction.** If Θ_S were inner, Sonin_S would be the model space
  H² ⊖ Θ_S H², whose trace density is exactly −(arg Θ_S)'. Then Son_S = W_S and Weil's form
  would be a positive trace. **E_S measures how far Θ_S is from inner.** Θ_S is not inner. It
  has poles in the half-plane at s = −i(1/2 + 2k) (from Γ) and on each glyph's dual lattice
  s = 2πm/log p − i/2. These are the ring frequencies of 059 §3, at depth 1/2, which is
  the distance from Re z = 1 to the critical line.
- **Glyphs are vanishing conditions.** With r = p^(−1/2) and w = p^(−is), the glyph factor
  is w / b(w), where b(w) = (w − r)/(1 − rw) is the Blaschke product over p's dual lattice.
  Multiplying by the unimodular B_S = Π_p b(p^(−is)) commutes with scaling, and gives
  isometrically

    Sonin_S ≅ { g in S(1, 1/N_S) : ĝ = 0 at every point of every glyph's dual lattice },

  where N_S = Π_{p∈S} p and S(α, β) = {φ = 0 on [0, α], Fφ = 0 on [0, β]}.

In N: the semilocal Sonin space is the see-through Sonin space at the scale of the
primorial, cut down by one vanishing condition at each point of each glyph's ring. Weil's
glyph term is the Poisson mass of those ring points. E_S is the difference between that
mass and what the vanishing conditions actually remove.

The derivation uses only Paley–Wiener, Tate's local functional equation and CCM's
Theorem 4.6. It is written out here, not formalized.

## 2. Numerics (`prolate.py`, `boxsonin.py`, `semiform.py`, `converge2.py`, `zeros_view.py`)

**Archimedean check.** `prolate.py` rebuilds Connes–Consani's correction ε from the even
prolate functions of bandwidth 2π: λ_n = 0.9999714, −0.9794847, 0.5240859, … and ε'(1⁺) =
22.99648, matching their values. ε(ρ) ~ ρ^(−1/2)(1 − 0.32/ρ). The box computation of the Sonin
space (states in [1, X], compression eigenvalues > 1/2) reproduces their exact density
2θ' + ε̂ to 9·10⁻⁴ at X = 120. The density is ≈ 0 below t ≈ 10: the Sonin space has no
states there.

**The first glyph.** Remainder R = Q − Son on {F(i/2) = F(0) = 0}, minimum eigenvalue,
with exact shift overlaps, in two boxes (X = 120, N = 600 and X = 160, N = 800):

| support S | Weil Q | Q − Son_∞ | Q − Son_{∞,2} (X = 120) | Q − Son_{∞,2} (X = 160) |
| --- | --- | --- | --- | --- |
| 0.60 | 1.237 | +0.0027 (exact ε) | +0.0044 | −0.0032 |
| 0.75 (◆ has entered) | 0.974 | −0.196 | +0.0051 | +0.0032 |
| 1.00 | 0.862 | −0.468 | −0.0131 | −0.0136 |
| 1.40 | 0.0013 | −0.811 | −0.580 | −0.580 |

The boxes disagree at the 5·10⁻³ level at the smallest support: at S = 0.6 the archimedean
remainder is +0.0026 at X = 120 but −0.0047 at X = 160, against +0.0027 from the exact ε. So
signs below ~5·10⁻³ are not resolved there. Everything larger agrees between the boxes.

With the archimedean Sonin space, Connes–Consani's inequality breaks as soon as ◆ enters.
The semilocal space {∞, 2} absorbs almost all of ◆: the inequality still holds at S = 0.75
in both boxes, and at S = 1.0 it fails by only 0.013. It is not a proof mechanism by
itself past S ≈ 0.8.

**More places.** ‖E_S‖ = ‖Son_S − Q‖ on {F(i/2) = 0} decreases at every support as
places are added. It decreases slowly. Both boxes agree to 3 digits; X = 120 shown:

| support | {∞} | {∞,2} | {∞,2,3} | {∞,2,3,5} | {∞,2,3,5,7} |
| --- | --- | --- | --- | --- | --- |
| 0.6 | 0.361 | 0.333 | 0.303 | 0.303 | 0.295 |
| 1.0 | 0.788 | 0.585 | 0.563 | 0.524 | 0.499 |
| 1.8 | 1.412 | 1.187 | 1.041 | 0.940 | 0.880 |

The sign of R_S is mixed. At small support, extra places make it slightly negative
(−0.023 at S = 0.6 with {∞,2,3,5,7}). At S = 1.8 it improves from −1.07 to −0.25.

**The Sonin density sits on the zeros.** ![density](sonin_density.png)

As places are added, κ_S develops peaks at the zeros of ζ. Below, "peak ratio" is κ_S at
the zeros divided by κ_S midway between consecutive zeros, for t ≤ 102. "Correlation" is
between the fluctuations of (1/2π)∫κ_S and S(T) = N(T) − θ(T)/π − 1.

| S | {∞} | {∞,2} | {∞,2,3} | {∞,2,3,5} | {∞,2,3,5,7} |
| --- | --- | --- | --- | --- | --- |
| peak ratio | 0.99 | 1.20 | 1.58 | 2.15 | 2.95 |
| correlation | −0.05 | +0.28 | +0.42 | +0.50 | +0.55 |

κ_S stays ≥ 0, while Weil's symbol for the same places goes down to −4.9. This is the
positive shadow of the partial Euler product: the same places, seen as a trace on a Hilbert
space.

## 3. Codex's proofs and the quadrature fix

Codex worked in this folder in parallel (`CODEX-RESULTS.md`, `CODEX-OPERATOR.md`,
`CODEX-SOURCE.md`). Both of its Lean files check with Lean 4.34.1 and standard axioms only:

- `SemilocalEnergy.lean`, `prime_deformation_angle`: deforming a state by one glyph,
  y = x − p^(−1/2)Ux, moves at most 1/p of its energy out of the old subspace:
  p‖(I − P)y‖² ≤ ‖y‖².
- `ShiftFiber.lean`, `exact_defect` and `defect_bound`: the exact finite geometric-sum identity
  behind the **interval model**. In a log-interval of length d, adding glyph p changes the
  trace density by exactly −2 log p Σ_k p^(−k/2) cos(kt log p) in the limit, with error
  O(e^(−d/2)). So a glyph's full Weil term is the relative trace of two positive
  projections, once there is room for its ring.

- `PoleCancellation.lean`, `weighted_pole_cancellation`: if a test f on [0, d] has zero pole
  integral ∫ e^(−v/2) f(v) dv = 0, then the all-integer chain sum Σ_{n ≤ e^u} n^(−1/2) f(u − log n)
  is at most ½ e^(−u/2) ∫ e^(v/2)|f' + f/2|. This uses Euler–Maclaurin from
  PrimeNumberTheoremAnd. It shows that the pole constraint is what kills the exponential growth
  of the boundary operator (`CODEX-MULTIPRIME.md`).
- `CODEX-MULTIPRIME.md` (on paper): for several glyphs, the boundary operator of the interval
  model has exact coefficients that are **truncated Möbius divisor sums**. The remaining
  estimate is a Möbius-sawtooth sum S(Y, X) = Σ_{a≤Y} μ(a)({X/a} − ½). A bound
  |S(Y, X)| ≤ C Y^(1/2+ε) uniform in X ≥ Y would already give the Mertens bound, i.e. RH
  (take X = lcm(1..Y)). `SawtoothReduction.lean` formalizes this (`uniform_sawtooth_implies_RH`,
  standard axioms; it imports 047's `WalkToRH`).
- `PhaseNormalization.lean` and `CODEX-RENORMALIZATION.md`: Codex's last step before it was
  stopped. Multiplying the phase by the common-pole factor leaves the positive trace unchanged
  (`phase_weighted_positive_trace_invariant`, standard axioms).

Codex also found a real error in my first semilocal runs. I had integrated the shifted states
with one Gauss rule across their jumps. With exact overlaps (`projection_probe.py`, now used
by `boxsonin.kappa`), the remainders moved by up to 0.008. All numbers above use exact
overlaps. One correction to Codex's threshold test: cutting the box states at eigenvalue
0.9999 instead of 0.5 throws away genuine low-frequency Sonin states. The archimedean density
is then off by up to 0.02 at t = 15, against 5·10⁻⁴ with the 0.5 cut. The 0.5 numbers are
the reliable ones.

## 4. What this says about RH

- **What would follow from convergence.** For a test f of support L, Weil(f) = W_S(f) for every
  S that contains the glyphs below e^(2L). Since Son_S(f) ≥ 0, if E_S(f) → 0 as S grows then
  Weil(f) ≥ 0, which is RH. Equivalently, the positive densities κ_S would converge weakly to
  2π Σ_ρ δ(t − γ_ρ). The figure looks like the start of that.
- **Raw convergence fails (Codex's audit, `CODEX-SONIN-COMPARISON.md`).** An external claim,
  which Codex audited at the level of mechanism but which is not independently verified, says
  Son_S(f) ≥ c_f √X/(log X)^(2k+2) for glyphs up to X. Here k is the order of vanishing of F
  at 0. So Son_S(f) → ∞ while Weil(f) stays fixed, and E_S(f) does not tend to 0. My five
  places cannot see this: the amplification at frequency 0, Π_p (1 − p^(−1/2))^(−2), is only 552
  at {2, 3, 5, 7}, and κ_S near t = 0 is still ≈ 0.
  - **In N terms (my reading):** every glyph's ring has its m = 0 point at s = −i/2. The finite
    Euler product Π_{p∈S} (1 − p^(−z))^(−1) has a pole of order |S| at z = 0. In the
    scattering phase this pole appears reflected, through the factors L_p(1 − z), at z = 1.
    ζ's own pole there is simple. (Codex corrected my first wording; `CODEX-RENORMALIZATION.md`.)
    Weil's symbol at t = 0 is driven to −2 Σ_p log p/(√p − 1) ≈ −4√X (exact, Codex). The
    positive trace cannot follow it there; it acquires states near frequency 0 instead.
  - **Consequence:** sending the positive Sonin part to all places does not work. A viable
    version must renormalize the shared pole, or keep the signed two-projection term.
- **Where E_S lives.** In the true Sonin space, the room at frequency t is about log(t/2π)
  (the phase-space region 1 ≤ x ≤ t/2π). So by the interval model, glyph p is reproduced
  only at t ≫ 2πp, and E_S sits at low frequencies: the shared pole at t ≈ 0 and t ≲ 2πp.
- **The open estimate is RH-strength.** In the interval model the boundary coefficients are
  truncated Möbius sums. The uniform square-root bound one would want there already implies
  the Mertens bound (`CODEX-MULTIPRIME.md`). The semilocal route, done this way, runs into the
  same wall as 047: the walk M(x).

## Honest status

- **Exact (on paper):** the Toeplitz-kernel form of Sonin_S, the phase-speed identity, the
  inner ⇔ E_S = 0 criterion, and the factorization through the glyph lattices.
- **Lean (Codex):** `prime_deformation_angle`, `exact_defect`, `defect_bound`,
  `weighted_pole_cancellation`, with standard axioms only (rechecked here).
- **Numerics:** exploratory double precision in a finite box. Archimedean accuracy is
  ~10⁻³ (X = 120) to 2·10⁻³ (X = 160); the semilocal values have no error certificate.
  `converge2_120.txt` and `converge2_160.txt` are the two boxes.
- The decrease of ‖E_S‖ over five places is
  real in the computation. If the audited lower bound holds, though, it reverses for
  larger glyph sets.
