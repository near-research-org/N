# 052 — One side of the seed is enough

The melon seed: pinch from one side hard enough, and the structure supplies the
other side. Classically this is Landau's theorem. A **one-sided** walk bound already
implies RH:

  L(N) ≤ C·N^(1/2+ε) for every ε  ⇒  RiemannHypothesis.

No lower bound is needed. Positivity of the gap C·x^a − L(⌊x⌋) does the rest.

## Proved (standard axioms only, `./build.sh <file>` after 047's build)

| file | theorem | content |
| --- | --- | --- |
| [Eta.lean](Eta.lean) | `eta_differentiableOn`, `eta_real_pos` | The ◆-paired series η(s) = Σ_m ((2m+1)^(−s) − (2m+2)^(−s)) is holomorphic on Re s > 0 and positive on the real axis. |
| [EtaZeta.lean](EtaZeta.lean) | `eta_eq_zeta`, **`riemannZeta_real_ne_zero`** | η = (1 − 2^(1−s))·ζ, and **ζ(σ) ≠ 0 for 0 < σ < 1**. This is ◆-alternation (050-swarm/beurling) as a theorem. |
| [WalkSeries.lean](WalkSeries.lean) | `LSeries_seeThrough`, `LSeries_liouville_mul_zeta` | The see-through words' series is ζ(2s), so (Σλ(n)n^(−s))·ζ(s) = ζ(2s). This is the fold (041) read as a Dirichlet series. |
| [MellinWalk.lean](MellinWalk.lean) | `gap_mellin` | ∫₁^∞ (C·x^a − L(⌊x⌋))·x^(−s−1) dx = C/(s−a) − (Σλ(n)n^(−s))/s. |
| [OneSided.lean](OneSided.lean) | **`one_sided_implies_RH`** | LandauLemma → MellinHolomorphy → OneSidedWalkBound → RiemannHypothesis. |

`one_sided_implies_RH` takes two classical analytic lemmas as hypotheses:

- `LandauLemma`: a non-negative function's Mellin transform keeps converging up to its
  first real singularity;
- `MellinHolomorphy`: a Mellin transform is holomorphic where it converges absolutely.

Both were completed in [codex-landau/Landau.lean](codex-landau/Landau.lean).
[OneSidedFinal.lean](OneSidedFinal.lean) supplies them through
`landauLemma_holds` and `mellinHolomorphy_holds`, giving
`RH_of_oneSided_walk : OneSidedWalkBound → RiemannHypothesis`.
The one-sided walk bound remains the hypothesis; it is not proved here.

## How the argument goes

1. **The gap is non-negative.** If L(N) ≤ C·N^a, then f(x) = C·x^a − L(⌊x⌋) ≥ 0.
2. **Its transform is explicit.** F(s) = C/(s−a) − ζ(2s)/(s·ζ(s)). The fold gives
   the ζ(2s).
3. **Landau.** F converges up to its first real singularity σc. The real axis right
   of a is clear: ζ(σ) ≠ 0 on (0, 1) by ◆-alternation, ζ(σ) ≠ 0 for σ > 1, and the pole
   at 1 is regularized. So σc ≤ a.
4. **The zero becomes a contradiction.** F is holomorphic on Re s > a. By the
   identity theorem, s·(s−1)ζ(s)·F(s) = C·s(s−1)ζ(s)/(s−a) − (s−1)ζ(2s) there. A zero ρ
   of ζ would force ζ(2ρ) = 0 with Re 2ρ > 1, which is impossible.
5. **Then RH.** Let a → 1/2, then reflect (047).

## Why this matters for N

- **The target is now one-sided.** The direction walk already leans down: the
  see-through words give it a main term of about −0.69·√N (046), and it was positive
  only once below 10⁷. The side we must hold is the side the squares already push
  against.
- **Two N laws do real work.** ◆-alternation clears the real axis (step 3), and the
  fold supplies ζ(2s) (step 2). Neither is composition-only bookkeeping.
- **What it is not.** Pólya's stronger L(N) ≤ 0 is false (near 9·10⁸); that is why
  the C·N^ε room is there. Under the linear-independence conjecture, even
  L(N) ≤ C·√N fails, so the ε cannot be dropped.

## Status

Historical Lean verification of `RH_of_oneSided_walk`, with the two Landau
analytic lemmas discharged and standard axioms only. The remaining premise
is `OneSidedWalkBound`; no walk bound or unconditional RH proof is supplied.
