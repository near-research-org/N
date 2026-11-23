# 057 — e, ln, π in glyph N (no priors)

The chain side of Weil's inequality (the archimedean term: Γ, π, log) was the last part
of the kernel written with imported constants. Each constant is now a theorem about
glyphs, the chain and see-through words (Lean, standard axioms; `./build.sh <file>`).

| constant | N meaning | theorem |
| --- | --- | --- |
| **ln** | The only way to turn composition into addition that never decreases along the chain (Erdős 1946): f(mn) = f(m) + f(n) and monotone ⇒ f = (f(◆)/log 2)·log. | [LogChain.lean](LogChain.lean) `additive_monotone_eq_log` |
| **e** | The unique base in which the size-weighted glyph count keeps pace with the chain: Σ_{p≤x} log_b p ~ x ⇔ b = e (prime number theorem, from PrimeNumberTheoremAnd). | [EGlyphBase.lean](EGlyphBase.lean) `e_is_the_glyph_base` |
| **π** | The self-duality constant of the see-through words: Θ(t) = Σ_{n∈ℤ} e^(−πn²t) = 1 + 2Σ_{m≥1} e^(−π·mm·t) satisfies Θ(1/t) = √t·Θ(t). This is Poisson summation on the chain, and the source of ζ's functional equation (Riemann). | [PiSeeThrough.lean](PiSeeThrough.lean) `seeTheta_self_dual` |
| **τ = 2π** | The full turn, converting log-scale into frequency. A window's horizon is T* = τ·e^S. | — |

## What this changes

The kernel in positivity form now reads entirely in N:

> the energy of the see-through words' self-duality (the chain side, built from Θ, hence
> from π and ln) is never exceeded by the energy of composing with glyphs (the glyph side,
> Σ Λ(n) n^(−1/2) g(log n)).

The see-through words appear on both sides: as the fold's survivors (041) and as the
self-dual generating function that produces Γ(s/2)π^(−s/2).

## The chain side is see-through self-duality ([ChainSide.lean](ChainSide.lean))

- `gammaR_eq_mellin_see`: Γ_ℝ(s) = π^(−s/2)Γ(s/2) is the Mellin transform of the first
  see-through word's Gaussian e^(−πt).
- `mellin_seeThrough_word`: each see-through word m·m transforms to Γ_ℝ(s)·m^(−s).
- `completedZeta_eq_sum_seeThrough`: the completed zeta Λ(s) is the sum, over all
  see-through words, of their Mellin transforms (Re s > 1).
- `logDeriv_gammaR`: Γ_ℝ′/Γ_ℝ = −(log π)/2 + ψ(s/2)/2.
- `chain_density_eq`: the chain density of Weil's form, Re ψ(1/4 + it/2) − log π, equals
  2·Re (Γ_ℝ′/Γ_ℝ)(1/2 + it).

## The kernel in N alone ([../053-prover/SeeThroughKernel.lean](../053-prover/SeeThroughKernel.lean))

- `chainDensity` is defined from the see-through Mellin transform only.
- `chainDensity_eq` proves it equals the classical archimedean density.
- `SeeThroughKernel` states positivity at every window, with the chain side built from
  see-through words and the glyph side from glyph words.

The prover's derivation `fromSeeThrough` has two holes: Weil's criterion in frequency
form (classical, not yet in Lean) and the kernel itself.

## Status

Historical Lean characterizations and chain-density identities. The
frequency-form Weil criterion and all-support kernel positivity remain
holes in [053](../053-prover/README.md); no RH proof follows here.
