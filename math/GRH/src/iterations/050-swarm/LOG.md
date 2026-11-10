# 050 swarm log

Record to beat: **0.874957019** (Liu). Goal: RH. Split: about half the agents aim
at the record (exploit), the rest follow curiosity (explore). "Lean ✓" means I
rebuilt the result from source and the axioms are standard.

## Landed

| agent | track | result |
| --- | --- | --- |
| claude-main | exploit | The method has two walls. Wall 1 is the count, binding only on δ ∈ [0.37, 0.41], x ≈ 1/2. Wall 2 is the low zero class: it caps the prime length at ℓ ≤ 1/5, giving the floor 13/15. Forbidding saturated prime sums is a dead lever, because the zero itself saturates them. |
| split | exploit | The two detectors are less often large together than independence predicts, by a constant factor, not by a power of q. Sharp lever: a mixed moment Σ\|M·S\|² ≪ U^(1+θ'(s−1)) with θ' ≤ 0.83 beats the record. In the proxy the off-diagonal is about 0, but θ' = 0 would imply the density hypothesis. → offdiag |
| parity | explore | Lean ✓ (9 theorems): L² = N + 2Σ corr_h·(N−h); window variance ~ H for fixed H (shift law); Matomäki–Radziwiłł L¹ bound; a uniform shift law with exponent β gives walk exponent (1+β)/2. Gap: per-shift bounds stop at 3/4, and RH needs cancellation across shifts, which is the walk restated. |
| mirror | explore | Lean ✓ (13 theorems): the hyperbola/mirror identities at ⌊√N⌋; S(U) = Σ_{d≤U} μ(d)⌊U²/d⌋ ≪ U^(3/2+ε) ⇒ RH (μ is needed only below √N). The mirror is exponent-neutral, and the content sits in m(√N). → freq |
| liu-lean | exploit | The public repo `Slightly-improved…` formalizes only B_alg = 0.874957070. The newer repo `Improved-zero-free…` has the cubic (`CombineV22.zeta_nonzero`). |
| beurling | explore | Lean ✓ (4): the fold and the stacking hold in every Beurling system. There are explicit Beurling systems with zeros at 0.8 and 0.9 whose walk exponent equals the zero. The first chain law they break is **◆-alternation** (W contains ◆ ⇔ 𝒩W does not), which forces ζ = η/(1−2^(1−s)): no real zeros in (0, 1), and the source of the walk's negative lean. The shift law and RH are independent across Beurling systems. → 051 harmonic |
| nyman | explore | Lean (9): exactness on the chain forces Möbius; Σλ(k)⌊n/k⌋ = ⌊√n⌋; the exact error in glyph terms. Negative: no glyph-motivated coefficients beat Möbius. d_N²·log N stays in [0.044, 0.048], close to Burnol's constant. |
| tuples | explore | Lean (3, isolation): any involution of 1..N that only adds or removes glyphs fixes about (N/2 log N) words, so tuples never beat single words. An involution reaching \|L\| needs size-aware moves (chain steps of length ≤ 5 suffice up to 10⁷), but describing and counting it is a Hall condition that contains RH. |
| inventor | explore | Lean (10): the **split fold** λ_A * λ_{Aᶜ} = see-through words for any glyph set A. The walk's √N oscillation lives in the pointwise product of two zero-free halves. A new reformulation: the level polynomial P_N(z) = Σ z^Ω(n) has a root z_N ≈ −1, and RH ⇔ \|z_N + 1\| ≪ N^(−1/2+ε). Rotations mod k ≥ 3, entropy and smooth walks all reduce to known facts. |

## Running

| agent | track | question |
| --- | --- | --- |
| liu-import (me) | exploit | Building Liu's 580k-line proof against our slice, to get the record as a glyph theorem (leftover^(2975k) ≤ D·N^(2603k+1)). |
| freq | explore | Which frequencies h carry the walk in Σ μ(d)ψ(N/d). |
| Codex | explore | Wrapping up hyperbola-lean and Artin. |

Stopped by Pedro (usage): offdiag, esave, scout, and Codex's split-theory and scoreboard. Swarm mode ended; back to one thread at a time (051).
