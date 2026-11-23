# 073 — The mirror: what only home has

072 ended with this: home's energy equals the average energy, every averaging argument proves
it for almost every turning and misses home, and the one property only home has is the mirror
s ↔ 1 − s. This step writes the mirror in N1 and sees what it does.

Notation marked [provisional] is from 072.

## N1 statements

1. **The mirror comes from the chain, not from merging.**
   - **The chain sum.** Add e^(−π n² x) over every whole step n of the chain (negative and
     positive). Call it θ(x). It obeys θ(1/x) = √x · θ(x).
   - **Analytic interpretation.** This is Poisson summation on the agreeing line: a property of
     counting by +1, not of merging.
   - **From θ to ζ.** Read with a complex spin [provisional], θ gives home's state completed at
     the one place that is not a prime center, the infinite place:
     ξ(s) = π^(−s/2) Γ(s/2) ζ(s), and ξ(s) = ξ(1 − s).
   - **Record.** θ(1/x) = √x θ(x) to 15 digits at x = 0.3 and x = 2.
2. **The Gaussian is its own mirror.** At the infinite place, e^(−πx²) is its own Fourier image.
   - **Record.** Its image at 0.7 is 0.214513973061, exactly e^(−π·0.49).
   - **The same Gaussian twice, as an observation.** The physics spin law (numerics 002) gets a
     Gaussian as the limit of almost every turning (the central limit theorem). Here the
     Gaussian is the self-mirror at the infinite place.
3. **Mirror without placement does not give RH.**
   - **The function.** Davenport–Heilbronn: a mix of the two L-functions modulo 5 that keeps the
     mirror (|Λ(s)| = |Λ(1−s)|, checked to 10 digits).
   - **No placement.** Its coefficients are not a turning of placement: a(2)a(3) = −0.0807, but
     a(6) = 1.
   - **Record.** It has a zero at 0.808517182457 + 85.6993484854i, right of ½. Its mirror zero is
     at 0.191482817543 + 85.6993484854i.
4. **Placement without the mirror does not give RH either,** but for the opposite reason. Almost
   every turning (072, statement 2) has no zeros right of ½ and no mirror. So there is nothing to
   prove about it, and it is not ζ.
5. **The mirror fixes the product; RH says the split is even.**
   - **The pair.** A zero at β + iγ comes with its mirror at 1 − β + iγ.
   - **The product.** In home's walk (072) they drift by x^(β−σ) and x^(1−β−σ). The product is
     x^(1−2σ), exactly the energy of almost every turning.
   - **Record, with the Davenport–Heilbronn pair at x = 10⁸, σ = 0.75.** The drifts are 2.94 and
     3.4×10⁻⁵. Their product is 10⁻⁴ = x^(1−2σ). An even split would be 0.01 each.
   - **So with the mirror, an upper bound is enough.** If home's energy is at most the average
     energy, both members of every pair are at most x^(½−σ). Since their product is fixed, both
     equal it, and β = ½.

## The narrowing

- **Two structures meet only at home.**
  - **Placement (merging)** gives the energy law: almost every turning has the average energy.
  - **The chain (+1)** gives the mirror: products of pairs equal the average energy.
- **Neither is enough alone.**
  - **Placement alone** (statement 4) has no mirror, and it is not ζ.
  - **The mirror alone** (Davenport–Heilbronn) has zeros right of ½.
- **Where they meet.** They meet on the agreeing line (066), the one line where counting and
  composition agree. 066 also noted that +1 is not a move on flowers.

**RH, in N1 words:** on the agreeing line, the chain's mirror and placement's energy law hold
together. Home's energy is then at most the average, and the mirror makes it exactly the average.

**Where Near's Hypothesis enters (heuristic, not a proof).**
- **The heuristic.** If walking the line back (factoring) is hard, then +1 and merging look
  independent of each other. Independent structures would give home the average energy.
- **The status.** This is the Möbius randomness principle in N words. Green's result, that μ
  is orthogonal to bounded-depth circuits, is a proved case for weak observers. RH needs it
  against the time turns `↺(iτ)`, at square-root rate.

## Stuck

1. **Home's energy at most the average.** It is not proved, and averaging cannot prove it (072).
   It is the remaining content of RH.
2. **The infinite place has no flower.** The completion π^(−s/2)Γ(s/2) is not a prime center.
   N1 needs a word for it: the Gaussian, or the chain's own mirror.
3. **+1 against merging.** "Independent" has no N1 statement. Near's Hypothesis would have to
   become one: something like "no short placement record walks the line back".

## Status

- **N1 statements.** Mirror, pair product, narrowing.
- **Declared analytic interpretations.** Poisson summation, Fourier, the Davenport–Heilbronn
  function.
- **Records.** `mirror.py` / `mirror.txt`.
- **Provisional notation.** From 072.
- **No Lean.** None.
- It sharpens the target to one inequality, "home's
  energy is at most the average", and to where it must come from: +1 and merging meeting on the
  agreeing line.
