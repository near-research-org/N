# 051 — Harmonic analysis in N: the chain's periodicity laws

## Why here

The swarm (050) found that every composition-only law holds in every Beurling
system, including systems where RH is false (050-swarm/beurling, Lean). The first
chain law that those counterexamples break is a periodicity law: ◆-alternation.
Periodicity is what waves are made of, so harmonic analysis enters N exactly here.
This is also where the old rings τp went when N1 moved to pure glyphs.

## Proved ([Periodicity.lean](Periodicity.lean), standard axioms)

- `period_law`: among any p consecutive words on the chain, exactly one is a
  multiple of p. This is ring τp, restated as a law of 𝒩.
- `period_law_pow`: the same for the k-fold repeats p^k.
- `diamond_alternation`: W contains ◆ ⇔ 𝒩W does not.

## The road, step by step

1. **The finite rings.** One periodicity law per glyph. Together they make the
   profinite ring Ẑ (all rings at once).
2. **The infinite gear.** The chain's own size (the real line) is the last place.
   Together, finite rings × the infinite gear = the adeles.
3. **Poisson summation on that product** gives the functional equation s ↔ 1 − s
   (Tate's thesis). That is the self-duality the mirror agent found for the fold's
   theta function, which composition alone cannot supply.
4. **The waves.** The explicit formula writes the walk as one wave per zero ρ with
   amplitude N^(Re ρ). The mirror agent's check: 100 zeros reproduce a piece of the
   walk to 4 decimals. RH says every wave has amplitude √N.
5. **Positivity.** Weil's criterion: RH ⇔ a quadratic form built from the Fourier
   transform (step 3) and the primes (step 1) is ≥ 0 for every test function.
   Connes' program reads it as positivity on the adele class space.

## What this is, honestly

- **Steps 1–3 are classical** (Tate, 1950). Serializing them makes N's harmonic
  structure explicit and native, but it does not prove anything new by itself.
- **Step 5 is the open kernel, in a new shape.** Cancellation (the walk is small)
  becomes positivity (a form is ≥ 0). Partial results exist: positivity is known
  for test functions supported on small intervals, the archimedean case
  (Connes–Consani). The support size is a dial, like θ: RH ⇔ positivity for every
  support.
- **N's candidate contribution.** Positivity is what squares give, and squares are
  the see-through words, the only thing that survives the fold. The question for
  step 5: does the fold/stacking structure write Weil's form as a sum of squares,
  or show exactly where it cannot be?

## Next

Compute Weil's quadratic form numerically for test functions of growing support,
split it into the prime (glyph) side and the archimedean (chain) side, and check
whether the see-through structure organizes its positive part.

## Status

Historical Lean verification of period and alternation laws. The harmonic
roadmap is classical prose; the needed positivity bound remains open.
