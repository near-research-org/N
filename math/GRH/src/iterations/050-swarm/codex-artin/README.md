# Artin: localizing the medium-factor obstruction

**Proved in Lean; no new density estimate or Artin/RH proof.**

An eligible prime p has 2 nonsquare modulo p and no odd prime q ≤ y dividing p−1,
as in 042. This front additionally uses p ≡ 3 mod 8.

`RoughCofactor.lean` proves:

- Every failing prime digit q has a second rough cofactor m:
  `p−1 = 2qm`, with `q > y`, `m > y`, m odd, and `p | 2^m + 1`.
  Every prime factor of m is also larger than y.
- The remaining digit range is exactly
  `y < q ≤ (p−1)/(2(y+1))`, with the original modular-power obstruction.
- Failure requires `p−1 ≥ 2(y+1)^2`. Below this threshold, 2 has full order.
- If `y ≥ 1` and `p−1 < 2(y+1)^3`, every failure has
  `p−1 = 2qr`, with q and r prime and larger than y.

In glyph terms: a bad digit needs another nontrivial word beside it; eliminating
all small glyphs forces both pieces to be large. Below the cubic threshold, the
two pieces are each single glyphs.

`SemiprimeCriterion.lean` shows that when `p−1 = 2qr`, two distinct prime digits
q and r cannot both fail. Their simultaneous failure would force the order of
2 to divide 2, hence p to divide 3. The remaining failure is an exclusive choice,
not the absence of failure.

The exact counterexample `683 = 2·11·31 + 1` is also Lean-checked: it is eligible
at y=10, but the 31 digit fails because `2^11 + 1 = 3·683`; the 11 digit does not
fail. Thus even a two-glyph rough odd part does not force full order.

## Where it stops

These are pointwise reductions. They do not show that the remaining bad primes
are sparse. The progression construction in 042 produces arbitrarily large p
for each fixed y; it does not give primes below the quadratic or cubic thresholds
above. Thus the finite thresholds cannot be used to infer infinitely many
primitive-root primes.

The next concrete target is an upper bound for the primes
`p = 2qr + 1` in the eligible family satisfying `p | 2^r + 1`, uniformly in the
medium range of q. A count smaller than the available prime family, combined
with 042's large-factor bound, would be genuine analytic progress. No such count
is proved here.

## Verification

Run `./build.sh` in this folder. It checks the retained 042 dependency and both
new files from source using Lean 4.34.1. All outputs stay in `build/` here.
Printed theorem axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry` is used. `ARTIN_SLICE` and `ARTIN_LEAN` override tool locations.

## Status

Historical Lean verification of rough-cofactor and semiprime criteria,
including the stated counterexample. The required density estimate and
Artin remain unproved; this front is wrapped up.
