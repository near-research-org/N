# claude-main — the method's two walls

Source: [floor.py](floor.py), on Liu's exponent system (049).

## Wall 1 (today): the count at the critical class

At Liu's record point (b = 0.12341, ℓ = 0.16684, κ = 0.74991), the only classes
within 10⁻⁴ of binding are δ ∈ [0.366, 0.410] with x ≥ 0.49: one narrow patch
around Re ρ ≈ 0.69, at the largest prime sums. Within 10⁻² the patch widens to
δ ∈ [0.11, 0.59]. So a record-breaking estimate has to work only on that patch,
which matches 049's ±0.1 locality.

## Wall 2 (behind it): the low zero class caps the prime length

Under the density hypothesis for the family (R = 1 − δ), the exponent becomes

  E = −1/4 + b/6 + 5ℓ/4 + δ(ℓx − ℓ/2 − b/2).

For x ≤ 1/2 the δ-coefficient is ≤ 0, so the worst class moves to δ → 0: zeros
just right of the critical line. There E ≤ 0 forces ℓ ≤ 1/5 (as b → 0⁺), and so

  B = 11/12 − ℓ/4 ≥ 11/12 − 1/20 = **13/15**.

- **The floor is not about counting.** For zeros near Re = 1/2 the count is trivial
  (R → 1). The limit is the direct-versus-principal comparison: the selected-prime
  product cannot be longer than 1/5 of the scale before the low zero classes break
  the comparison.
- **There is room today.** The low class has slack E(0) = −0.021, so wall 2 is far
  from binding at the current record. It only matters below about 0.8667.
- **In N terms.** ℓ is the total length of the auxiliary prime glyphs multiplied
  into the detector. Wall 2 says that at most 1/5 of the scale can be spent on
  them. Beyond that, the zeros nearest the line overwhelm the signal.

## Takeaways for the swarm

- A record needs a count improvement on δ ≈ 0.37–0.41, x ≈ 1/2 (wall 1).
- Anything below 13/15 needs a new principal/direct comparison that tolerates a
  prime length above 1/5 (wall 2), or a different method entirely.
- RH itself (θ = 1/2) is far past both walls. This method is not a road to RH;
  it is a scoreboard.

## A dead lever: forbidding saturated prime sums ([xcap.py](xcap.py))

The critical class has prime-sum size x = 1/2. Capping it at x ≤ 1/2 − η would
pay well: η = 0.05 gives 0.874848, a record. But x = ḡ/δ compares the auxiliary
prime sums Q_i with their ceiling P^(δ/2) (Liu §10.1, Lemma 19.1), and that ceiling
is exactly the contribution P^(a−1/2) of a zero at real part a in the explicit
formula. A zero therefore *produces* saturated prime sums: x = 1/2 is the generic
behaviour of a bad character, not an exceptional coincidence. Forbidding it is
the same as forbidding the zero. Dead.

## Status

Scalar and numerical obstruction analysis. No improved analytic detector
count or zero-free exponent was proved.
