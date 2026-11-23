# 124: the inductive step, piece by piece

Lean (`Step.lean`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

- `tower_vanish`: at reach L, a birth's term beyond L is not read; only births n ≤ e^L enter.
- `posAt_iff`: positivity at reach L ⇔ space beats the births read at reach L.
- `reflection_of_base_step`: positivity below a reach L₀ (base, folder 123) plus a step extending
  positivity from each reach L ≥ L₀ to L + δ give reflection positivity (every reach).

- `W_shift`: energy does not depend on where a curve sits, only on its width.
- `W_split`: the energy of f₁ + f₂ is the two energies plus the cross terms W(f₁, f₂) + W(f₂, f₁).

- `Base.lean`, `base`: positivity at a positive reach L₀ (from folder 123); `reflection_of_step`:
  reflection positivity follows from the step alone.

- `Certificate.lean`: a price at reach L (a weight σ ≥ 0 matching the universe's weight on curves of
  reach L; economics: prices as Lagrange multipliers) gives positivity at L (`posAt_of_certificate`);
  prices at every reach give reflection positivity.

- `Band.lean`, `band_iff` (economics: no arbitrage, one new asset at a time): prices free of arbitrage
  on the old assets stay free of arbitrage after listing a new asset y exactly when y's price passes the
  band test against every old portfolio completing it. For the step: the universe's prices on the newly
  reached births must lie in the no-arbitrage band set by the shorter reach.

Open: the step `∀ L ≥ L₀, PosAt L → PosAt (L + δ)`.

Attack on the step: split a curve of width L + δ into two overlapping curves of width ≤ L (energies ≥ 0 by
the previous step), so the step rests on the cross terms between them.
