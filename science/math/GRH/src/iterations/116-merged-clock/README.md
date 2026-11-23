# 116: the merged clock, and where its energy conservation stops carrying over

## Statement

- **The births' clock.** Each birth p is a pure rotation at speed log p; merged, the clock is at
  angle t·log p on every birth at once. A mode with exponents k turns with energy
  E(k) = Σ k_p log p. The energy of the flower n is log n.
- **The dual clock.** Through Weil's explicit formula, the zeros are its energies. It conserves
  energy (every rhythm real, no growth or decay) iff Weil's pairing is positive.

## Proved (`Clock.lean`, Lean, axioms `propext`, `Classical.choice`, `Quot.sound` only)

- `phase_add`: the merged clock composes;
- `mode_reading`, `mode_conserved`: each mode is a pure rotation at a real energy, amplitude 1 forever;
- `flower_energy`: E(exponents of n) = log n (merging: the fundamental theorem of arithmetic);
- `weil_of_RH`: if every rhythm is real, every term of Weil's zero sum is |F(γ)|²·order ≥ 0;
- `RH_iff_weil : RiemannHypothesis ↔ ∀ f, PoleFree f → 0 ≤ Re W(f, f)`.

`RH_iff_weil` is Weil's criterion (1952), a known theorem, now Lean-checked in both directions:
(→) here, (←) through the chain (108's hbridge and 020's Gaussian converse).

## Where conservation stops carrying over

On the births' side conservation is automatic: the energies are log n, real whatever RH says.
On the zeros' side it holds exactly when Weil's pairing is positive. So the transfer of
"each birth conserves energy" to "the universe conserves energy" is P4, nothing more and nothing
less: the duality between the two clocks carries conservation across iff it is positive.

## Status

Lean-checked: the merged clock conserves energy; RH ⇔ Weil positivity (Weil's criterion, both
directions). The positivity itself is open. RH is not proved here.
