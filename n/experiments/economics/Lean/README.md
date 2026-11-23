# Economics calculations in Lean

`DataStatistics.lean` replaces the numerical calculation in the eight preserved
FTE data-check scripts. It reads the same frozen CSV files, computes all sixteen
scored rows, and emits one JSON object per row. Observations are inputs to the
program, not axioms in a theorem. Its `Float` calculations are numerical results;
the four rational arithmetic lemmas are separately kernel-checked.

`MarketModel.lean` translates the actual quote and budget formulas from N1's
round 024 market. It includes exact-bucket public means, shallower-bucket fallback,
prior jitter, bidder adjustment, settlement, censored-failure learning, and equal
redistribution of idle budgets. `model-provenance.json` records the source hashes.
The proof-search engine and its runtime measurement are not replaced here.

The proved consequences are explicit:

- Settlement consumes the recorded elapsed cost; returning a budget empties the
  idle account; distributing it among all busy accounts conserves total budget.
- A public mean quote updates by the usual weighted-average formula. Its residuals
  over the observations already seen sum to zero.
- That historical identity does not force future cost errors to vanish. For the
  positive deterministic cost stream 1, 2, 3, ..., the next cost exceeds the
  public mean by `(n+1)/2`, forever. This is a counterexample to a universal
  inference from the pricing formula alone. It is not asserted to be an FTN trace
  or a refutation of any observed financial return.

The exact remaining connection is a costed interpretation of the old market's
proof machine and learned bank in `N.Isomorphism`. The market currently receives
externally timed outcomes of proof attempts, uses them to update public prices,
and chooses the next task. FTN currently generates arithmetic births and spins.
All sixteen verdicts and all 64 emitted numeric statistics agree with fresh
execution of the original Python checks at tolerance 1e-10 (largest absolute
difference 7.55e-15). Proving the market interpretation requires this additional
machine/cost connection. Calling external seconds `tickForce` would not supply it.

The preserved GE, GameTheory, AssetPricing and SocialChoice `.n` modules contain
only module/import declarations. There are no additional hidden economic
formulas in those modules to translate.

Run through the root benchmark runner after its model integration. The standalone
evaluation uses the pinned Lean and the same `LEAN_PATH` as the root checker:

```sh
lean --run n/experiments/economics/Lean/DataStatistics.lean n/experiments/economics/FTE/src/fundamental-theorem-of-economics/suite
```

`data-migration.json` records source/data hashes and the complete numerical comparison. The output distinguishes the old
model verdict from the status `observed_data_calculation`.
