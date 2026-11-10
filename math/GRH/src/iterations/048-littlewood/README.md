# Littlewood converse and the unconditional 7/8 walk bound

For `1/2 ≤ θ < 1`, `Results.lean` proves the equivalence of:

- `ThetaBound θ M` and `ThetaBound θ NoPriors.L`, using the exact definition from `047-walk-to-rh/ClassBound.lean`;
- no zeros of ζ in `Re s > θ`, excluding `s = 1`;
- every nontrivial zero lying in `1 − θ ≤ Re s ≤ θ`.

`ThetaBound θ f` means that for every ε > 0, some real C bounds
`|f(N)| ≤ C · N^(θ + ε)` for every N ≥ 1.

The converse is `Littlewood.mertens_bound_of_zero_free` in `ThetaLittlewood.lean`.
It uses reciprocal-zeta subpower bounds, smoothed Perron inversion, contour
shifting, and unsmoothing. Square stacking then transfers the bound to L.
The reverse implication and reflection come from 047.

## Unconditional results

Instantiating `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` gives:

- `LittlewoodResults.mertens_seven_eighths : ThetaBound (7/8) M`;
- `LittlewoodResults.liouville_seven_eighths : ThetaBound (7/8) NoPriors.L`;
- `LittlewoodResults.glyph_seven_eighths`:

```text
∀ k ≥ 1, ∃ D : ℕ, ∀ N : ℕ,
  leftover(N)^(8k) ≤ D · N^(7k + 1).
```

These theorems have no unproved-bound hypothesis. `leftover N = (L N).natAbs`.

## Exact RH equivalences

`RH_iff_walkBound`, `RH_iff_noPriors`, and `RH_iff_powerForm` identify Mathlib's
`RiemannHypothesis` with the ε-bound, integer-root-scale bound, and
`∀ k ≥ 1, ∃ D, ∀ N, leftover(N)^(2k) ≤ D · N^(k+1)` respectively.

 The 1/2 walk bound remains unproved; the unconditional
exponent here is 7/8. These are formalized classical analytic implications,
not a new proof of stronger cancellation.

## Verification

Run from the repository root:

```sh
N/research/math/rh/iterations/048-littlewood/build.sh
```

The script checks all 19 local source dependencies in order, including current
041–047 sources and `src/foundations/SmoothedIntegral.lean`. It stops on any Lean
failure. Generated oleans, the verification log, and source hashes go to the
ignored `build/littlewood-048/` directory.

Default dependencies: Lean 4.34.1 and the existing `openai-slice` build. Override
`N_LEAN`, `N_SLICE`, or `N_BUILD` if their locations differ. Slice packages supply
Mathlib, PrimeNumberTheoremAnd, and OAI. The analytic proofs adapt the retained
019 `ZetaReciprocal`, `ZetaInverse`, `Unsmoothing`, `SmoothedPerron`, `ContourShift`,
`PerronEnvelope`, and `Baseline` proofs to arbitrary θ; they retain their hypotheses
explicitly and use the current M definition. `RationalGlyph.lean` proves the
rational-exponent/power-form equivalence for any integer-valued sequence with f(0)=0.

Every printed final theorem uses only `propext`, `Classical.choice`, and
`Quot.sound`. There are no `sorry` terms or additional axioms in this chain.

## Status

Historical Lean verification of the θ dictionary, RH equivalences and
imported 7/8 walk bound. This documentation audit did not rerun the build.
