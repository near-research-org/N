# Landau continuation for nonnegative Mellin transforms

Both requested theorems compile with Lean 4.34.1. No `sorry`, additional axioms, growth hypotheses, or continuity assumptions on `f`.

Run `sh build.sh` in this directory. To import `Landau`, add this directory's `build/` to the existing slice `LEAN_PATH`.

## Statements

`Landau.mellin1 f s` is exactly

```lean
∫ x in Set.Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)
```

`Landau.mellin1_differentiableOn` proves that this function is holomorphic on `{s | σ₀ < s.re}` whenever `f` is measurable and `f x * x ^ (-σ - 1)` is integrable on `(1,∞)` for every real `σ > σ₀`. No sign assumption is needed.

`Landau.landau_extend` has the requested hypotheses: measurable `f`, nonnegative for `x ≥ 1`, convergence at every real `σ > σc`, and a holomorphic `G` on `ball σc r ∪ {s | σc < s.re}` agreeing with `mellin1 f` on the half-plane, with `r > 0`. It proves:

```lean
∃ σ' < σc, ∀ σ : ℝ, σ' < σ →
  IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Set.Ioi 1)
```

The proof takes `σ' = σc - r/8`. It expands the exponential kernel at `σc + r/4`, identifies its integrated moment coefficients with the analytic continuation's coefficients by power-series uniqueness, and uses nonnegativity and Tonelli to recover integrability to the left. This avoids assuming derivative-under-the-integral formulas.

## Axiom checks

The successful source build prints:

```text
'Landau.mellin1_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Landau.landau_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are analytic lemmas only. Applying them to `C*x^a - L(⌊x⌋)` still requires the application's nonnegativity, measurability, initial absolute convergence, and matching analytic continuation. This file does not prove a walk bound or RH.

## Status

Historical Lean verification of `mellin1_differentiableOn` and `landau_extend`
with the standard axioms listed above. The Liouville application is now
assembled in [OneSidedFinal.lean](../OneSidedFinal.lean), conditional on the
one-sided walk bound. These lemmas do not prove that bound.
