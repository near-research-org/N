> **Draft, preserved unchanged** from the uncommitted work of a Claude agent worktree (branch
> `claude/hbridge-proof`, last edited 2026-11-05 23:28). It is an earlier, divergent version of 108;
> the current one is [../README.md](../README.md). Not re-checked.

# 108 — The whole chain to the Riemann hypothesis, checked in Lean

`Chain.lean` proves Mathlib's `RiemannHypothesis` from exactly five named hypotheses. Everything else
in the chain is a checked theorem. Lean reports that `N.Chain.RH_of_chain` depends only on
`propext`, `Classical.choice` and `Quot.sound`: no `sorry`, no extra axioms.

## The chain

```
5.1, 5.2, 5.3  --hodge_index (proved here)-->  Hodge index on the square
               --hsquare-->                    Weil positivity on curves meeting neither fibre
               --hbridge-->                    Gaussian zero sums >= 0
               --RH_of_zeroSide_nonneg (020)--> RiemannHypothesis
```

| piece | status |
| --- | --- |
| `hodge_index`: 5.1 + 5.2 + 5.3 ⇒ D·D ≤ 0 whenever D·H = 0 (Grothendieck, Hartshorne V.1.9) | **proved in Lean here**, with real quantifiers |
| Weil's pairing equals the zero sum (`NWeilBridge.pair_explicit_formula`, 093) | **Lean**, imported |
| Gaussian zero sums ≥ 0 ⇒ `RiemannHypothesis` (`GaussianConverse.RH_of_zeroSide_nonneg`, 020) | **Lean**, imported; now builds (below) |
| **h51** (5.1): Riemann–Roch growth on the square | hypothesis: open |
| **h52** (5.2): effective curves meet the ample class positively | hypothesis: open (on the square; holds on each C_p) |
| **h53** (5.3): D + nH is ample when D·H = 0 | hypothesis: proved numerically on the cone of graphs and fibres (094); as an ampleness statement on the square it needs 5.2 |
| **hsquare**: the square is a surface whose pairing is Weil's, on curves meeting neither fibre | hypothesis: the pairing exists (093, 099); the surface structure carrying 5.1–5.3 is what 5.1 must build |
| **hbridge**: Weil positivity on compactly supported curves meeting neither fibre ⇒ positivity of the Gaussian zero sums | hypothesis: **not in Lean**. It is true (both sides are equivalent to RH; Connes–Consani's Prop. C.1 plus an approximation), but unformalized |

So the chain is complete in Lean apart from 5.1 and 5.2, with three further named links: hsquare (the
surface that 5.1 builds), h53 (5.3 on that surface), and hbridge (a formalization of a known
criterion).

## Making it build

- 020's criterion needed PrimeNumberTheoremAnd's Kadiri and Hadamard modules, never compiled in the
  slice: built with Lake (3,843 jobs, about 52 s; only missing modules were compiled).
- `WeilZeroSideProved`, `GaussianMaximizer`, `PhaseRecurrence`, `GaussianConverse` then compile.
- Importing both Weil sources in one file clashed: Zeta23 carries its own copy of PNT's `Rectangle`
  (`RectangleBorder`). The repo's compatibility overlay (020 `compatibility-overlay/build.py`) recompiles
  four Zeta23 adapters against canonical PNT, writing only to `bridge/pnt-build/`. With it first on the
  Lean path, `NWeilBridge` (standard axioms) and `Chain.lean` compile together.

```sh
O=N/src/.build/chain-overlay; export LEAN_PATH=$(cat $O/LEAN_PATH)
(cd src/iterations/108-chain/hbridge-draft && $(cat ../../../../../../$O/LEAN) Chain.lean)
```

## Status

Lean-checked: the implication (5.1 ∧ 5.2 ∧ 5.3 ∧ hsquare ∧ hbridge) ⇒ RiemannHypothesis, standard axioms
only. RH is not proved here.
