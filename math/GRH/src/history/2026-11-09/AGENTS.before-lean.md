# GRH

The Generalized Riemann Hypothesis: N's benchmark. Plain RH is its trivial clock. An N module,
pinned to N with Nix.

## N module

[`GRH.n`](GRH.n) loads its core, FTN, then RH (Littlewood's form, N's `lib/rh.n`) and the finite-clock face of
the balance law (N's `lib/near.n`). Check it (N's kernel, through N's flake):

```sh
nix flake check
```

## Status

Stated in N, not proved; no release yet. The 089–093 chain reduces GRH to one open clause
(the balance law, "Near's Hypothesis"); the growing-time half needs the R-rules. Most of that
chain is still in Lean, not N.

## src/

The iteration history (`iterations/`, index in `README.md`), the Lean foundations, the Lean
checker (`check.py`, `test_check.py`), provenance records, and `GRH.md`, `GOAL-RH.md` and
`NEAR-HYPOTHESIS.md`. The Lean files build against the Lean slice in N's `src/environment/`.

## Rules

- This repository is `AGENTS.md`, the N module and `flake.nix` (plus `src/` for work in progress and
  history when there is some). The module is the source: state and check it in N first.
- It builds on its core, [FTN](https://github.com/near-research-org/FTN), and is checked `--downstream`: it may add
  only definitions (library rules), theorems and targets. A new assumption belongs in the core.
- **Finished** means a tagged release that N's kernel checks with no open targets. `main` is work
  in progress. Other modules depend only on tags.
- N and the core are pinned in `flake.lock`; move with `nix flake update`.
- Don't claim a theorem is proved, or a result derived, before N's kernel checks it.
