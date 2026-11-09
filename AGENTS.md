# FTN

The fundamental theory of N: one core, the center placed, with two sides. GRH is the whole book
(what always happens); TOE is every partial cut of it (physics, economics). An N module, pinned
to N with Nix.

## N module

[`FTN.n`](FTN.n) loads the core (placement, logic), the rules of space S1–S2 (time), the
kernel-checked balance results (arrows, universe) and the movie (play), all from N's standard
library. Check it (N's kernel, through N's flake):

```sh
nix flake check
```

## Status

The base results are checked by N's kernel; no release yet. The open clause sits on the GRH
side; the TOE side and the growing-time rules (R-rules) are open.

## src/

`FTN.md` (the two sides), `GOAL.md` (the current work and its phase order), `PLAN.md`,
`BENCHMARK.md` (the open-problem scoreboard) and `FTM.md` (the older gear notation).

## Rules

- This repository is `AGENTS.md`, the N module, `flake.nix` and `src/`. The module is the source:
  write and check math in N first; Lean is a later cross-check, generated from N once N's compiler
  exists. `src/` holds the work in progress and its history.
- **Finished** means a tagged release that N's kernel checks with no open targets. `main` is work
  in progress. Other modules depend only on tags.
- N is pinned in `flake.lock`; move to a newer N with `nix flake update n`.
- Don't claim an open problem is proved. End every status line honestly.
