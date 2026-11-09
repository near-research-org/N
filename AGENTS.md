# FTN

The fundamental theory of N: one core, the center placed, with two sides. GRH is the whole book
(what always happens); TOE is every partial cut of it (physics, economics). An N module, pinned
to N with Nix. It is the core of the math modules ([GRH](https://github.com/near-research-org/GRH),
[PvsNP](https://github.com/near-research-org/PvsNP)) and of the physics core, [ToE](https://github.com/near-research-org/ToE).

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

- This repository is `AGENTS.md`, the N modules, `flake.nix` and `src/` (work in progress and history).
  The modules are the source: state and check them in N first.
- This is a **core**: the only place its downstream modules' assumptions (rules of space, logic,
  imports, axioms) may be added. Keep them few and named.
- **Finished** means a tagged release that N's kernel checks with no open targets. `main` is work
  in progress. Other modules depend only on tags.
- N is pinned in `flake.lock`; move with `nix flake update`.
- Don't claim an open problem is proved, or a result derived, before N's kernel checks it.
