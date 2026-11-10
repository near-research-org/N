# P vs NP

Cook–Levin: SAT is NP-complete, so P = NP is the question "is SAT in P?". An N module, pinned to
N with Nix.

## N module

[`PvsNP.n`](PvsNP.n) loads its core, FTN, and adds nothing yet. Check it (N's kernel, through N's flake):

```sh
nix flake check
```

## Status

Not started in N; no release. Open; not claimed.

## Rules

- This repository is `AGENTS.md`, the N module and `flake.nix` (plus `src/` for work in progress and
  history when there is some). The module is the source: state and check it in N first.
- It builds on its core, [FTN](https://github.com/near-research-org/FTN), and is checked `--downstream`: it may add
  only definitions (library rules), theorems and targets. A new assumption belongs in the core.
- **Finished** means a tagged release that N's kernel checks with no open targets. `main` is work
  in progress. Other modules depend only on tags.
- N and the core are pinned in `flake.lock`; move with `nix flake update`.
- Don't claim a theorem is proved, or a result derived, before N's kernel checks it.
