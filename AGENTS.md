# FTN: the theory and science repository

Pedro consolidated the theory and its benchmarks here on 2026-11-09.
N1 is the separate AI model repository. This file supersedes historical
multi-repository and N-first/Bend-first workflow instructions.

- `FTN.lean` is the only active definition of N, in the namespace `N`.
- `math/GRH` contains unconditional RH and GRH targets and derived mathematics.
- `math/PvsNP` contains independent Cook–Levin and P ≠ NP targets.
- `physics/ToE` is the physics model; `physics/SM`, `physics/GR` and
  `physics/Cosmology` hold its domains. `physics/scorer` owns observations.
- `economics/FTE` contains economics, with the other economics domains beside it.
- `legacy/N` preserves former implementations and tools; `legacy/FTN` preserves
  the old root adapters. Historical code is not another authoritative theory.
- No new axioms, `sorry`, `admit`, or assumed open conjectures to make a target
  pass. Final benchmark theorems are unconditional. Keep open proofs red.
- `python3 check.py` checks the shared theory and math targets. Exit 1 means
  mathematical goals remain open; exit 2 means setup/build failure.
- A failed proof does not by itself prove an inference rule is insufficient.
  Distinguish missing proofs, missing interpretations and false predictions.
- Physics/economics scripts remain prior model calculations until proved linked
  to FTN. Moving them here does not establish that link. Do not label their
  fitted inputs or older matches as new predictions from FTN.
- For the current RH work use full-system checks only. Do not add subsystem work.
- Keep edits to scientific formulas distinct from path/infrastructure migration.
- `history/consolidation-sources.json` records every imported source snapshot.
  Preserve history and uncommitted work; do not delete the old local checkouts.

Status: one shared Lean foundation; mathematical proofs open; empirical model
integration into FTN remains unfinished. No RH or P-versus-NP proof is claimed.
