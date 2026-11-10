# FTN: the theory and science repository

Pedro consolidated the theory and its benchmarks here on 2026-11-09.
N1 is the separate AI model repository. This file supersedes historical
multi-repository and N-first/Bend-first workflow instructions.

- `FTN.lean` is the only active definition of N, in the namespace `N`.
- Proposed theory changes must be changes to `Isomorphism` itself. Use RQI
  for a concrete proposal before adoption; do not add an external detector or
  economic law as a substitute. Continue derivations from the unchanged rule.
- `math/GRH` contains unconditional RH and GRH targets and derived mathematics.
- `math/PvsNP` contains independent Cook–Levin and P ≠ NP targets.
- `math/Millennium` contains unforced 3D Navier–Stokes, smooth Poincaré in
  dimension four and BSD; `math/NumberTheory` contains independent open targets.
- `benchmarks/math.json` registers every Millennium family. Hodge uses the
  dedicated pinned library in `third_party/hodge`; Yang–Mills remains explicitly
  statement-incomplete until a faithful formalization is supplied.
- `physics/ToE` is the physics model; `physics/SM`, `physics/GR` and
  `physics/Cosmology` hold its domains. `physics/scorer` owns observations.
- `economics/FTE` contains economics, with the other economics domains beside it.
- `legacy/N` preserves former implementations and tools; `legacy/FTN` preserves
  the old root adapters. Historical code is not another authoritative theory.
- No new axioms, `sorry`, `admit`, or assumed open conjectures to make a target
  pass. Final benchmark theorems are unconditional. Keep open proofs red.
- Do not add new conjectures or extra open diagnostic targets. Work on proofs
  and calculations for the existing objectives; report unresolved steps there.
- `python3 check.py --with-observations` checks the shared theory, math targets,
  and strict empirical gate. Exit 1 means proof/statement/interpretation gaps;
  exit 2 means setup/build failure. No invalid proxy may count as a Millennium target.
- A failed proof does not by itself prove an inference rule is insufficient.
  Distinguish missing proofs, missing interpretations and false predictions.
- Physics/economics scripts remain prior model calculations until proved linked
  to FTN. Moving them here does not establish that link. Do not label their
  fitted inputs or older matches as new predictions from FTN.
- Empirical theory runs use the full system. The user's expanded mathematical
  suite explicitly includes Navier–Stokes; this supersedes the earlier RH-only
  scope. Do not introduce subsystem simulations into the empirical run.
- Keep edits to scientific formulas distinct from path/infrastructure migration.
- `history/consolidation-sources.json` records every imported source snapshot.
  Preserve history and uncommitted work; do not delete the old local checkouts.

Status: one shared Lean foundation; mathematical proofs open; empirical model
integration into FTN remains unfinished. No RH or P-versus-NP proof is claimed.
