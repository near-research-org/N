# FTN: the theory and science repository

Pedro consolidated the theory and its benchmarks here on 2026-11-09.
N1 and the former standalone N checkout are retired. Start new cloud work
from [the overview](src/OVERVIEW.md#fresh-checkout) on GitHub `main`. The application repository is
`near-research-org/hypertui`. Preserved AI research describes
earlier models. This file supersedes historical multi-repository instructions.

- **Canonical working syntax:** start from `research/NOTATION.md`. On
  2026-11-16 Pedro selected the newer notation developed with his mathematics
  collaborator: `ε`, `↑` / `↓`, `≅`, and no explicit zero-turn token. The
  latest correction uses `τ` for one full turn and writes repetitions out.
  Do not use numeric multipliers such as `2·τ` or `2t`, repetition counts,
  or ellipses to compress N terms. Radian conversions and numeric arithmetic
  belong in the ordinary-math translation. This does not restore causal ticks.
  Generate chat notation from the requested file using `python3 src/bin/n.py chat FILE.n`.
  In chat, raise forward turns, lower reverse turns, and display an open
  conjecture’s relation as `≅?`. Write `≅?` on the goal in ordinary `.n`
  source too. Givens and established comparisons use `≅`.
  Present the user's statement first and ordinary math directly underneath;
  there are no native calculus operators or invented coefficient expressions.
  Scopes now constrain both amounts and bases. Define subdivisions through
  repeated terms, and distinguish accumulated amounts from circular endpoints.
  `research/EXAMPLES.md` states its ordinary-math interpretations explicitly;
  its real-exponential examples do not silently change the angular reading.
- The earlier time-based N3D / 3D + Time version is set aside. Its ticks,
  evolution rules, and historical task instructions must not be imported into
  the current syntax work. `research/NOTATION-HISTORY.md` preserves the record.
- `src/bend/main.bend` defaults to the canonical UTF-8 frontend and JSON IR.
  `n.py` invokes that Bend frontend and the explicit ordinary-mathematics
  backend in `src/canonical/`. See `src/canonical/README.md`; validate the
  documented corpus with `python3 src/bin/n.py examples` and the canonical tests.
  A successful Bend `check` asserts syntax validity, not mathematical truth.
- `FTN.n`, the historical Bend kernel modules, and generated `FTN.lean`
  retain N3D. Access them through `legacy-check` / `legacy-transpile`.
  Their namespace `N` and scientific proof targets remain historical;
  the new compiler does not silently migrate their mathematical meaning.
- For work on the retained proof model, proposed theory changes must be
  changes to `Isomorphism` itself. Use RQI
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
- `nix run .#check -- --with-observations` checks the shared theory, math targets,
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
  Pedro requested local cleanup on 2026-11-15. The retired checkouts are
  preserved intact in `~/.Trash/Near-retired-20261116-014223/` with a relocation
  manifest. Use the current checkout for work.

Status: the newer notation is canonical; the time-based implementation is
retained as earlier work. Its mathematical proofs remain open and empirical
model integration unfinished. No RH or P-versus-NP proof is claimed.
