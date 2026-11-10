# FTN

One repository for the theory and its mathematical, physical and economic
benchmarks. **N1 remains the separate AI model and continual learner.**

```text
FTN.lean                     shared definition of N
math/GRH/                    RH and generalized RH
math/PvsNP/                  Cook–Levin and P versus NP
physics/ToE/                 physics model
physics/{SM,GR,Cosmology}/    physics domains
physics/scorer/              observation catalogue and scoring
economics/FTE/              economics model and observations
economics/{GE,GameTheory,AssetPricing,SocialChoice}/
legacy/                      previous implementations and tooling
history/                     source snapshots and migration records
```

## Run the mathematical benchmarks

```sh
python3 check.py
```

The first run needs a built Mathlib at the revision pinned in `lakefile.toml`.
Use `lake update` and `lake exe cache get`, or reuse a built checkout:

```sh
python3 check.py --mathlib /path/to/mathlib
```

The gate recompiles FTN, definitions and proved bridges before each independent
benchmark. Exit **0** means all selected checks succeeded, **1** means open
mathematical proofs, and **2** means setup/build failure. Reports and raw Lean
errors are in `.build/`. Failed targets retain no proof artifact.

| Target | Unconditional statement | Current gap |
| --- | --- | --- |
| RH | Riemann Hypothesis | Uniform cancellation bound on the FTN force |
| GRH | Dirichlet GRH for every nonzero modulus | Character-weighted cancellation and the analytic argument |
| Cook–Levin | SAT is NP-complete | Formal verifier and computation-to-SAT reduction |
| P versus NP | P ≠ NP | A proved language separation; FTN's program/cost interpretation is not constructed |

Cook–Levin is a known theorem with an unfinished formalization here. The open
P-versus-NP conjecture is a separate target. None assumes the other.

`--foundation-only` checks FTN alone; `--only rh`, `--only grh`,
`--only cook-levin`, and `--only pvsnp` select a target. The `N` namespace
preserves existing theorem names. `tickBirths`, `tickSpin` and `tickForce`
are executable readings proved equal to the mathematical definitions.
`Run.lean` emits those exact finite readings.

## Physics and economics

ToE is the common physics model, with its domains in the same repository.
Its existing suite is `physics/ToE/src/suite/run.py`; the scorer now defaults
to `physics/ToE/src/predictions.json` and needs no sibling N or ToE checkout.
The economics suite is `economics/FTE/src/fundamental-theorem-of-economics/suite/run.py`.
The physics Python sources require Python 3.12 or newer; numerical scripts
also use NumPy and SciPy.

These are preserved prior model calculations, not yet predictions derived from
`FTN.lean`. Extra assumptions, measured inputs and missing interpretations stay
visible. The consolidation does not prove that a physical formula follows
from FTN. Current RH-focused runs exclude subsystem work.

## Preservation

The superseded repositories are archived after publication of this tree.
`history/consolidation-sources.json` records their original heads, complete
working-tree snapshot commits and file hashes. Unpushed commits are reachable
from the archive snapshot branches. The old checkouts are retained locally.
The former N kernels are under `legacy/N`; they are historical implementations,
not a second authority for the theory. Old `.n` and Nix adapters are preserved.

Status: shared Lean foundation checked; RH, GRH, Cook–Levin formalization and
P ≠ NP proof attempts remain open. Physics/economics-to-FTN derivations remain open.
