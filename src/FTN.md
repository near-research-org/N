# FTN — The Fundamental Theory of N

**Decision (Pedro, 2026-11-06, night; structure settled same night).** N is
the fundamental science foundation, and its theory has exactly two sides:

| side | folder | what it is |
| --- | --- | --- |
| **GRH** — The Generalized Riemann Hypothesis | [GRH](https://github.com/near-research-org/GRH/blob/main/src/GRH.md) | **the whole book**: exact mathematics about the entire universe of the model — what always happens. Compiles against Lean, full chain. Standing scoreboard: [GRH/benchmark](BENCHMARK.md) |
| **TOE** — The Theory of Everything | [TOE](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/physics/TOE.md) | **every sub-book**: all partial knowledge — every empirical field, as statements a bounded observer inside the universe can make. Fields so far: [physics](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/physics/README.md) (the bottom), [economics](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/economics/README.md) (crowned by the EMH). Every further empirical field is a new folder over the same core. |

The split is closed vs open — the whole book vs a cut through it;
fundamentally, perfect vs imperfect information — and both sides are
precise: GRH about what always happens, TOE about what a cut can
know (its error bars obey exact laws). These pages are front doors: the work
lives where it was done; nothing historical was moved.

## The prover and its double measure

- **N is written in Bend 2**: the prover — kernel and search — is built in
  Bend 2, staged behind the golden gate (`N/src/checker/`; stage 1 passed
  2026-11-06: 12,649/12,649 theorems verdict-identical with the Python
  kernel, 100/100 negatives).
- **Native sources end in `.n`** going forward; legacy `.n` stays readable.
- **Lean is the test suite**: the full mathematical chain compiles against
  the pinned Lean/Mathlib as the independent double measure
  (`GRH/src/test_check.py`, and the 093 capstone's `check-the-theorem.sh`).
- During the transition the Python kernel and the Swift re-checker remain as
  cross-checks; the Bend kernel earns sole authority only after parser and
  loader are in Bend and the golden gate passes again.

## What is NOT here

**N1** — the AGI — is its own repository, named N: `~/Developer/Near/N1`
(github.com/near-research-org/N). Everything in FTN folds into N1
eventually; it resumes once the TOE fields are nailed. The `n/` directory inside this
repository is N's internal pipeline and checker and stays here.

## Honest status

GRH side: the chain 089–093 stands as recorded — the full reduction checked
and green, the crown clause (Near's Hypothesis ⇔ GRH) open; growing-time
half needs the R-rules. TOE side: physics 23 pass / 83 fail with the red
sector blocked on F3 / R-rules; economics MATCH 0 · PARTIAL 11 · MISMATCH 5
with the quantitative program named; the shared sub-book core waits on the
R-rules. NSC is open.
