# GRH — Mathematics: The Generalized Riemann Hypothesis

The mathematics suite's crowning statement (named so by Pedro, 2026-11-06:
not "fundamental theory of mathematics" — the summit is the GRH itself). The
record: [src/iterations/093-ftm](iterations/093-ftm/README.md), whose
capstone Lean file carries the theorem's working name
(`FundamentalTheoremOfN.lean`).

- **Assumption, all of it:** one rule, 𝒩 isomorphs; zero axioms.
- **Theorem 1 (the mint)**, **Theorem 2 (generation)** — machine-checked
  (Mint.lean, Minted.lean, the movie's checked frames).
- **Theorem 3 (the one illegal totality)** — classical; transcription a named
  task.
- **Theorem 4 (conservation; clocks are circles)** — checked per finite clock;
  growing-time form needs the R-rules (the named T3 work, the one place N's
  space must still grow).
- **The crown — the one open clause:** Near's Hypothesis, equivalent through
  the 089–091 chain to **the Generalized Riemann Hypothesis**; plain RH is its
  trivial clock.

## How it is checked

- **Lean, full chain:** `src/test_check.py` (the census suite over every
  tracked iteration Lean file) and the capstone button
  [check-the-theorem.sh](iterations/093-ftm/check-the-theorem.sh).
- **N kernel:** the base results are kernel-checked in N's own syntax
  (085 mint, the movie, the library).
- **Coming:** the Bend 2 prover (see [FTN/src/FTN.md](https://github.com/near-research-org/FTN/blob/main/src/FTN.md)), gated by
  the golden suite before it carries authority.

## The benchmark

[BENCHMARK.md](https://github.com/near-research-org/FTN/blob/main/src/BENCHMARK.md) — the standing mathematics
scoreboard: the Millennium problems (strong versions where the official
form is solved) plus the hard-but-useful extras. Current score: 0 passed;
row 2 (P vs NP, via NSC) is the declared target when the mathematics push
resumes. Not being pushed on by default.

## Status

Four theorems and exactly one open clause, as 093 records. NSC is open.
