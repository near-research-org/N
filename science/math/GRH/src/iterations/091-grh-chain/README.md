# 091 — The chain re-pointed at GRH

**Context.** Pedro, 2026-11-06: the goal statement at the top of the chain is the
generalized Riemann hypothesis; plain RH is its trivial-clock case. Near's
Hypothesis is quantified over every clock, which is its natural strength
([NEAR-HYPOTHESIS.md](../../NEAR-HYPOTHESIS.md): fair coins on *every*
clock), so the chain now reads:

    Near's Hypothesis, generalized (all clocks)
      ⇒ Near's Hypothesis, plain (trivial clock)      [Lean, checked today]
      ⇒ Near's Ring Conjecture (089)                  [Lean, checked]
      ⇒ the step across each birth (084)              [paper]
      ⇒ Weil positivity at every reach ⇒ RH (020)     [Lean, fresh 2026-11-06]

    and on the generalized side:
      per-clock positivity family ⇒ Dirichlet GRH     [070: twisted stacking and
                                                       walk bounds imply GRH —
                                                       Lean (historical)]
      Dirichlet GRH ⇒ RH (068)                        [Lean, kernel-checked round
                                                       trip, standard axioms]

## What is new here

- **[NearGRH.lean](../090-n-kernel/NearGRH.lean)** (lives in 090's folder with the
  other capstone files): the χ-rolled mismatch `twistDiff`, the rolled births
  `birthsTwisted`, the statement **`NearsHypothesisGeneral`** (every modulus, every
  Dirichlet character, every reach), and the compiled theorems
  `nearsHypothesis_of_general` and `nearRingConjecture_of_general` — the plain
  hypothesis, the ring conjecture, and the first step are now conditional theorems
  under the generalized form. Standard axioms; fresh compile.
- **[N/src/lang/lib/near.n](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/lang/lib/near.n)**: the finite-clock face in
  N's own syntax — `qreel` (every clock rolls the births' arrows by its own turning)
  and the target `near.movie`, generalizing `grh4.movie` from the 4-clock to every
  clock with a per-clock constant. Checked by the N1 kernel (statement level).

## The named open link of this iteration

**The conductor calibration.** `NearsHypothesisGeneral` uses the untwisted κ(a) as
its provisional per-character constant. The honest twisted constant carries each
clock's conductor term (the log q of the clock) from the twisted explicit formula —
the χ-analogue of 084's Lemma 1 computation. Until that calibration is written
(084-style paper work, routine in shape), the generalized statement's constant is a
normalization choice, exact at q = 1 by construction. This is 091's E1-twist.

Also open, as before: 070's converse direction is recorded unfinished; the
generalized-side route to GRH uses only the proved direction (bounds ⇒ GRH).

## Status

- `NearsHypothesisGeneral`: stated (Lean, compiled); **OPEN** — carries GRH weight
  per clock by design.
- Instantiation chain to plain NH/NRC/first step: **Lean-checked, standard axioms.**
- Conductor calibration (E1-twist): open, named, routine-shaped.
