# Physics — the bottom of the TOE sphere

The deepest field of the partial-knowledge sphere: the sub-book nearest the
whole book, which is why its error bars are the tightest anywhere. Its
former billing as "the" theory of everything is retired — it is the bottom
layer of one ([TOE/README.md](https://github.com/near-research-org/ToE/blob/main/src/TOE.md)).

The physics model is Claude-owned and lives in the [ToE](https://github.com/near-research-org/ToE)
repository's `src/`. The observation catalogue and scorer are Codex's checker (`scorer/` here, 373 entries).

**Current scorecard (2026-11-06, theory updated to the 089–093 record and
rerun):** 23 pass / 38 pass-with-input / 48 partial / 83 fail / 181 open.
The update turned premises into theorems (F2a cited as theorem; the
emission-reciprocity step reduced; "why 3" sharpened) and changed no
verdict: the red sector is composite/bound-state physics, recorded in
BLOCKERS.md as blocked on F3-for-growing-time and the R-rules — bound
states are plays composing under growing time, which N cannot yet say.

What the mathematics already hands this field:

- **F1 (conservation)** — Parseval / no-arbitrage, kernel-checked per
  finite clock; the Noether charge of the tick.
- **F2a (a clock is a circle)** — derived from S1 + F1 + S3 (092),
  dissolved from axiom to theorem.
- **F3 (no focusing)** — the open content of the force rule; with the
  R-rules, the single work order all three suites converge on.

Big runs go to the AWS reproducible verification pipeline, as the
mathematics did.

## Status

The bottom field, blocked exactly where the whole-book mathematics is open
(F3 / R-rules). Every result carries its recorded verification status.

## Modules

Physics lives in N modules, each its own repository pinned to N with Nix. The core is
[ToE](https://github.com/near-research-org/ToE): Claude's model and its imports from Lean. On top of it, with no
assumptions of their own: [SM](https://github.com/near-research-org/SM), [GR](https://github.com/near-research-org/GR)
and [Cosmology](https://github.com/near-research-org/Cosmology). This folder keeps only the scorer (`scorer/`),
which scores ToE's predictions against the observation catalogue for all three.
