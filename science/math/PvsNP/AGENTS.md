# Cook–Levin and P versus NP

Use the shared Lean foundation `../../FTN.lean`.

- `Definitions.lean` defines polynomial-time decision, verification, and reduction
  with Mathlib's Turing machines. Every stack alphabet must be finite.
- `SAT.lean` defines the explicitly encoded propositional satisfiability language.
- `CookLevin.lean` targets SAT's NP-completeness, a known theorem whose formal
  proof here is unfinished.
- `PvsNP.lean` separately targets the open conjecture P ≠ NP.
- Both final targets are unconditional. Neither may assume the other, an open
  conjecture, a new axiom, or an admitted proof. Definition of NP quantifies
  over its verifiers; that is not an extra hypothesis of the target theorem.
- Run `bash check.sh`, or `nix run .#check` from the repository root for all math benchmarks.
- Keep missing program/cost interpretations of FTN explicit. A mere import
  is not a derivation of complexity theory from FTN.
- `.n`/Nix entry points are preserved legacy adapters.

Status: benchmark definitions added; both proof attempts remain open. Cook–Levin
is not an unsolved mathematical conjecture. N1 is the AI model repository.
