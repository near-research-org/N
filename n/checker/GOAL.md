# Current compiler work: canonical scoped N

The active syntax is `../research/NOTATION.md`. The compiler accepts its
scoped text form through Bend and translates it into explicit ordinary
mathematics. `../research/EXAMPLES.md` supplies the arithmetic-through-PDE
acceptance corpus. Usage and verification commands are in
`canonical/README.md`.

The following 2026-11-09 plan describes the retained proof model. It does
not supersede the current syntax or require importing N3D ticks into it.
The previous native-kernel-first plan is preserved in
`history/2026-11-09/GOAL.md`.

1. Keep the executable rule and its mathematical specification in FTN.lean,
   with proofs that the finite readings implement the specification.
2. Run independent unconditional RH, GRH, Cook–Levin, and P ≠ NP targets.
   Check all definitions and reductions separately from unfinished proofs.
3. Use the actual obligations to distinguish missing estimates, missing
   interpretations, and missing formalization. Do not assume that an error
   message establishes logical insufficiency of FTN.
4. For physics, settle ToE's model/observation interface in n/experiments/physics/ToE. Add no new physical laws as silent assumptions.

`nix run .#check` from the repository root runs the math gate. There is no
instruction to publish, delete repositories, or train an AI model in this plan.
