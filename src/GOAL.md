# Current work: one Lean theory, independent benchmarks

Decision: Pedro, 2026-11-09. FTN.lean owns N. N1 is the AI model.
The previous native-kernel-first plan is preserved in
`history/2026-11-09/GOAL.md` and is superseded.

1. Keep the executable rule and its mathematical specification in FTN.lean,
   with proofs that the finite readings implement the specification.
2. Run independent unconditional RH, GRH, Cook–Levin, and P ≠ NP targets.
   Check all definitions and reductions separately from unfinished proofs.
3. Use the actual obligations to distinguish missing estimates, missing
   interpretations, and missing formalization. Do not assume that an error
   message establishes logical insufficiency of FTN.
4. For physics, settle ToE's model/observation interface in physics/ToE. Add no new physical laws as silent assumptions.

`python3 ../check.py` from this directory runs the math gate. There is no
instruction to publish, delete repositories, or train an AI model in this plan.
