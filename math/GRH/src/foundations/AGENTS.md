# Retained RH foundations

These are existing mathematical proofs kept for the later RH work. The work itself is
done in N1 first (see the root `AGENTS.md`); Lean here is the final check. Do not
restore the retired Lean compiler, archive reader, syntax validator, or Bend tooling.

Keep Lean sources flat in this directory. Keep `Axioms.lean` limited to the native
axiom definition, `Rules.lean` limited to `Spin` and `Isomorphism`, and `Theorems.lean`
limited to constructions generated from `Axioms` by spin and isomorphism. Do not
change mathematical meanings, add unsupported axioms, or restore the old numeric
theorem statements. Generated artifacts belong only in ignored `.build/`.

Use the pinned Lean toolchain and dependencies documented in `../README.md`.
The root coordinator alone stages, commits, and pushes shared changes.
