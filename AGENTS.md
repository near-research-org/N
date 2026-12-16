# Lean

- The first line of every `.lean` file must be exactly `prelude`.
- In every `.lean` file, put `noncomputable section` after `prelude` and any imports, before the first declaration. Use plain `def` throughout the file.
- In `Theory of N/`, wrap mathematical declarations in `namespace N` and `end N`. After importing `Language`, `mathspace N` opens both `noncomputable section` and `namespace N`. Reopen the same namespace across files and nest more specific namespaces inside it.
- Import only local 𝒩 modules. Keep the entire import chain free of `Init`, `Std`, Mathlib, and external dependencies.
- Build mathematical objects and operations from 𝒩. Start problem proofs from the Fundamental Theorem of 𝒩 (FTN). Derive each new construction from the existing theory and state any remaining hypotheses explicitly.
- Every new `inductive` or `structure` declaration requires the user's explicit approval, including in utilities. If the user hasn't already approved the specific declaration, explain what it would introduce and why the existing constructions are insufficient. Ask for approval and wait for it before adding the declaration.
- Keep notation and compiler support separate from mathematical assumptions. Do not introduce axioms, placeholders, or unproved shortcuts.
- Leave Lean changes uncommitted for the user's review.
