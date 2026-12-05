---
name: n
description: "Work with the single unified self-hosted N compiler (`nc`) and `.n` proofs exclusively through the `n` MCP tool. Use whenever reading, searching, editing, verifying, bootstrapping, or exporting Lean 4 / CAD / TeX from `.n` files."
---

# N (Unified MCP-Only Compiler & Prover)

Use the `n` MCP tool for all `.n` work. Do not edit `.n` files with `edit_file`, `write_file`, or shell commands, and do not invoke any standalone N CLI. All operations run against the single canonical self-hosted `nc` compiler (`nc/src/01_ast_lex.n` through `nc/src/08_lean_theory_export.n`), auto-bootstrapped into a private cache with verified 3-stage fixed-point parity (`stage1.c == stage2.c == stage3.c`).

## `n` MCP Tool Actions

Pass `{ "action": "<name>", ... }` to the `n` tool:

### Workspace Inspection
- `status` — Show resolved repo root, git commit/branch, compiler source fingerprint, 3-stage fixed-point SHA-256, and Lean 4 availability.
- `ls` — List `.n` files (optional `path` subdir, optional regex `pattern`).
- `read` — Read a `.n` file with line numbers (`path`, optional `start_line`, `end_line`).
- `search` — Search across `.n` files (`query`, optional `path` subdir, `regex`, `max_results`).

### Compile-Gated Edits (Atomic)
- `write` — Full-file compile-gated atomic write (`path`, `content`). Stages the file in an isolated overlay, verifies with `nc` (or full 3-stage bootstrap + FTN regression check for `nc/src/*.n`), and commits atomically only on success.
- `edit` — Targeted compile-gated atomic edit (`path`, `target`, `replacement`, optional `replace_all`).
- `apply` — Atomic multi-file transaction (`changes`: array of `{ path, content }` / `{ path, target, replacement, replace_all }` / `{ path, delete: true }`). Required when making coordinated edits across multiple `nc/src/*.n` modules.
- `delete` — Delete a non-core `.n` file (`path`).

### Verification, Analysis & Export
- `check` — Verify a workspace `.n` file (`path`) or inline N snippet (`source`, zero-mutation).
- `cad_json` — Emit structured CAD witness/tear/sweep JSON for `path` or inline `source`.
- `export_lean` — Export standalone `prelude` zero-axiom Lean 4 from `path` or inline `source` (optional `output_path`, `print_axioms`, `verify_lean`).
- `export_tex_table` — Export LaTeX summary table for `path` (optional `output_path`).
- `check_tex` — Verify `\lean{Namespace.decl}` citations in `tex_path` against `path`.
- `bootstrap` — Force a clean 3-stage self-hosted compiler bootstrap and verify `stage1.c == stage2.c == stage3.c`.
- `verify_ftn` — Run end-to-end FTN verification (3-stage bootstrap, 256/256 FTN check, `nc/lean_out/FTN.lean` parity, and Lean 4 kernel check when `lean` is installed).

## Canonical N Syntax (`nc`)

- **Imports & definitions:** `use "nc/..."`, `def f(x, y) = ...`, 0-arg constants `def P5 = quat(2, 1, 0, 0)`.
- **Spaces (continuous CAD / SOS / Groebner):** `space Name (stage k) { var q : HQ on norm_sq(q) == 1; where ...; let ...; reflect alias from Space.claim; claim name: lhs == rhs; claim name: expr >= 0; probe_tear name: ...; probe_saddle name: ...; sweep name (p from a to b steps n): ...; }`.
- **Theories (zero-axiom MLTT with cumulative universes `U(0) : U(1) : ...`):** `theory Name (stage k) { def ...; thm ...; paradox ...; reflect ...; }`.
- **Empirical audits:** `data NAME = val +/- err ...`, `bound NAME <= lim ...`, `audit ...`.
- **Compiler subset (`nc/src/*.n`):** `enum`, `fn`, `let`, `while`, `if`, `match`, `return`.
- **Hurwitz Quaternion (`HQ` / `PureHQ`) primitives:** `quat(w, x, y, z)`, `re`, `im`, `qx`, `qy`, `qz`, `conj`, `norm_sq`, `dot`, `cross`, `comm`, `plaquette`, `compass`, `compass_eig`.
