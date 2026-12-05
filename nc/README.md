# The N compiler (`nc`)

This directory holds the single unified self-hosted N compiler and prover (`nc`), the Fundamental Theorem of N proof (`nc/ftn/FTN.n`), its standalone Lean 4.34.1 export (`nc/lean_out/FTN.lean`), and the work-in-progress physics testbed (`nc/toe/ToE.n`).

## Single interface: N1 MCP plugin (`plugins/n1/`)

All agent and developer interaction with N1 goes exclusively through the unified `n1` MCP plugin at [`plugins/n1/`](../plugins/n1/plugin.json) (registered automatically for workspace discovery via [`.agents/plugins.json`](../.agents/plugins.json)). There is no user-facing N CLI and `.n` files are never edited by hand:

- Single eager MCP tool `n1` supporting both HyperTUI/chalkboard commands (`input`: `"/"`, `"show"`, `"go FTN"`, `"? <stmt>"`, `"!run"`, `"!lean"`, `"!export"`) and structured actions (`status`, `ls`, `read`, `search`, `check`, `run`, `write`, `edit`, `apply`, `delete`, `cad_json`, `export_lean`, `export_tex_table`, `check_tex`, `bootstrap`, `verify_ftn`).
- Native chalkboard syntax across `@ U₀..Uₖ` universes, quarantined `obs`/`matches`, and Universal IO (`[Ram, Disk, Sys, In, Out, Clock]`, exhaustive `match`, static `region` bounds, and Disk `fsync`-before-`commit` typestate).
- Every `write`, `edit`, and `apply` is atomically compile-gated by `nc` before touching disk (compiler edits under `nc/src/*.n` must pass the 3-stage fixed point and `nc/ftn/FTN.n` regression check).
- `plugins/n1/hooks.json` enforces MCP-only access at runtime via `PreToolUse` (blocking raw edits to `.n` files and standalone N CLI invocations).

To start the MCP server via Nix:

```bash
nix run .#n1-mcp
```

## Compiler modules (`nc/src/`)

`nc` is written in `.n` across 8 source files compiled to C17:

1. `01_ast_lex.n`: AST definitions and lexer for both the compiler subset and declarative `space`/`theory` specs.
2. `02_parser_emit.n`: parser and deterministic C17 code emitter matching `stage0_boot.py`.
3. `03_poly_hq.n`: arbitrary-precision rationals, multivariate polynomial ring, 4D Hamilton quaternions (`PolyHQ`), and cofactor-tracked Groebner reduction.
4. `04_sos_cad_kernel.n`: exact rational `LDLT` sum-of-squares Positivstellensatz solver and certificate verifier, `s < t` reflection guard, and numeric multi-seed manifold tear/saddle witness finder with rational snapping and parameter sweeps.
5. `05_driver.n`: CLI driver (`compile`, `check`, `cad-json`, `export-lean`, `lean`, `export-tex-table`, `check-tex`), space evaluator, and JSON serializer.
6. `06_mltt_kernel.n`: zero-axiom bidirectional Martin-Lof dependent type theory kernel with cumulative universes `U(0) : U(1) : ...` and Lob/Girard probes.
7. `07_lean_export.n`: standalone `prelude` Lean 4.34.1 exporter for continuous algebraic, Groebner, and SOS `space` certificates.
8. `08_lean_theory_export.n`: standalone `prelude` Lean 4.34.1 exporter for MLTT `theory` blocks and cross-stage reflections.

## Bootstrap fixed point

The MCP server (`bootstrap` action) and CI verification (`nc/bootstrap.sh`) compile `nc/src/01_ast_lex.n` through `nc/src/08_lean_theory_export.n` (with `05_driver.n` linked last) in three stages inside a private build cache:

1. `stage0_boot.py` compiles `nc/src/*.n` to `stage1.c` and builds `nc_stage1`.
2. `nc_stage1` compiles the same sources to `stage2.c` and builds the internal `nc_core` engine.
3. `nc_core` recompiles itself to `stage3.c`.
4. SHA-256 verification asserts `stage1.c == stage2.c == stage3.c` bit-for-bit.

## Verifying FTN

Use the `n` MCP tool:

- `{ "action": "verify_ftn" }` — runs the 3-stage bootstrap, `nc/ftn/FTN.n` check, `nc/lean_out/FTN.lean` parity check, and Lean 4.34.1 verification.
- `{ "action": "check", "path": "nc/ftn/FTN.n" }` — checks FTN.
- `{ "action": "export_lean", "path": "nc/ftn/FTN.n", "print_axioms": true, "verify_lean": true }` — exports and audits zero-axiom Lean 4.

Every `.lean` file in `nc/lean_out/` (`FTN.lean`, `NearsCorridor.lean`, `PlayFrontier.lean`, `Showcase.lean`) starts with `prelude` on line 1 and passes standalone Lean 4.34.1 with zero imports and zero axioms.

## Physics testbed (`nc/toe/rungs/` and `nc/toe/ToE.n`)

Separate from the pure mathematical foundation in `FTN.n`, `nc/toe/rungs/` contains isolated Standard Model representation, gauge-algebra, and perturbative modules (`01_photon.n` through `18_qcd/`) that import `FTN.n` and add standard Lorentz, Dirac, and matrix algebra. Separately, `nc/toe/ToE.n` runs four aggregate audit modules (`01_leptons_and_bosons.n`, `02_quarks_and_forces.n`, `03_loops_and_gauge.n`, `04_electron_2loop_and_gauge_frontier.n`) via `{ "action": "check", "path": "nc/toe/ToE.n" }`.

## Demos

Run a demo space or emit CAD JSON via the `n` MCP tool:

- `{ "action": "check", "path": "nc/demos/showcase.n" }`
- `{ "action": "cad_json", "path": "nc/demos/showcase.n" }`
