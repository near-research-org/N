# The N compiler (`nc`)

This directory holds the self-hosted N compiler and prover (`nc`), the Fundamental Theorem of N proof (`nc/ftn/FTN.n`), its standalone Lean 4.34.1 export (`nc/lean_out/FTN.lean`), and the work-in-progress physics testbed (`nc/toe/ToE.n`).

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

```bash
./nc/bootstrap.sh
```

The script compiles `nc/src/01_ast_lex.n` through `nc/src/08_lean_theory_export.n` (with `05_driver.n` linked last) in three stages:

1. `stage0_boot.py` compiles `nc/src/*.n` to `nc/build/stage1.c` and builds `nc/bin/nc_stage1`.
2. `nc_stage1` compiles the same sources to `nc/build/stage2.c` and builds `nc/bin/nc`.
3. `nc` recompiles itself to `nc/build/stage3.c`.
4. `cmp` and `sha256sum` / `shasum -a 256` verify `stage1.c == stage2.c == stage3.c` bit-for-bit within the checkout.

## Verifying FTN

Run the full verification script (bootstrap, `nc check`, Lean 4.34.1 export check, and zero-axiom audit):

```bash
./nc/verify_ftn.sh
```

Or run individual commands directly:

```bash
./nc/bin/nc check nc/ftn/FTN.n
./nc/bin/nc export-lean nc/ftn/FTN.n -o nc/lean_out/FTN.lean
lean nc/lean_out/FTN.lean
```

To print axioms for every exported theorem:

```bash
./nc/bin/nc export-lean nc/ftn/FTN.n -o /tmp/FTN_axioms.lean --print-axioms
lean /tmp/FTN_axioms.lean
```

Every `.lean` file in `nc/lean_out/` (`FTN.lean`, `NearsCorridor.lean`, `PlayFrontier.lean`, `Showcase.lean`) starts with `prelude` on line 1 and passes standalone Lean 4.34.1 with zero imports and zero axioms.

## Physics testbed (`nc/toe/rungs/` and `nc/toe/ToE.n`)

Separate from the pure mathematical foundation in `FTN.n`, `nc/toe/rungs/` contains isolated Standard Model representation, gauge-algebra, and perturbative modules (`01_photon.n` through `18_qcd/`) that import `FTN.n` and add standard Lorentz, Dirac, and matrix algebra. Separately, `nc/toe/ToE.n` runs four aggregate audit modules (`01_leptons_and_bosons.n`, `02_quarks_and_forces.n`, `03_loops_and_gauge.n`, `04_electron_2loop_and_gauge_frontier.n`) checking specified models and literature loop expressions against named measurements using exact-rational `data`, `bound`, and `audit` checks:

```bash
./nc/bin/nc check nc/toe/ToE.n
```

## Demos

Run a demo space or emit CAD JSON:

```bash
./nc/bin/nc check nc/demos/showcase.n
./nc/bin/nc cad-json nc/demos/showcase.n
```
