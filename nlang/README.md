# `nlang/`: self-hosted N compiler and prover (`nc`)

`nlang/` holds the self-hosted `.n` compiler and prover `nc`, the Fundamental Theorem of N proof (`nlang/ftn/FTN.n`), its standalone Lean 4.34.1 export (`nlang/lean_out/FTN.lean`), and the work-in-progress physics testbed (`nlang/toe/ToE.n`).

## Compiler modules (`nlang/src/`)

`nc` is written in `.n` across 8 source files compiled to C17:

1. `01_ast_lex.n`: AST definitions and lexer for both the compiler subset and declarative `space`/`theory` specs.
2. `02_parser_emit.n`: parser and deterministic C17 code emitter matching `stage0_boot.py`.
3. `03_poly_hq.n`: arbitrary-precision rationals, multivariate polynomial ring, 4D Hurwitz quaternions (`PolyHQ`), and cofactor-tracked Groebner reduction.
4. `04_sos_cad_kernel.n`: exact rational `LDLT` sum-of-squares Positivstellensatz solver, certificate verifier, `s < t` reflection guard, and 4D `S^3` CAD tear/saddle/sweep engine.
5. `05_driver.n`: CLI driver (`compile`, `check`, `cad-json`, `export-lean`, `lean`), space evaluator, and JSON serializer.
6. `06_mltt_kernel.n`: zero-axiom bidirectional Martin-Lof dependent type theory kernel with cumulative universes `U(0) : U(1) : ...` and Lob/Girard probes.
7. `07_lean_export.n`: standalone `prelude` Lean 4.34.1 exporter for continuous algebraic, Groebner, and SOS `space` certificates.
8. `08_lean_theory_export.n`: standalone `prelude` Lean 4.34.1 exporter for MLTT `theory` blocks and cross-stage reflections.

## Bootstrap fixed point

```bash
./nlang/bootstrap.sh
```

The script compiles `nlang/src/01_ast_lex.n` through `nlang/src/08_lean_theory_export.n` (with `05_driver.n` linked last) in three stages:

1. `stage0_boot.py` compiles `nlang/src/*.n` to `nlang/build/stage1.c` and builds `nlang/bin/nc_stage1`.
2. `nc_stage1` compiles the same sources to `nlang/build/stage2.c` and builds `nlang/bin/nc`.
3. `nc` recompiles itself to `nlang/build/stage3.c`.
4. `cmp` and `shasum -a 256` verify `stage1.c == stage2.c == stage3.c` bit-for-bit.

## Verifying FTN

Run the full verification script (bootstrap, `nc check`, Lean 4.34.1 export check, and zero-axiom audit):

```bash
./nlang/verify_ftn.sh
```

Or run individual commands directly:

```bash
./nlang/bin/nc check nlang/ftn/FTN.n
./nlang/bin/nc export-lean nlang/ftn/FTN.n -o nlang/lean_out/FTN.lean
lean nlang/lean_out/FTN.lean
```

To print axioms for every exported theorem:

```bash
./nlang/bin/nc export-lean nlang/ftn/FTN.n -o /tmp/FTN_axioms.lean --print-axioms
lean /tmp/FTN_axioms.lean
```

Every `.lean` file in `nlang/lean_out/` (`FTN.lean`, `NearsCorridor.lean`, `PlayFrontier.lean`, `Showcase.lean`) starts with `prelude` on line 1 and passes standalone Lean 4.34.1 with zero imports and zero axioms.

## Physics testbed (`nlang/toe/ToE.n`)

`nlang/toe/ToE.n` imports four work-in-progress modules (`01_leptons_and_bosons.n`, `02_quarks_and_forces.n`, `03_loops_and_gauge.n`, `04_electron_2loop_and_gauge_frontier.n`) that test Near's Hypothesis against laboratory measurements using exact-rational `data`, `bound`, and `audit` checks:

```bash
./nlang/bin/nc check nlang/toe/ToE.n
```

## Demos and HyperTUI CAD server

Run a demo space or emit CAD JSON:

```bash
./nlang/bin/nc check nlang/demos/showcase.n
./nlang/bin/nc cad-json nlang/demos/showcase.n
```

Start the local CAD server for HyperTUI:

```bash
python3 nlang/hypertui_cad_server.py
```

In HyperTUI:

- `:o! http://127.0.0.1:7778/`
- `:cad_prove "<declarative .n space>"`
- `:load_preset showcase`
- `:append_claim "claim ..."`
