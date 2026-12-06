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

Both compiler targets share the following frontend, kernel, exporters and driver.

1. `01_ast_lex.n`: AST definitions and lexer for both the compiler subset and declarative `space`/`theory` specs.
2. `02_parser_emit.n`: parser and deterministic C17 code emitter matching `stage0_boot.py`.
3. `03_poly_hq.n`: arbitrary-precision rationals, multivariate polynomial ring, 4D Hamilton quaternions (`PolyHQ`), and cofactor-tracked Groebner reduction.
4. `04_sos_cad_kernel.n`: exact rational `LDLT` sum-of-squares Positivstellensatz solver and certificate verifier, `s < t` reflection guard, and numeric multi-seed manifold tear/saddle witness finder with rational snapping and parameter sweeps.
5. `05_driver.n`: CLI driver (`compile`, `emit-arm64`, `compile-arm64`, `bootstrap-arm64`, `check`, `cad-json`, `export-lean`, `lean`, `export-tex-table`, `check-tex`), space evaluator, and JSON serializer.
6. `06_mltt_kernel.n`: zero-axiom bidirectional Martin-Lof dependent type theory kernel with cumulative universes `U(0) : U(1) : ...` and Lob/Girard probes.
7. `07_lean_export.n`: standalone `prelude` Lean 4.34.1 exporter for continuous algebraic, Groebner, and SOS `space` certificates.
8. `08_lean_theory_export.n`: standalone `prelude` Lean 4.34.1 exporter for MLTT `theory` blocks and cross-stage reflections.

`10_arm64_macho.n` lowers the programming AST to AArch64 instructions, resolves branches and literals, and writes the Mach-O load commands. Each native program includes the N runtime from `09_runtime_n1.n`. The compiler itself uses this same target and runtime.

## Direct Apple Silicon bootstrap

Run these maintainer checks from the repository root on Apple Silicon macOS.

```sh
nc/bootstrap.sh --arm64
nc/bin/nc-arm64 bootstrap-arm64
nc/tests/verify-arm64.sh
nc/bin/nc-arm64 compile-arm64 nc/tests/arm64_directory.n -o nc/build/list
nc/build/list nc/tests arm64_directory.n
```

`nc/bootstrap.sh --arm64` decompresses the checked-in seed and delegates to its `bootstrap-arm64` command. The running compiler emits stage 1, which compiles stage 2, which compiles stage 3. The driver compares the three signed files byte for byte, prints their SHA-256, and atomically installs stage 3. Use `bootstrap-arm64 -o <out>` to choose a destination. The seed is a binary trust input. To reproduce it independently on the same macOS toolchain, run the C bootstrap below, run `nc/bin/nc bootstrap-arm64`, and compare `nc/bin/nc-arm64` with the decompressed seed using the committed sources. Local source edits change that comparison.

`emit-arm64` writes the unsigned Mach-O image. `compile-arm64` uses the same emitter, sets mode `0755`, launches `/usr/bin/codesign` directly to sign and verify the image, and publishes it by rename. Pass `--runtime <runtime.n>` to supply a runtime path when compiling from another directory. The native executable receives its arguments and environment from dyld, imports zero dylibs, and uses Darwin `svc #0x80` for process and file I/O. `dir_list(path)` returns a vector of immediate entry names in kernel order, excludes `.` and `..`, and returns `nil` on failure.

### Apple Silicon EL1 guests

From the repository root, with the native compiler bootstrapped, run

```sh
nc/bin/nc-arm64 build-hv -o nc/bin/nc-hv
nc/bin/nc-arm64 compile-hv nc/tests/arm64_hypervisor.n -o nc/build/guest.bin
nc/bin/nc-hv nc/build/guest.bin
```

`build-hv` emits the runner directly from `nc/src/11_hv_host.n` and signs it with `com.apple.security.hypervisor`. The runner uses Hypervisor.framework to enter EL1 with the MMU off and separate executable image and writable RAM mappings. The guest image is raw ARM64 code and literals, up to 8 MiB, with entry at the first instruction.

The guest uses `HVC #0` with the operation in `x16` and arguments in `x0` through `x5`. The runner supports exit (1), writes to stdout or stderr (4), and the guest runtime's bounded bump allocator (197). Results come back in `x0`. Other operation numbers return `-ENOSYS`. SMC and unmapped MMIO terminate the run with a diagnostic. The regression `nc/tests/verify-hypervisor.sh` builds from the native seed and checks the guest output, trap handling, compiler fixed point, and FTN export parity.

### Native N1 MCP server on Apple Silicon

Run `plugins/n1/bin/launch-n1-mcp --native` to build and start the signed native server. The resulting `nc/bin/n1-mcp-native` accepts JSONL and Content-Length stdio with MCP protocol version `2024-11-05`. Run the binary from the repository root or pass `--root /path/to/N`. The server indexes the `nc/` source tree when the session starts. Use `/`, `go`, `ls`, `read`, `search` and `status` to inspect it. Pass `{ "action": "guards", "source": "…" }` or `{ "action": "lower-nc", "source": "…" }` to run the static chalkboard front end on inline source. Both actions also accept an indexed `path`.

The default launcher still runs the JavaScript server for the full tool contract, including bootstrap, checks, Lean exports, execution, compile-gated edits and persistent boards. The native server runs graph inspection and chalkboard front-end operations in-process.

Run these commands from the repository root to build and inspect the standalone graph.

```sh
nc/bin/nc-arm64 compile-arm64 plugins/n1/server/n1_graph.n plugins/n1/server/n1_render.n \
  plugins/n1/server/n1_graph_cli.n -o nc/bin/n1-graph-native
nc/bin/n1-graph-native status
```

### Remaining migration work

- The MCP bootstrap and its executable Universal IO harness, the default CI bootstrap, and the non-Darwin build still use the C target. Migrate those callers and the fixed-point checks before deleting `stage0_boot.py` and `nc/runtime/n_rt.h`.
- Native programs support the `fn` and `enum` programming AST. High-level chalkboard programs need frontend lowering and effect checks. The native runtime still needs the monotonic clock and disk staging, fsync, commit, power-loss injection and hostile read-chunk controls used by the harness. Unsupported calls are diagnosed by the emitter.
- The native kernel passes the 302-proof and 30-probe FTN check. Its trigonometric range reduction and series can round differently from Darwin libm. The numeric search for `three_step_chiral_order_alive` selects a different point and reports `2.10734e-08` where the reference export reports `3.332e-08`. Reconcile that witness comment before moving the byte-for-byte Lean export gate to the native backend.
- The raw guest path uses a separate typed frontend, fixed guest addresses and HVC calls. Move its remaining programs and VM modes to native entry points, or provide an N1 host implementing their block devices and crash semantics, before retiring `nc/vm/n_hv.c`. The raw Python emitter imports `n_lean.py` for its Lean mode.

## Bootstrap fixed point

The legacy MCP and CI bootstrap compile the shared compiler sources, including the Mach-O emitter, through C17 with `05_driver.n` linked last:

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
