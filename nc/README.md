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
bash nc/bootstrap.sh
nc/bin/nc-arm64 bootstrap-arm64
nc/tests/verify-arm64.sh
nc/bin/nc-arm64 compile-arm64 nc/tests/arm64_directory.n -o nc/build/list
nc/build/list nc/tests arm64_directory.n
```

On Apple Silicon, `nc/bootstrap.sh` decompresses the checked-in seed and delegates to its `bootstrap-arm64` command. The running compiler emits stage 1, which compiles stage 2, which compiles stage 3. The driver compares the three signed files byte for byte, prints their SHA-256, and atomically installs stage 3 as `nc/bin/nc-arm64`. The script links `nc/bin/nc` to that executable. Use `bootstrap-arm64 -o <out>` to choose a different destination. With the committed sources, compare the decompressed seed with `nc/bin/nc-arm64` to check reproducibility on the same macOS toolchain.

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

### Native N1 MCP server

Run `plugins/n1/bin/launch-n1-mcp` to build and start `nc/bin/n1-mcp`. The launcher emits a signed, dylib-free Mach-O on Apple Silicon and builds an executable through `nc` and `cc` on Linux. Both builds accept JSONL and Content-Length stdio. Start the binary from the repository root or pass `--root /path/to/N`.

Run `plugins/n1/test/verify-n1-mcp.sh` to exercise the MCP tool contract, including the compiler fixed point, FTN Lean export parity, compile-gated edits, Universal IO, and the PreToolUse hook.

Run these commands from the repository root to build and inspect the standalone graph.

```sh
nc/bin/nc-arm64 compile-arm64 plugins/n1/server/n1_graph.n plugins/n1/server/n1_render.n \
  plugins/n1/server/n1_graph_cli.n -o nc/bin/n1-graph-native
nc/bin/n1-graph-native status
```

### Finite products

Tuples and records are the finite products of $\mathcal T$. They read the same in a function body and in a `theory`, and compile on the C, ARM64 and EL1 targets.

```text
record Point { x, y }                      -- fields may carry an erased type, `x : u64`
mk(a, b) @ U₀ := Point { y = b, x = a }    -- any field order, `Point { x, y }` puns
norm1(p) @ U₀ := p.x + p.y
swap(t) @ U₀ := (t.2, t.1)                 -- (a, b, c) is (a, (b, c)), so c is t.2.2
sum(t) @ U₀ := let (a, b) = t in a + b
area(p) @ U₀ := {
  Point { x, y = height } := p
  x · height
}
```

- A record lowers to one constructor of its own name, and a tuple to the built-in pair. A literal is a constructor call and a projection is a `match` on the constructor tag, so the backends need no product-specific code and no map is allocated.
- Components are evaluated once, in source order, on every target. A projection of a value with another shape exits with status 1.
- `.f` works for every declared record that has the field `f`, at any index. Declare a record before its first literal, projection or pattern. A missing, duplicate or unknown field is a compile-time `[FAIL | FTN-RECORD]`.
- Products are pure at `U₀`. The `@ U₀` badge in these examples is optional. In the head of `match`, `if` and `while`, write a record literal in parentheses.

### Bidirectional Chu bindings

A morphism of $\mathcal N_0$ returns `Pos(witness)` or `Neg(fault)`. Inside a block `{ … }` two bindings scope over the rest of the block.

```text
hv_load_image(path, text) @ [Ram, Sys] := {
  fd := hv_open(path) ⇄ hv_close(fd)                -- acquire ⇄ release
  hv_read_image(fd, text, 0, hv_image_limit() + 1, path)
}
quarter(n) := {
  h :=⁺ half(n)                                     -- forward only
  (q, _) :=⁺ pair(h, 0)
  Pos(q)
}
```

| Form | ASCII | Lowering |
|---|---|---|
| `pat :=⁺ step` | `pat :=+ step` | `step ▷⁺ (pat ↦ rest)` |
| `pat := acquire ⇄ release` | `pat := acquire <=> release` | `acquire ▷⁺ (pat ↦ { out := rest; clean := release; match out { Pos(v) ↦ match clean { Pos(_) ↦ Pos(v), Neg(e) ↦ Neg(e) }, Neg(f) ↦ Neg(f) } })` |
| `x ▷ (v ↦ body)` | `x \|> (v => body)` | binds `v` to `x` in a stack slot |
| `e⊥` | | `match e { Pos(v) ↦ Neg(v), Neg(r) ↦ Pos(r) }` |

- `pat` is a name, `_`, a tuple `(a, b)` or a record pattern `Rec { f, g = y }`. `release` is any expression and reads the names of `pat`.
- A `Neg` from `acquire` or `step` is the value of the block. The rest and `release` do not run.
- Once `acquire` gives `Pos`, `release` runs exactly once after the rest, whether the rest gave `Pos` or `Neg`. A fault of the rest is kept. A fault of `release` surfaces when the rest succeeded.
- `a := f1 ⇄ r1` followed by `b := f2 ⇄ r2` runs `f1`, `f2`, the rest, then `r2`, then `r1`.
- Every form lowers to `match` and stack bindings at parse time. No closure is allocated. The rest after `:=⁺` keeps tail position, so a self-call there is a jump. The rest inside `⇄` is followed by `release` and is not a tail.
- Calls in `acquire`, `release` and `step` are calls of the enclosing morphism and are checked against its grade under `--graded-io`.
- A Chu binding cannot be the last line of its block: `[FAIL | FTN-SYNTAX] … forbids Chu binding without a block result`. After a Chu binding the rest of the block is read as bindings and expressions.
- The flip is written attached to the term it follows: `x⊥`, `Pos(v)⊥`, `(e)⊥`. A free-standing `⊥` is the empty type `Empty`, as before. `(e⊥)⊥` returns `e` with its original tag.
- `stage0_boot.py` reads the same forms, without tuple and record patterns, and emits the same C.

`nc/src/11_hv_host.n` uses these bindings: `hv_run_image` maps the image, loads it, maps RAM, creates the VM and the vCPU and runs the guest in one flat block, and tears down in reverse order.

### Graded IO: pure by default

Under `--graded-io` a morphism without a grade is pure. It is checked at `U₀` with the empty grade set, so it may not reach `Ram`, `Sys`, `Disk`, `In`, `Out` or `Clock`, directly or through any callee. Only a hardware IO boundary carries a grade.

```text
hv_page() := 16384                                     -- pure U₀, no annotation
hv_close(fd) @ [Sys] := __svc(6, fd, 0, 0, 0, 0, 0)    -- hardware boundary
leak(fd) := hv_close(fd)                               -- [FAIL | FTN-EFFECT] Effect violation in leak:
                                                       --   hv_close requires Sys outside @ U₀
```

- `nc/src/11_hv_host.n` follows this rule: its pure morphisms carry no annotation and `build-hv` checks the file under `--graded-io`.
- `stage0_boot.py` applies the same default and prints the same diagnostics.
- The stock runtime `nc/src/09_runtime_n1.n` is still read under `--pure-morphisms` when it is linked into a `--graded-io` program, until it is migrated. A runtime passed with `--runtime` and every user or host file are checked under `--graded-io` in full.

### Cumulative universes

In a `theory` the universes are `U(0) : U(1) : U(2) : …`, also written `U₀`, `U₁`, `U₂` or `U0`, `U1`, `U2`. A declaration is polymorphic in every universe floor it mentions. No header is needed.

```text
let id : Pi(A : U(u), x : A) => A = lam(A, x) => x;    -- u is read from U(u)
thm at_zero : id(Nat, 2) == 2 = refl;                  -- Nat : U₀ gives u = 0
thm at_one : id(NAlg(0), NTop) == NTop = refl;         -- NAlg(0) : U₁ gives u = 1

record Span(u) : U(u + 1) {                            -- (u) declares the floor explicitly
  Src : U(u),
  Tgt : U(u),
  rel : Src -> Tgt -> U(u)
}
let span0 : Span(0) = Span(0) { Src = Unit, Tgt = Empty, rel = lam(_, e) => Empty };
let lift : Span(u) -> Span(u + 1) = …;
let Both(u, v) : U(max(u, v) + 1) = Pair(U(u), U(v));
```

- **Implicit floors.** The free level names of `U(ℓ)` in the type and then the body of a `let`, `thm` or `record` become its floors, in order of first appearance. A name met only in a floor argument, such as the `u` of `Span(u) -> Span(u + 1)`, joins them during elaboration.
- **Explicit floors.** `Name(u, v)` is a group of bare names with no `: Type`. It declares floors, and `Name(0, u + 1)` supplies them first. Value parameters keep the form `(x : A)` and follow the floor group. A declaration with implicit floors and no value parameter, such as `let SpanAlias : U(u + 1) = Span(u)`, takes them the same way, `SpanAlias(0)`.
- **Inferred floors.** Every other call infers its floors from the types of its arguments. Each floor is the least level that admits them.
- A floor argument is a numeral, a level name, `ℓ + k` or `max(ℓ, ℓ′)`. Elsewhere in a theory `A + B` is the sum type and arithmetic stays forbidden.
- `Span(0) { … }` is the record literal `Span { … }` checked at the type `Span(0)`.
- Elaboration only proposes levels. It rewrites the call to the instance `TInst(Name, levels)`, and the kernel checks that term as before. `U(u) : U(u)`, `Span(0) : U(0)` and `Span(u + 1) -> Span(u)` by the identity are type errors.
- The Lean export prints a floor `u` as the universe `nu_u`: `def id.{nu_u} : (A : Type nu_u) -> …`, `Type (max 1 (nu_u + 1))` for `U(u + 1)`, and the instances `id.{1}`, `Span.{0}`. A record is exported as a `def` of nested `N1.Sig`, as before.
- The FTN guard still applies: a post-FTN theory cannot declare a second Chu carrier with any syntax. Use the foundation's `NAlg(u)` for polarized objects.

### Polarized surface in a theory

A `theory` writes maps, dependent function types, sums and Chu duals with the symbols of the function body.

```text
let PolyId : U₁ = (A : U₀) -> A -> A;                         -- Pi(A : U₀) => A -> A
let poly_id : PolyId = A ↦ x ↦ x;                             -- lam(A, x) => x
let konst : (A : U₀, B : U₀) -> A -> B -> A = (A, B) ↦ (x, y) ↦ x;
let typed_id : (n : Nat) -> Nat = (n : Nat) ↦ n;
thm symm_type : ((m, n : Nat) -> m == n -> n == m) == (Pi(m : Nat, n : Nat) => m == n -> n == m) = refl;
let swap : (A : U₀, B : U₀) -> A + B -> B + A = (A, B) ↦ s ↦ match s { inl(a) ↦ inr(a), inr(b) ↦ inl(b) };
thm dual_top : NTop⊥ == NBot = refl;                          -- X⊥ is NDual(X)
```

- `x ↦ b`, `(x, y) ↦ b` and `(x : A, y : B) ↦ b` are maps. `↦` may be written `=>`. An untyped binder takes its type from the expected type, as with `lam`.
- `(x : A) -> B`, `(x : A, y : B) -> C` and `(x, y : A) -> C` are dependent function types. Every name of a group has the type of its group. `A -> B` is unchanged.
- `A + B` is `Sum(A, B)` and associates to the left. A numeral is not a type, so `n + 1` is still rejected as arithmetic, and `ℓ + k` in a floor argument is still a level.
- `X⊥` is `NDual(X)` of the foundation, at the floor of `X`. The theory must have `NDual` in scope, as every theory that reflects the FTN does. A free-standing `⊥` is `Empty`.
- Each form elaborates to the same kernel term as its `lam`/`Pi`/`Sum`/`NDual` spelling, so the two are equal by `refl` and export to the same Lean.

### Deprecation / v3 cleanup

Four spellings remain only as `LEGACY(v2-compat)` aliases. They keep the locked v2 baselines (`nc/ftn/FTN.n`, `nc/nt/FTN_v2_4Pillar.n` and their exports `nc/lean_out/FTN.lean`, `nc/lean_out/FTN_v2_4Pillar.lean`) byte-identical. Both will be removed once the v3 FTN replaces those baselines.

- **`.{u}`**: the universe header `let id.{u} : …` and the instance `id.{0}`. Write `U(u)` or `Name(u)` and let the call infer the floor, or pass it as `Name(0)`.
- **`@ U₀` / `@ U0`**: the optional badge on a pure morphism. It states the `--graded-io` default and can be dropped.
- **`lam` / `fun`**: the map `lam(x, y) => b`. Write `(x, y) ↦ b`, or `(x : A) ↦ b` with a type.
- **`Pi` / `forall`**: the dependent function type `Pi(x : A) => B`. Write `(x : A) -> B`.

All four paths are marked `LEGACY(v2-compat)` in `nc/src/02_parser_emit.n`.

### Remaining migration work

- The Universal IO harness, Linux CI and the non-Apple-Silicon builds use the C target. The MCP bootstrap uses the native fixed point on Apple Silicon.
- Native programs support the `fn` and `enum` programming AST. High-level chalkboard programs need frontend lowering and effect checks. The native runtime still needs the monotonic clock and disk staging, fsync, commit, power-loss injection and hostile read-chunk controls used by the harness. Unsupported calls are diagnosed by the emitter.
- The raw guest path uses a separate typed frontend, fixed guest addresses and HVC calls. Move its remaining programs and VM modes to native entry points, or provide an N1 host implementing their block devices and crash semantics, before retiring `nc/vm/n_hv.c`. The raw Python emitter imports `n_lean.py` for its Lean mode.

## Bootstrap fixed point

Outside Apple Silicon, the C bootstrap (also selected by `bash nc/bootstrap.sh --c` on Linux) compiles the shared compiler sources, including the Mach-O emitter, through C17 with `05_driver.n` linked last:

1. `stage0_boot.py` compiles `nc/src/*.n` to `stage1.c` and builds `nc_stage1`.
2. `nc_stage1` compiles the same sources to `stage2.c` and builds the internal `nc_core` engine.
3. `nc_core` recompiles itself to `stage3.c`.
4. SHA-256 verification asserts `stage1.c == stage2.c == stage3.c` bit-for-bit.

## Conversion regression

Run `nc/tests/verify-poly-typecheck.sh` after the native bootstrap. Pass an older compiler as the first argument to measure a baseline. The test times conversion of independently defined shared type chains at depths 16, 32, 64, and 128. It also checks nested local bindings, cumulative subtyping, and polymorphic instances. Without an argument it then checks the clean universe syntax: implicit and explicit floors, inferred instances, the level errors the kernel must still report, and the Lean export. `NC_POLY_TIMEOUT` sets the per-fixture timeout in seconds.

## Verifying FTN

Use the `n1` MCP tool:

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
