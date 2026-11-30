# `N` Language Compiler (v0.1 — Bend 2 ↔ Lean 4)

A clean, pure, total compiler and verifier for the **`N`** mathematical & physical modeling language, implemented in **Bend 2** and backed by the **Lean 4** kernel and the distilled unified core in [`kernel/`](../kernel/README.md).

## Repository Layout

- **[`kernel/`](../kernel/README.md)** — The ONE unified pure Lean 4.34.1 core foundation (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`, `Kernel.Conservation`, umbrella `Kernel.lean`, strict DAG, zero Mathlib, zero `sorry`, zero custom axioms).
- **[`tests/`](../tests/README.md)** — All 13 proof-first FAQ stress-tests (`tests/faq/math/` + `tests/faq/physics/` + compile-time `tests/faq/Congruence.lean`) and unsolved benchmarks (`tests/open/`).
- **`src/`** — The **`N`** language compiler and verifier (Bend 2 ↔ Lean 4) + `NCore.lean` runtime bridge importing `Kernel` directly so syntax and foundation can never drift (legacy `N/FTN.lean` and `flake.nix` remain untouched).
- **[`scripts/verify.sh`](../scripts/verify.sh)** — One-command end-to-end verification of `kernel/`, `tests/faq/`, Python scoreboards, and `src/`.

## Architecture

```
  file.n  ──▶  Lexer.bend  ──▶  Parser.bend  ──▶  EmitLean.bend  ──▶  Lean 4 + NCore + Kernel
                (pure/total)     (pure/total)       (pure/total)        (zero-sorry kernel + #eval)
```

- **Zero `@unsafe`, zero custom foreign C/JS glue:** Every `.bend` module passes `bend <file> --check-only` with `ALL PROOFS CHECK`. File I/O and Lean execution (`lean --stdin`) use Bend 2 `Base`'s built-in `File.*` and `Process.run` effects (no temporary files on disk).
- **Zero `sorry`, zero custom axioms:** Every bare claim and `law` is proved automatically by `NCore.ftn_auto` and audited via `#print axioms` against Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Zero foundation drift:** `src/NCore.lean` imports `Kernel` directly; `kernel/` never imports `NCore` or `tests/`.

### Files in `src/`

| File | Role |
|---|---|
| [`src/NCore.lean`](./NCore.lean) | Lean 4 surface algebra (`Time`, `Spin`, `Dual`, `BiQuat`, `Aff`, `Pure3D`, polymorphic `+ - * ^`, `ToString` for `eval`, `ftn_auto`) backed directly by `Kernel` |
| [`src/AST.bend`](./AST.bend) | Core AST and token datatypes (`Data`-kinded) |
| [`src/Lexer.bend`](./Lexer.bend) | Pure total indentation-aware lexer (`#` comments, `!=`, `->`, positional superscripts `⁰`–`⁹`, symbols, identifiers, integers) |
| [`src/Parser.bend`](./Parser.bend) | Pure total Pratt / precedence-climbing expression parser + indentation-aware statement/law parser |
| [`src/EmitLean.bend`](./EmitLean.bend) | Pure total Lean 4 code generator with refinement-type expansion (`Vec3`, `UnitSpin`, `UnitVec3`) |
| [`src/Host.bend`](./Host.bend) | Pure Bend 2 host bridge (`Host.read_file`, `Host.run_lean`) over `Base`'s `File` and `Process.run` |
| [`src/main.bend`](./main.bend) | CLI (`emit`, `check`, `run`) with `[eval ...]` extraction and axiom auditing |
| [`src/examples/`](./examples) | Runnable examples (`hello.n`, `spin.n`, `powers.n`, `fail.n`) |

## Language Surface (v0.1)

- **Top-level forms:**
  - Bare claims: `2 + 2 = 4`, `2³ = 8`, `qi² = -qone`
  - Concrete evaluation: `eval qi * qj`, `eval 2¹⁰`, `eval frame(qi, vec(1, 0, 0))`
  - Definitions: `let k: Time = 2`, `def double_cross(a: Vec3, b: Vec3) -> Spin = 2 * cross(a, b)`
  - Indented or inline laws:
    ```
    law spin_keeps_energy(field: Vec3, spin: Vec3):
        perp(cross(field, spin), spin)
    ```
    Inside a `law` block: `let name = expr`, `require cond`, `hint claim`, and the final claim.
- **Types:**
  - `Time` (`Number`, `Rat`) → `Rat`
  - `Spin` (`Quat`) → `QuatQ`
  - `Vec3` → `Spin` with automatic `Pure3D` (`w = 0`) hypothesis in laws
  - `UnitSpin` → `Spin` with automatic `energy u = 1` hypothesis in laws
  - `UnitVec3` → `Spin` with both `Pure3D` and `energy u = 1` hypotheses in laws
  - `Dual` → `DualQ`, `BiQuat` → `BiQuatQ`, `Nat` → `Nat`
- **Operators (lowest to highest precedence):** `=`, `!=` < `+`, `-` < `*`, `/` < `^` (including positional Unicode superscripts `x²`, `x³`, `2¹⁰`, `(a + b)²`) < unary `-` < calls/parens.

## Quickstart

### 0. One-command full verification

```bash
./scripts/verify.sh
```

### 1. Verify the Bend 2 compiler modules

```bash
bend src/AST.bend --check-only
bend src/Lexer.bend --check-only
bend src/Parser.bend --check-only
bend src/EmitLean.bend --check-only
bend src/Host.bend --check-only
bend src/main.bend --check-only
```

### 2. Compile `.olean` cache (outside the git tree)

```bash
OLEAN_DIR=/tmp/n_olean
mkdir -p "$OLEAN_DIR/Kernel"
for m in Rules Algebra Analysis Conservation; do
  LEAN_PATH="$OLEAN_DIR" lean -o "$OLEAN_DIR/Kernel/$m.olean" "kernel/$m.lean"
done
LEAN_PATH="$OLEAN_DIR" lean -o "$OLEAN_DIR/Kernel.olean" kernel/Kernel.lean
LEAN_PATH="$OLEAN_DIR" lean -o "$OLEAN_DIR/NCore.olean" src/NCore.lean
```

### 3. Emit and verify `.n` files

```bash
# Inspect generated Lean 4
LEAN_PATH="$OLEAN_DIR" bend src/main.bend emit src/examples/hello.n

# Verify laws and run evals (JS lane)
LEAN_PATH="$OLEAN_DIR" bend src/main.bend check src/examples/hello.n
LEAN_PATH="$OLEAN_DIR" bend src/main.bend check src/examples/spin.n
LEAN_PATH="$OLEAN_DIR" bend src/main.bend check src/examples/powers.n

# False conjectures are rejected by the Lean 4 kernel (exits nonzero)
LEAN_PATH="$OLEAN_DIR" bend src/main.bend check src/examples/fail.n
```

### 4. Compile to a native binary

```bash
bend src/main.bend -o /tmp/n_cli
LEAN_PATH="$OLEAN_DIR" /tmp/n_cli check src/examples/spin.n
```

Environment variables:
- `N_LEAN_PATH` (takes precedence) or `LEAN_PATH`: directory containing `NCore.olean`, `Kernel.olean`, and `Kernel/*.olean`.
- `N_LEAN_BIN`: optional explicit path to the `lean` executable (falls back to `lean` on `PATH`, then `$HOME/.elan/bin/lean`).
