---
name: n1
description: "Work with N1 — the chalkboard mathematics, universe-stratified logic, and Universal IO interface powered by the single unified self-hosted N compiler (`nc`) — exclusively through the `n1` MCP tool. Use for reading, navigating, live chalkboard proving, editing `.n` files, running Universal IO, verifying FTN, and exporting zero-axiom Lean 4."
---

# N1 (Unified Chalkboard & Universal IO MCP)

Use the `n1` MCP tool for all `.n` work. Never edit `.n` files with `edit_file`, `write_file`, or shell commands, and never run any standalone N CLI. Every return is rendered as a HyperTUI-style chalkboard card with universe/stage/generation state, inline proof/quarantine/IO badges, exact tear diagnostics, and context-sensitive `next:` affordances.

## Using the Single `n1` Tool

Pass either a concise HyperTUI / chalkboard command in `input`, or explicit structured parameters (`action`, `format: "chalkboard" | "json"`):

### HyperTUI Navigation & Live Chalkboard (`input`)
- `"/"` or `"graph"` — Open the N1 Universe & Proof Graph index (live board + Fundamental Theorem of N + stdlib + demos + rungs).
- `"go <node>"` or `"open <path>"` — Navigate to any node (`go FTN`, `go stdlib`, `go n1_hurwitz_ledger`, `go showcase`, `go 01_photon`).
- `""` or `"show"` — Display the active crash-safe chalkboard `@N1 / <name> [@ U₀ · gen=N]`.
- `"new category Name @ U₀"` (or `space` / `theory`) — Start a fresh chalkboard module at `@ U₀..Uₖ`.
- `"<N1 statement(s)>"` — Verify live through all N1 static guards + exact symbolic `nc` prover, and commit atomically (or roll back with exact tear/guard diagnostics). Separate multiple lines with newlines or `;;`.
- `"? <statement>"` — Zero-mutation probe: checks a claim, law, tear, or IO function without mutating the board and reports exact tear residues or repair hints.
- `"rm <line>"`, `"undo"`, `"!clear"` — Edit or revert the live board.
- `"!run [stdin]"` — Execute the active chalkboard's Universal IO `fn main()` on the deterministic virtual IO/Disk harness.
- `"!lean"` / `"!lean verify"` — Export standalone `prelude` zero-axiom Lean 4 (optionally verified by Lean 4.34.1).
- `"!export [path.n]"` — Render or compile-gated write the live board to a `.n` file.

### Repository Operations (`input` or structured `action`)
- `status`, `ls [dir]`, `read <path> [start] [end]`, `search <query>`
- `check <path>` (or `source`), `cad_json <path>`, `run <path>` (with `stdin`, `chunk_size`, `crash_after_writes`, `disk_state`)
- `write`, `edit`, `apply` (atomic multi-file transaction), `delete` — all atomically compile-gated before touching disk (compiler edits under `nc/src/*.n` must pass 3-stage fixed point `stage1.c == stage2.c == stage3.c` + FTN 256/256).
- `export_lean`, `export_tex_table`, `check_tex`, `bootstrap`, `verify_ftn`.

## N1 Chalkboard Syntax

### 1. Universe Architecture (`@ U₀` .. `@ Uₖ`)
- `category Name @ U₀ (stage 5) { ... }` — Unified pure math + quarantined `obs` + Universal IO module at lowest universe `@ U₀`.
- Pure math (`math`, `law`, `prove`) MUST live at `@ U₀`; annotating a pure `U₀` block as `@ U₆` is rejected as universe inflation.
- `reflect alias from Space.decl` enforces strict `s < t` reflection arrow of time above the Fundamental Theorem of N (`FTN`).

### 2. Chalkboard Math & Logic
- Unicode chalkboard glyphs and ASCII aliases both work natively:
  - `·` (`*`), `−` (`-`), `÷` (`/`), `≠`, `≤`, `≥`, `→`, `⇒`, `↔`, `¬`, `⊥`, `⊤`
  - `x²`, `x³`, `x⁴`, `‖q‖²`, `‖a, b, c, d‖²`, `⟨a, b⟩`, `Re(q)`, `Im(q)`, `V̇(q, dq)`, `gap(q)`
  - Types & constants: `ℍ` (`HQ`), `ℍ₀` (`PureHQ`), `ℝ` (`R`), `ℝ≥0` (`R_nonneg`), `ℂ` (`C`), `P₃`, `P₅`, `P₇`, `h₁`, subscripts `a₁..a₉`
- `math norm_sq(a, b, c, d) @ U₀ = ‖a, b, c, d‖²`
- `law hurwitz_four_square(a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄) @ U₀ : ... = ...` (proved symbolically by `nc`, exported to zero-axiom Lean 4!)
- Bare chalkboard claims & refutations: `‖a·b‖² = ‖a‖²·‖b‖² # norm_mult`, `refute Re((a·b)·c) = Re((b·a)·c) # chiral_3step`

### 3. Quarantined Observations (`obs`)
- `obs P5_NORM = 5 ± 0` or `obs MAX_ZERO_GAP ≤ 0`
- `norm_sq(2, 1, 0, 0) matches P5_NORM` and `refute norm_sq(2, 1, 0, 0) matches P13_NORM`
- `obs` symbols are strictly forbidden inside `math`, `law`, `prove`, `claim`, `let`, or `fn` bodies.

### 4. Universal IO (Graded Effects & Crash-Safe Disk Typestate)
- Typed memory & sums: `const`, `struct`, `enum`, `region BUF: u8[32]`, `region STATE: LedgerState`
- Pure functions carry `@ U₀`: `fn mix_crc(a: u64, b: u64) @ U₀ → u64 { ... }` (cannot touch `Ram`, `Disk`, `Sys`, `In`, `Out`, or `Clock`).
- IO functions declare explicit effect sets: `fn main() [Ram, Disk, Sys] → u64 { ... }` (or `[In, Out]`, `[Clock]`).
- Disk crash-safety typestate: `disk.write(...)` moves Disk `Clean → Dirty`; `disk.fsync()` restores `Dirty → Clean`; `disk.commit(...)` is rejected at compile time unless Disk is `Clean`.
- `match` on `enum` values must be exhaustive; static out-of-bounds `region` indices (`BUF[32]` on `u8[32]`) are rejected at compile time.
