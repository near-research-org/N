---
name: n1
description: "Work with N1 — the chalkboard mathematics, universe-stratified logic, and Universal IO interface powered by the single unified self-hosted N compiler (`nc`) — exclusively through the `n1` MCP tool. Use for reading, navigating, live chalkboard proving, editing `.n` files, running Universal IO, verifying FTN, and exporting zero-axiom Lean 4."
---

# N1 (Unified Chalkboard, FTN Logic & Universal IO MCP)

Use the `n1` MCP tool for all `.n` work. Never edit `.n` files with `edit_file`, `write_file`, or shell commands, and never run any standalone N CLI. Every return is rendered as a HyperTUI-style chalkboard card with universe/stage/generation state, inline proof/quarantine/IO badges, exact tear diagnostics, and context-sensitive `next:` affordances.

## Core Mental Model of N1 + FTN

Before authoring proofs or modules, read [references/theory_and_ftn.md](references/theory_and_ftn.md) for the full mathematical philosophy, stage architecture, standard library map, and gotchas. In short:

- **4D Hurwitz-Quaternion Foundation (`HQ`), No Separate `Complex` Type:** `nc/ftn/FTN.n` (Stages 0–7) proves the two-sided continuum pinch `16D -> 8D -> 4D <- 2D` and continuous Lyapunov trichotomy (`dV/dt < 0` constructible, `= 0` unitary boundary, `> 0` refutable). 4D `HQ` natively embeds `R` (`re(q)`) and `C` (`quat(x, y, 0, 0)` with `qx(q)`, `i^2 = -1`, `conj(q)`, multiplicative `norm_sq(q)`). Never invent a parallel `Complex` record in `theory`.
- **Two Cooperating Engines (`space` + `theory`):**
  - `space` runs exact symbolic `PolyHQ` algebra (`CertRefl`, `CertIdeal`, `CertSOS`) and CAD boundary witnesses (`probe_tear`, `probe_saddle`). Keep SOS degree `<= 4` and project real scalars with `re(q)` / `re(q)^2`.
  - `theory` runs zero-axiom predicative MLTT (`U(0) : U(1) : ...`, polarized Chu / `NAlg.{u}` duality `Pos <-> Neg`, strict Löb reflection barrier `s < t`, mandatory structural termination via `nat_ind` / `bool_ind` / `sum_ind` / `eq_ind`).
- **Proof Honesty & Generality:** Declare main results as `unconditional theorem` (hard-gated by `nc` against uninstantiated hypotheses with `[FAIL | COND-BLK]`). Use `lemma` for helper implications. Treat finite numerical checks as base cases, not general proofs. Do not run Lean 4 export (`!lean` / `export_lean`) unless explicitly requested.

## Essential Standard Library Reuse Map

Reuse existing verified modules via `use` + `reflect` instead of re-deriving basic arithmetic, primes, or series:
- `nc/ftn/FTN.n` (Stages 0–7): `FTN_Omega_Maximality` (`add`, `nat_zero_ne_succ`, `nat_succ_inj`, `nat_eq_dec`), `FTN_RecursiveCompass_Chain` (`prime_norm_multiplicative`), `FTN_Synthesis` (`Chu`, `cperp`, `polarized_dn_completeness`, `ftn_theorem`), `FTN_HQ_Ceiling_Spine` (`hq_s4_amitsur_levitzki`), `FTN_NTheory_Ceiling` (`NAlg.{u}`), `FTN_Ceiling_Synthesis` (`ftn_ceiling_theorem`).
- `nc/lib/stdlib.n` & `nc/lib/categories.n` (macro `def`s): `dot3`, `dot4`, `spin_act`, `lyapunov_dV`, Hurwitz primes `P3`, `P5`, `P7`, 24-cell unit `h1`, Chebyshev `cheb2..7`, 8D Octonions, 16D Sedenions, `M_2(R)`, `alt2..4`.
- `nc/lib/analysis.n` (Stage 8, `N_Constructive_Analysis`): `add`, `LeNat`, `CauchySeq`, `partial_sum`, `ConvergentSeries`, `series_comparison_test`, `limit_nonneg_from_partial_sums`, `NSeriesObj`.
- `nc/lib/number_theory.n` (Stage 9, `N_Number_Theory`): `mul`, `add_zero_r`, `add_succ_r`, `mul_one_l`, `mul_one_r`, `mul_dist_l`, `mul_assoc`, `Divides`, `GtOne`, `IsPrime`, `partial_prod`, `finite_euler_product_nonvanishing`, `DirichletSeries`, `NEulerObj`.
- `nc/lib/l_functions.n` (Stages 9–10): `N_LFunction_HQ` (`hq_norm_multiplicative`, `hq_euler_factor_eq_norm_sq`, Non-CM `S_3` Euler SOS), `N_GRH_And_NonCM_Foundation` (`GRH_LFunction_Data`, `grh_all_finite_euler_products_nonvanishing`, `grh_to_nalg`).
- `nc/lib/grh/01_hq_rat_floor.n` (Stages 10–11) & `nc/lib/grh/02..21` (Stages 12–51+): native `HQ` complex slice (`GRH_HQ_Floor`), `n_add_comm`, `n_mul_comm`, concrete `ZInt` (`ZEq`, `ZLe`) and `Rat` (`QEq`, `QLe`, `q_sum`), plus general `Nat` sums (`16_general_nat_ring_and_sums.n`) and `ZInt`/`Rat` ring & order laws (`19_general_rat_ring_and_order.n`).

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
- `"!lean"` / `"!lean verify"` — Export standalone `prelude` zero-axiom Lean 4 (only when explicitly requested).
- `"!export [path.n]"` — Render or compile-gated write the live board to a `.n` file.

### Repository Operations (`input` or structured `action`)
- `status`, `ls [dir]`, `read <path> [start] [end]`, `search <query>`
- `check <path>` (or `source`), `cad_json <path>`, `run <path>` (with `stdin`, `chunk_size`, `crash_after_writes`, `disk_state`)
- `write`, `edit`, `apply` (atomic multi-file transaction), `delete` — all atomically compile-gated before touching disk (compiler edits under `nc/src/*.n` must pass the 3-stage native ARM64 self-hosted fixed point + FTN 302/302 & 30 CAD/Löb probes).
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
- `law hurwitz_four_square(a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄) @ U₀ : ... = ...` (proved symbolically by `nc`)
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
