# Zed Support for N (`Kernel/Zed`)

Local Zed dev extension, Docker Lean LSP bridge, workspace tasks, and Unicode symbol snippets for N's custom Lean 4 syntax (`Kernel/Sugar.lean`) and containerized Lean 4.37.1 toolchain (`n-dev`).

## Kernel modules

`Kernel/Verifier.lean` starts with `module` and `prelude` and has no imports. It defines the selectors, phases, continuation products and equality witnesses in namespace `N` using only `Sort 0` and `Sort 1`.

`Kernel/Sugar.lean` imports the kernel for its compile-time commands and tracks state metadata. `Kernel/N.lean` declares Polarity and Evolution and re-exports the kernel and syntax with this header.

```lean
module
prelude
public import Verifier
public meta import Sugar
```

## Domain foundations

| Root module | First axis | Second axis | Construct |
| --- | --- | --- | --- |
| `N` | Polarity (`θ`) | Evolution (`ε`) | Prime (`ℙ`) |
| `ComputerScience.IO` | Memory (`μ`) | Compute (`λ`) | Register (`ℛ`) |
| `StandardModel.Constants` | Charge (`q`) | Helicity (`χ`) | Spin (`σ`) |
| `Langlands.Tensors` | Contravariant (`𝒰`) | Covariant (`𝒟`) | Tensor (`𝒯₁¹`) |

`N` exports the type `Prime`, its opening state `ℙ` and its automatically deduced opposite `ℙ̄`. Both `module` clients with `public import N` and ordinary clients with `import N` can use them. The fixed point `─ and ∅` has a separate trace.

`Langlands.Tensors` imports only `N`. Lattice, Calculus, Trigonometry and Primes import Tensors. Lagrangian uses both Tensors and Calculus. The two factors in `ζ₂²` are primes, so `Langlands.Primes` can check cancellation of `ℙ` and `ℙ̄` directly.

## Tensor ranks

Write `X_q^p` with **Time first** (subscript `q`, free `ε` slots) and **Memory second** (superscript `p`, free `θ` slots). Each nested product contributes its free slots, including products imported from other modules. A field pinned to a selector contributes none.

| Alias | Time | Memory |
| --- | ---: | ---: |
| `𝒯₁` | 1 | 0 |
| `𝒯¹` | 0 | 1 |
| `𝒯₁¹`, `σ`, `Σ` | 1 | 1 |
| `𝒯₂`, `∇₂` | 2 | 0 |
| `𝒯²`, `ψ²` | 0 | 2 |
| `𝒯₃¹` | 3 | 1 |
| `Σ₂²`, `ℱ₂²`, `γ₂²`, `𝕊₂²`, `ζ₂²` | 2 | 2 |

A bare alias allows only `(1, 0)`, `(0, 1)` or `(1, 1)`. If either count exceeds one, write every nonzero index, including a one on the other axis. Once any index appears, an omitted axis means zero. Omit zero indices entirely. Positive multi-digit ranks such as `ℤ¹⁰` and `ℤ²⁰` are valid. A structure with no free slots cannot have a tensor alias.

## Standard Model

`StandardModel/Constants.lean` defines `Charge`, `Helicity`, `Spin as σ`, `Field as ℱ₂²` and Planck units (`ℓ`, `t`, `c`, `ℏ`/`h`, `E`, `p`, `m`). It starts with

```lean
prelude
import N
```

`StandardModel/Higgs.lean` and `StandardModel/Photon.lean` start with `prelude` and `import StandardModel.Constants`. Higgs defines `ℋ` with two free slots and the static state `H` at `─ and ∅`. Photon defines `γ₂²` and checks the photon cycle and cancellation using the imported Spin states.

## Computer Science

`ComputerScience/IO.lean` uses the same header as Constants. Memory (`μ`) and Compute (`λ`) reuse the selector glyphs. In `structure Register as ℛ`, `Memory as ↓` pins the first field to `Memory.Ephemeral`. Each row checks that pin and advances Compute through `↻ ∅ ↺ ∅`. The last tick returns to `↻`.

`ComputerScience/QByte.lean` groups ternary selectors into QPair (`ψ²`), QNibble (`ψ⁴`) and QByte (`ψ⁸`), high half first. Its `module` header publicly imports `N`. The bitwise operations lift `N.Counter` and `N.combine` through each pair.

`ComputerScience/String/ASCII.lean` imports `ComputerScience.QByte`. The `encode ASCII as 𝒜` river names each character and supplies eight collapsed qubits (`↑` or `↓`), most significant first. Use `␣` for `ASCII.Space` and escaped identifiers such as `«!»` for punctuation. The `encode` command records the verified table in its defining module. Each entry produces a QByte and a proof that it reduces to its code point. The C backend reads those nested constructors from the replayed module and checks all 128 bytes before emitting the table.

`Experimental/Hello.lean` imports `ComputerScience.Process` and `ComputerScience.String.ASCII`. Its three rows describe one reversible transaction.

```lean
dynamize Process
    with ↑Hello ␣ world and ↻
    then ────── ─ ───── and ∅
     and ↓Hello ␣ world and ↺
```

Any two-field structure with a polarity axis (`↑ ─ ↓`) followed by an unpinned evolution axis (`↻ ∅ ↺`) can use these rows. The first field stays neutral, whether pinned to `─` or left unpinned. For example, after importing `ComputerScience.String.ASCII`, declare `structure Tape with Cell as ─ and Drive as ε` and use `dynamize Tape` with the same rows. An existing `as` alias selects a member of the structure family. A fresh name after `as` names the transaction witness.

The words must match exactly. The first neutral segment includes the arrow column, each `␣` takes a single bar, and each later segment matches its word. The arrow is a direction marker. Only payload characters and spaces occupy QBytes. Kernel equality witnesses check cancellation to eight neutral qubits per character and recovery of the positive sequence by inverting the dual.

Lean 4.37.1 also accepts a `module` client of `N`. A file importing `StandardModel.Constants`, `StandardModel.Higgs`, or `StandardModel.Photon` must itself omit `module`.

## What's Included

1. **Dev extension (`Kernel/Zed/`)** — `id = "n-lean4"`
   - Preserves all standard Lean 4 highlighting, indentation, bracket matching, doc-comment Markdown injection, textobjects, and the marketplace `lean4` extension's `lean4-lsp` + built-in Lean snippets. Both extensions provide the same language name. On macOS, check the `Lean 4` entry in `~/Library/Application Support/Zed/extensions/index.json` after reloading. It should select `n-lean4` and `lean_n`.
   - Patches `Julian/tree-sitter-lean` (pinned rev `916c44f4d89c970f66dd34a49e7ce848f4d29e72`) into a non-colliding grammar `lean_n` that recognizes:
     - A colon-less `enumerate` opens with `with`, has zero or more `or` rows, and closes with `and`. Lean and nLint reject a final `or` as an unclosed cycle.
     - `enumerate <Name> [as <Alias>]:` with entries such as `Neutrality as ─`, `Staticwise as ∅` and `Counter-clockwise as ↺`. Hyphens and spaces join words in Lean names, so the last entry defines `Evolution.CounterClockwise` in the Evolution axis.
     - `structure <Name> [as <Alias>]:` with named fields such as `Current Phase as θ`. Join fields with `and` on one line or across lines. Without a colon, use `with` for the first field. A single field completes the structure. Add further fields with `and`. Products of structures such as `structure Photon as γ₂²: Prime and Prime` supply component constructors to `dynamize`.
     - A family can have several structures with distinct symbols. In `Langlands/Lattice.lean`, `structure Integers as ℤ` gives the first product both names. Each later declaration such as `structure Integers as ℤ²` defines its own type, constructor (`ℤ².mk`) and fields (`ℤ².Base`, `ℤ².Axis`). Use `dynamize <Name> as <Alias>` to select a specific member of a family for a trace.
     - `recurse <Name> [as <Alias>]:` with `A ⇄ B`, `A ⇅ B`, or `A`
     - `dynamize Spin as σ` can reuse a structure alias. `dynamize Field as γ₂²` can introduce a fresh alias with its own trace names and the same constructors as `Field`. A static fixed point takes one row, such as `with ─ and ∅ as H`. For a four-phase cycle, write `with`, two `then` rows and a final `and`. Lean checks all four ticks, including the full phase at the return. The header colon is optional.
     - A single-state row ending in `as r` also defines `r̄` (U+0304) by applying `N.Counter` to both ternary axes. The opposite cycle is checked automatically. Declaring it again or writing `as r̄` is an error. Lean tracks the full phase of each alias so the two neutral crossings have different successors. In a product of two such states, `with r and r` starts a named cycle. A final `and ─ and ∅` checks both sums of the preceding pair and contributes no extra product state.
     - `dynamize σ with ↑ and ↻:` and `dynamize «γ₂²» with ↑ and ↻, ↑ and ↻:` with one state per row. The original `, and with` spelling still works. Rows and observations accept both `─ and ↻` and `─ ↻`. The tick after the final state of a periodic trace must return to its initial phase. Coupled rows may end in an observation such as `as ─ ∅`. A static observation or static evolution in every component halts the system. With no explicit observation, opposite evolutions in a pair of explicit tuples reduce to a kernel-checked static result on the first such step. The trace ends at the halt.
     - `type` and `function` declarations (`public protected type ... : Sort 1 := ...`, `public protected function ... : ... := ...`)
   - Consistent Zed One Dark color scheme:
     - Keywords (`enumerate`, `structure`, `recurse`, `dynamize`, `as`, `with`, `or`, `then`, `and`, `type`, `function`) -> `@keyword` (purple `#b477cf`)
     - Full type names (`Polarity`, `Evolution`, `Prime`, `Photon`) -> `@type` (cyan `#6eb4bf`)
     - Shorthand symbols (`θ`, `ε`, `ℙ`, `γ₂²`, `ℰ`, `ℬ`, `𝔼`, `𝔹`, `𝕌`, `σ`, `ℱ₂²` and other header aliases, in both headers and bodies/terms) -> `@property` (red `#d07277`)
     - Balanced selectors (`↑`, `─`, `↓`, `↻`, `∅`, `↺`) and named states in traces (`r`, `r̄`, etc.) and legacy arrows (`→`, `←`) -> `@constant` (warm gold `#dfc184`)
     - Coupling operators (`⇄`, `⇅`, `↔`, `↕`) -> `@operator` (cyan `#6eb4bf`)
     - Variant words, field words and function names -> `@function` (blue `#73ade9`)
   - Lists `enumerate`, `structure`, `recurse`, `dynamize`, `type`, and `function` declarations in Zed's symbol outline (`Cmd+Shift+O`).
   - Auto-indents immediately when pressing Enter after trailing `:` or `:=` on block and declaration headers (`config.toml` `increase_indent_pattern` + `indents.scm`).
2. **Docker Lean LSP bridge (`Kernel/Zed/bin/lean-lsp-docker.py` + `.zed/settings.json`)**
   - Routes `lean4-lsp` for this workspace into `docker exec -i n-dev` (`Lean 4.37.1` + `Flake/Lean/.lake` volume) using `Problems.toml` (which requires both `N` and `mathlib`), rewriting `file://` URIs and paths bidirectionally between the macOS host and `/workspace/N`.
   - `bin/lake-zed.sh` routes file workers to the same workspace. For the five source roots it expands the core Lake source root to its canonical Docker path in a temporary TOML file. This lets Lake match the modules and apply the `linter.defProp` exception only to `Verifier`. `N` and all domain clients run with `linter.defProp = true`.
   - Seeds `/tmp/n-zoneinfo/UTC` inside `n-dev` with `TZDIR=/tmp/n-zoneinfo TZ=UTC` so Lean 4.37.1's watchdog does not crash on missing `/etc/localtime`.
   - Enables `"document_folding_ranges": "on"` for `"Lean 4"` in `.zed/settings.json` and replaces Lean's partial `imports` fold with an exact `0..last_header_line` (`kind: "imports"`) folding range for the complete header of each module.
   - Inlay hints are disabled. Coupled rows can show an explicit observation such as `as ─ and ∅`.
   - On a header or step, use **Cmd+.** and select **Dynamize: autofill cycle until closure or halt**. The edit regenerates steps from the header or first vertical row, retaining comments and explicit observations. It adds three rows for a four-phase cycle or one for direct cancellation, and offers no edit at a fixed point. It reads named successors from earlier closed blocks in the current buffer and direct imports from ComputerScience, StandardModel and Langlands. Open buffers take precedence over saved files. It tracks both neutral crossings separately and uses a four-phase cycle for legacy arrows. Lean checks the resulting field types and closure or halt.
3. **Unicode symbol snippets (`Kernel/Zed/snippets/lean 4.json`)**
   - Symlinked to `~/.config/zed/snippets/lean 4.json` (Zed resolves per-language snippets by lowercase language name: `"Lean 4"` -> `lean 4.json`).
   - Use `mu` for `μ`, `lambda` for `λ`, and `reg` or `calr` for `ℛ`.
   - Use `sigma` or `spin` for `σ`, `field` or `calf` for `ℱ₂²`, and `rbar`, `gbar`, `bbar`, `wbar` or the matching `anti` color names for barred states.
   - Use `electric` or `efield` for `ℰ`, `magnetic` or `bfield` for `ℬ`, `bbe` for `𝔼`, and `bbb` for `𝔹`.
   - Use `neutral`, `bar`, `mid` or `dash` for `─` and `static`, `empty`, `halt` or `zero` for `∅`.
   - Provides quick autocomplete prefixes: `polarity`/`theta` (`θ`), `eps`/`evolution`/`epsilon` (`ε`), `primitive`/`prime`/`bbp` (`ℙ`), `primebar` (`ℙ̄`), `contravariant` (`𝒰`), `covariant` (`𝒟`), `tensor` (`𝒯₁¹`), `uni`/`universe`/`bbu` (`𝕌`), `photon` (`γ₂²`), `gamma` (`γ`), `interact`/`couple`/`lr`/`rl` (`⇄`), `vinteract`/`ud` (`⇅`), `leftrightarrow`/`iff` (`↔`), `updown` (`↕`), `up` (`↑`), `right` (`→`), `down` (`↓`), `left` (`←`), `cw`/`clockwise` (`↻`), `ccw`/`counterclockwise` (`↺`), `pi` (`π`), `tau` (`τ`), `hbar` (`ℏ`), `tp` (`tₚ`), `lp` (`ℓₚ`), `ep` (`Eₚ`), `pp` (`pₚ`), `mp` (`mₚ`), `forall` (`∀`).
4. **Formatting and highlighting**
   - Vertical `dynamize` blocks align `with`, `then`, and `and` under the eight-character keyword. Single states align the left value under the end of the type name and the right value under its alias. Paired states align explicit observations across body rows.
   - Open `N` as the worktree root. On save, Zed pipes the buffer through `Kernel/Zed/bin/n-fmt.py`. It right-aligns river connectors under the header keyword and aligns named entries in each encoding, enumeration and structure, including hyphenated and multi-word names. It skips the header using the same rules as the LSP bridge and treats the combining macron in barred states as zero-width.
   - The workspace sets Lean semantic tokens to `off` so Tree-sitter controls the colors. Lean diagnostics and navigation still use the language server.
5. **Workspace tasks (`.zed/tasks.json`)**
   - Ready-to-run Zed tasks (`task: spawn`) for `lake build`, `lake lint`, `lake test`, combined verification, `lake build ComputerScience StandardModel`, the Zed integration tests, and rebuilding the sugar grammar.

## Checking rivers and the bridge

Run these commands from the repository root with `n-dev` running.

```sh
docker exec -w /workspace/N/Flake/Lean n-dev env -u GIT_DIR -u GIT_WORK_TREE \
  sh -ec 'lake build && lake lint && lake test'
env -u GIT_DIR -u GIT_WORK_TREE python3 -B -m unittest discover -v -s Kernel/Zed/tests
# On the Zed host after building the grammar cache
env -u GIT_DIR -u GIT_WORK_TREE python3 -B Kernel/Zed/tests/check_grammar.py -v
```

`lake build` builds the kernel, ComputerScience, StandardModel, Langlands, Experimental, `nLint` and `nCompile`. Both `lake lint` and `lake test` check 17 modules including `Verifier`, `N`, four ComputerScience modules, three StandardModel modules, all six Langlands modules, `Experimental.Hello` and `Experimental.UNSAT`. The test driver calls `axiom-audit --allow=` separately for each module because the auditor filters declarations by a single root. The Python suite checks formatting, indexed structure ranks, valid and invalid traces, and imported state metadata. Its JSON-RPC harness opens 19 workspace files through the bridge, waits for Lean diagnostics, checks header folds, and restores both Photon traces with the Cmd+. code action in memory. The suite also runs directly in `n-dev` if Python 3 is available there.

## Running a verified river as C11

From `Flake/Lean` in a prepared Lake workspace, run the following commands. The Docker image supplies the auditor, Lean toolchain and Clang with libc headers.

```sh
lake build
for module in N ComputerScience.IO StandardModel.Constants StandardModel.Higgs StandardModel.Photon \
              Langlands.Primes Langlands.Lagrangian Langlands.Trigonometry Experimental.UNSAT Experimental.Hello
do
  lake exe nCompile "$module" --out "/tmp/$module.c" &&
    clang -std=c11 -O2 -Wall -Wextra -Werror "/tmp/$module.c" -o "/tmp/$module" &&
    "/tmp/$module" || break
done
```

`Compiler` reads the built module and imported river metadata without running module initializers. It replays the verifier and river definitions in an empty Lean kernel before writing C. Run `lake build` again after source edits. As with Lean itself, use trusted build artifacts from the same toolchain.

Only traces and reversible transactions defined by the target module run. `N` prints the forward and counter Prime cycles and the static trace. `Langlands.Primes` prints only the `ζ₂²` cancellation. Constants prints forward and counter traces for Spin and Action. Higgs prints the static trace. Photon prints the propagation cycle, its counter cycle and the cancellation. Imported definitions remain available for checking and resolving state names. For Hello, C checks each positive, neutral and dual qubit and reconstructs the output from the dual before writing exactly `Hello world` to stdout. A phase counter distinguishes the two neutral crossings. Each runner computes the next phase, compares all fields and phases against the witness, and checks the final return or static result. A mismatch writes the witness name to stderr and exits with status 1. The Python tests compile the emitted C with host Clang and exercise both successful traces and deliberately broken transitions.

## Balanced enumeration checks

Sugar checks recognized ternary families before generating selectors. It factors `Posi-tiv-ity` and `Nega-tiv-ity` around `Neutral-ity`, and checks the earlier root of `Counter-clockwise` against `Clockwise`. The prototype recognizes the endings `-ity` and `-wise` and can infer a common suffix for other signed families. Ordinary names such as `A` and `B` need no morphological markers.

Each ternary variant has a transparent `.counter` proof. For example, `Evolution.Staticwise.counter` witnesses the fixed point of `N.Counter`. Binary selectors use `N.flip` and four-state phases retain `N.halfTurn`.

## Header Folding & Auto-Fold Note

- The line 1 chevron folds lines 1–2 in `Verifier.lean`, `Constants.lean`, `Higgs.lean`, `Photon.lean` and `IO.lean`, lines 1–3 in `Compiler.lean`, `QByte.lean`, `Lagrangian.lean` and `Hello.lean`, lines 1–4 in `N.lean`, and lines 1–5 in `Sugar.lean`.
- **Auto-folding on first open:** Zed does not currently have a native setting to auto-fold imports or header blocks on first file open (`auto_fold_dirs` applies only to the project/outline panels). However, Zed's default `"restore_on_file_reopen": true` automatically remembers your folded header per file once collapsed (`Cmd+Option+[` on line 1 or clicking the line 1 chevron).

## Why the grammar is patched

Upstream `Julian/tree-sitter-lean` only accepts standard Lean declarations (`def`, `theorem`, `structure ... where`, etc.). When it encounters `enumerate Polarity as θ:`, `structure Spin as σ:`, `structure Photon as γ₂²:`, or `public protected function ...`, the parser enters error recovery, drops custom keywords and names from the CST, and collapses the rest of the file into `(ERROR ...)` nodes.

Extending `grammar.js` in `Kernel/Zed/grammar/patch_grammar.py` adds `encode_block`, `enumerate_block`, `structure_block`, `recurse_block`, `dynamize_block`, and `choice('def', 'type', 'function')` on `def`, eliminating all parse errors while keeping `type`, `as`, and `function` valid as ordinary variable/parameter names in expressions.

## Install / Reload in Zed

The grammar builder `Kernel/Zed/scripts/build-grammar-repo.sh` resets the local grammar cache at `~/.cache/n-zed/tree-sitter-lean-n` and commits the generated parser on its `n-sugar` branch. For an uncommitted development rebuild, patch the pinned upstream files, run Tree-sitter generation and build the WASM with the WASI compiler flags from the script. Reload the existing dev extension to use the new WASM.

1. **Load/reload the syntax extension (1 step in Zed):**
   - Command Palette (`Cmd+Shift+P`) -> **`zed: install dev extension`** -> select `Kernel/Zed`.
   - Keep the marketplace **Lean 4** (`lean4`) extension installed alongside it: `lean4` provides `lean4-lsp` and Lean's built-in snippets, while `n-lean4` overrides the `"Lean 4"` grammar (`lean_n`) and queries. (If an earlier `n-lean-sugar` dev extension is still listed in `zed: extensions`, you can uninstall it.)
2. **Restart Lean LSP (1 step in Zed):**
   - With `n-dev` running, open a Lean file and run **`editor: restart language server`** (`Cmd+Shift+P`).
   - `.zed/settings.json` only applies to the `N` workspace; other Lean repos on your Mac continue using host `lake`.
3. **Snippets:**
   - Install the user file once from the repository root. Keep the space in the filename. [Zed 1.33.0](https://github.com/zed-industries/zed/blob/v1.33.0/crates/language_core/src/language_name.rs) lowercases the language name and strips path separators. The extension manifest omits snippets to avoid duplicate completions.

     ```sh
     mkdir -p "$HOME/.config/zed/snippets"
     ln -s "$PWD/Kernel/Zed/snippets/lean 4.json" "$HOME/.config/zed/snippets/lean 4.json"
     ```

## Adding Future `Kernel/Sugar.lean` Syntax

1. Add the syntax macro to `Kernel/Sugar.lean` and allow its syntax kind in `Flake/Lean/Lint.lean`, then rebuild with `lake build Sugar nLint` in `n-dev`.
2. Update `Kernel/Zed/grammar/patch_grammar.py`, `Kernel/Zed/languages/lean4/highlights.scm`, `outline.scm`, and `indents.scm` (if needed).
3. Only if the grammar changed, run `Kernel/Zed/scripts/build-grammar-repo.sh` (or the Zed task **`N: rebuild Zed sugar grammar`**).
4. In Zed, run **`zed: install dev extension`** on `Kernel/Zed` (or **`zed: reload extensions`**).
