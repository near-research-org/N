# N CLI

For a fresh local checkout, install the pinned axiom auditor once from the repository root. The [Docker workspace](../Flake/README.md) already includes it.

```sh
mkdir -p Flake/Lean/.lake/packages
git clone https://github.com/leanprover-community/axiom-audit.git Flake/Lean/.lake/packages/axiomAudit
git -C Flake/Lean/.lake/packages/axiomAudit checkout --detach 9f7d1e50aa9fe18a0223a66b9863f496a3d46440
```

From [Flake/Lean](../Flake/Lean), run `lake build n` to create `.lake/build/bin/n`.
Use `lake exe n` to build and run in one command.

```sh
file=../../Math/Primitives.n
lake exe n --parse "$file"
lake exe n --format --check "$file"
lake exe n --lint "$file"
lake exe n --verify "$file"
lake exe n --compile "$file" > /tmp/Primitives.nvm
lake exe n --run /tmp/Primitives.nvm --ticks 9
```

The quickest way to play a program is `lake exe n --run ../../Math/Primitives.n`. Use `-` to read standard input. The original `n FILE`, `n FILE --ticks COUNT` and `n fmt` forms remain available.

## Particle scenes

In [Primitives.n](../Math/Primitives.n), each `dynamize` block declares a particle. The first field begins with `with` and the next begins with `and`. The direction accepts a compass letter or a full name, ignoring case.

```text
dynamize North     as N
    with Direction as N
     and Position  at 1, 0, 0
```

| Direction | North | South | Up | Down | East | West |
| --- | --- | --- | --- | --- | --- | --- |
| Symbol | N | S | U | D | E | W |
| Axis | +X | −X | +Y | −Y | +Z | −Z |
| Color | Red | Cyan | Green | Magenta | Blue | Yellow |

`Position` is `Origin` or three comma-separated integers in X, Y, Z order. All declarations start together at tick zero. Earlier Cartesian directions such as `x`, `x̅`, `+Y` and `-Z` still work.

Each free primitive advances one lattice edge per tick. A meeting requires the same position at the same integer tick. Opposite primitives that cross midway along an edge swap positions and keep moving. N resolves simultaneous meetings from the same incoming state.

The six primitives start at the six neighbors of the origin and head outward. Each alias repeats its direction so the source, grid and ball use the same notation. They never meet, so the declarations alone describe the scene.

In [the Photon example](Studio/tests/fixtures/photon.n), the optional block below names the merged particle and checks where the listed particles first meet. Omitting it leaves the motion unchanged.

```text
dynamize Photon as γ
  with τ + ι at 1, 0, 1
```

A meeting can include two to six distinct signed directions. For example, `with τ + ι + π at Origin` names a three-way meeting of declared particles.

When exactly two opposite primitives meet, they collapse irreversibly into one stationary gray Zero (`0`). The meeting point is a fixed point with period 1 and translation (0, 0, 0). Studio uses the incoming history only for replay and rewind.

After contact, a pair remains bound. On each step, including while the two particles are apart, add their current directions to get `s`. Each direction `v` becomes `s v conjugate(s) / 2` using quaternion multiplication. For perpendicular inputs this half-turn exchanges the two directions. Applying it again restores them, so both particles arrive one sum away from the meeting. For opposite inputs the formula gives zero for both steps.

In a meeting of three or more primitives, even one containing opposites, each participant follows every ordering of the others' steps in superposition, then takes its own step last. For a group of size k following this rule, all paths rejoin after k ticks, displaced by the sum of the incoming directions.

In this example γ appears at (1, 0, 1) on tick 1. On tick 2, τ takes +Z and ι takes +X. On tick 3, γ appears at (2, 0, 2). The pattern repeats every two ticks with translation (1, 0, 1). A scene closes when every particle repeats its state under a common translation and no further encounter interrupts the pattern.

The CLI prints tick zero and a sample around each new encounter. Use `--ticks N` to print up to N consecutive frames starting with tick zero. Playback stops if a meeting contains duplicate directions or an established group encounters another participant.

## Composites

[Composites.n](../Math/Composites.n) imports the six directions from [Primitives.n](../Math/Primitives.n) and lists each unordered pair of distinct primitives once. All 15 pairs share one lattice and one clock. Each meeting has its own coordinates and its own two inputs. Each particle starts one step from the meeting point, heading toward it.

```text
import Primitives

dynamize NorthEast as NE
    with N and E
      at 3, 0, 3
```

The three opposite pairs (`N and S`, `U and D`, `E and W`) share the header `dynamize Zero as 0`. Each leaves one Zero at its own meeting point. The other 12 pairs split and rejoin every two ticks, advancing by the sum of their directions per period. From tick 0 through tick 4 the visible counts are 30, 15, 27, 15 and 27.

The Lean theorem [`N.pair_cycle`](Compiler.lean) checks two applications of the same step rule against the compiled phases and displacement for both orders of every distinct pair.

The [Math mask](../Math/Composites.Math.n) labels each pair by its displacement over one period. Add the signed units and write the terms in `i`, `j`, `k` order. For example, `with j and -i` gives `-i+j`, while `with k and -k` gives `0`. Each sum is a single display alias. The incoming steps determine the motion.

The [Computation mask](../Math/Composites.Computation.n) supplies six known composite symbols and leaves nine as `?`. The [Physics mask](../Math/Composites.Physics.n) leaves all 15 unknown. Each mask uses the matching primitive labels for inputs and axes.

```sh
lake exe n --verify ../../Math/Composites.n
lake exe n --run ../../Math/Composites.Computation.n --ticks 4
lake exe n --compile ../../Math/Composites.n > /tmp/Composites.nvm
lake exe n --run /tmp/Composites.nvm --ticks 4
```

The CLI resolves imports and masks from sibling files. For stdin, pass the required files explicitly in this order. The base composite file needs only `--import`.

```sh
lake exe n --base ../../Math/Composites.n --import ../../Math/Primitives.n \
  --labels ../../Math/Primitives.Math.n --run --json - < ../../Math/Composites.Math.n
```

## Masks and unknown symbols

The [Math](../Math/Primitives.Math.n) and [Computation](../Math/Primitives.Computation.n) primitive files use a symbol directly after `dynamize`. A named primitive such as `dynamize Red as r` keeps the `as` clause.

```text
dynamize i
    with Direction as i
     and Position  at 1, 0, 0

dynamize -i
    with Direction as -i
     and Position  at -1, 0, 0
```

The filename identifies the notation. The CLI matches a primitive by its base name when present. For a new name or a bare symbol it uses the unique starting position. In [Composites.Math.n](../Math/Composites.Math.n), the same meeting written as `with N and E` in the base file is written as `with i and k`. The meeting point and cycle stay the same.

Math uses the quaternion units `i`, `j`, `k` and their opposites `-i`, `-j`, `-k`. [Physics](../Math/Primitives.Physics.n) uses Red, Green and Blue with the symbols r, g and b. Their opposites are AntiRed, AntiGreen and AntiBlue, written r̅, g̅ and b̅.

The [Computation mask](../Math/Primitives.Computation.n) gives each particle a three-bit code in red, green, blue order. Positive directions use one-hot encoding and negative directions use one-cold encoding. The subscript identifies the single `1` in a one-hot code or the single `0` in a one-cold code. Bits follow coordinate order from left to right, with X at index 0, Y at 1 and Z at 2.

```text
dynamize 100
    with Direction as OneHot₀
     and Position  at 1, 0, 0

dynamize 011
    with Direction as OneCold₀
     and Position  at -1, 0, 0
```

The header's bit string identifies the particle in an import. N preserves leading zeros. Direction words can repeat. Editing one changes that axis label in the language server, CLI and compiled playback. The base file supplies the motion.

Use `?` for an unknown symbol in a mask or an ordinary declaration such as `dynamize North as ?`. Several particles can show `?` and remain distinct. Both source and compiled playback display the literal question mark. `--lint` prints one warning per unknown symbol and exits successfully if these are the only warnings. You still need concrete directions and positions.

The CLI looks for `Primitives.n` beside the mask. When reading a mask from standard input, supply the base path explicitly.

```sh
mask=../../Math/Primitives.Math.n
lake exe n --lint "$mask"
lake exe n --run "$mask" --ticks 3
lake exe n --base ../../Math/Primitives.n --run --json - < "$mask"
```

## Commands

[Cli.lean](Cli.lean) reads arguments, handles files and prints diagnostics. Each command selects a path through the language tools.

```text
.n → Parser ┬→ Formatter
            ├→ Linter
            └→ Verifier → Compiler → Runtime
```

| Command | What it does |
| --- | --- |
| [`--parse`](Parser.lean) | Print declarations as JSON, preserving source line numbers and row order. |
| [`--format`](Formatter.lean) | Align `as` and `at` in each block, keep comments and repair indentation. Print by default, compare with `--check`, or update a `.n` file with `--write`. |
| [`--lint`](Linter.lean) | Check naming conventions and warn about unknown symbols. |
| [`--verify`](Cli.lean) | Check particle definitions and any declared meeting. Report closure or an unresolved encounter when present. For a phase table, check the definition and phases. |
| [`--compile`](Compiler.lean) | Write a scene with its initial conditions and optional named meeting, or a cycle of symbol instructions. |
| [`--run`](Runtime.lean) | Run source or a compiled stream. The loader checks the instructions before execution. |
| [`lsp`](Lsp.lean) | Serve semantic highlighting and checked playback over stdin and stdout. |

Formatting and linting are optional. For example, a duplicate field can be formatted and saved while verification still rejects it. A naming warning has no effect on verification or execution. Exit status 1 means the selected check failed or an error occurred. Status 2 means incorrect usage.

The language server and `n --run --json -` return the same checked model. Scene output includes `particles`, the optional `interaction`, the first `collision`, and `events` with members and a mixed vector. A particle's optional `axisSymbol` gives the direction word when it differs from the header symbol in `mask.rows`. Each event's `phases` array describes the site offsets, members and directions for one period. An empty array indicates an unresolved meeting. The `closure` field gives the start tick, period and translation, or `null` if no recurrence was established. A [phase program](Studio/tests/fixtures/cycle.n) still returns its definition, fields, dynamics header and one verified cycle.

## Editor support

From `Flake/Lean`, point an LSP client at `.lake/build/bin/n` with the single argument `lsp`. The process uses standard LSP framing over stdio and opens no port. It keeps open documents in memory, accepts full-text changes and returns `textDocument/semanticTokens/full` with UTF-16 offsets. The editor chooses the colors.

For primitive playback, send `workspace/executeCommand` with command `n.playback` and one argument containing the open document's `uri`. A mask also supplies the open base document's `baseUri`. Both refer to text sent through `didOpen` or `didChange`. Studio uses the CLI for composite imports.

Highlighting recognizes keywords, names, fields, phases, aliases and `--` comments on incomplete lines. It requires no verification. The token rules live in [Lsp.lean](Lsp.lean) and reuse the parser's identifier check.

## Lean integration

The small [`import N` module](../Flake/Lean/N.lean) re-exports the library for Lean clients. Use `N.parseDocument` for scenes, cycles and imported interactions. For scenes, `N.compileScene` checks the particle definitions and `N.traceScene` checks the optional meeting and computes events and closure. For cycles, `N.parse`, `N.verify`, `N.compile` and `N.Code.atTick` remain available.

From `Flake/Lean`, `lake test` audits the verifier with an empty axiom allowlist. For the CLI, proof of periodicity and comparison against Studio, run the following from the repository root.

```sh
node --test N/Studio/tests/cli.test.ts N/Studio/tests/program-lean.test.ts N/Studio/tests/composites*.test.ts
```
