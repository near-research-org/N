# N Studio

Studio runs a single particle on the lattice. Its color shows the direction of its next one-unit step. The symbol on its surface identifies the current phase.

## Run the program

Studio loads [Math/FTN.n](../../Math/FTN.n) on page load and when you open **Source**. The read-only panel highlights the executing row and shows its index within the period. Reopening unchanged source preserves playback. A changed program starts at tick zero.

The browser interprets one `define` block followed by a matching `dynamize` block. Each indented `with` row pairs a name and an alias with `as`. The definition supplies each field once. Studio supports `position as Origin`, a starting color in the existing XZ plane (Red, Blue, Cyan or Yellow), and `chirality` set to Clockwise, Staticwise or CounterClockwise. Unsupported programs show an error.

Each tick advances to the next declared phase, wrapping after the last row. Equal rows keep distinct indices. In Zeta, the sequence is τ, ι, π, ι. The two Iota rows have different successors. The phase table and the spatial path can have different periods.

## Read the ball

The symbol stays upright and centered on the front of the ball while the camera orbits.

Four small cues identify the signed axes of the selected plane. Their colors and positions on the ball stay fixed across ticks. Rotating the camera changes their projection along with the displayed axes. If two axes line up, one pair of cues sits slightly farther inward so both colors stay visible.

| Axis | +X | −X | +Y | −Y | +Z | −Z |
| --- | --- | --- | --- | --- | --- | --- |
| Color | Red | Cyan | Green | Magenta | Blue | Yellow |

The default model starts clockwise in the +X / +Z plane. Its first step goes along red (+X). Then the ball turns blue (+Z), cyan (−X), and yellow (−Z). After four steps it is back at the origin. The lattice sites are discrete. The camera and playback controls never alter the model.

## Watch a run

- The camera starts centered on the origin. Click or tap the ball to follow it. Click it again, click the background or press Escape to return to the origin. With the ball focused by keyboard, Enter or Space toggles following.
- Drag to orbit. Scroll or pinch to zoom. These gestures keep the selected focus.
- The transport controls reset playback, rewind at double speed, step backward, play or pause, step forward, and fast-forward at double speed. Normal playback advances one tick per second. Reset pauses at tick zero and keeps camera focus.

[program.ts](src/lib/program.ts) interprets the saved file in the browser. [ring-clock.ts](src/lib/ring-clock.ts) computes the spatial step. The comparison test reads the same file through the native N parser and the browser interpreter and compares nine ticks.

## Check and format N files

Run these commands from [Flake/Lean](../../Flake/Lean). The input is standalone N source without a Lean import.

```sh
lake exe n ../../Math/FTN.n
lake exe n ../../Math/FTN.n --ticks 9
lake exe n fmt ../../Math/FTN.n
lake exe n fmt --check ../../Math/FTN.n
lake exe n fmt --write ../../Math/FTN.n
```

The formatter prints to standard output by default. Use `n fmt -` for standard input, `--check` to fail if a file needs formatting, or `--write` to update a checked `.n` file in place. It aligns `as` within each block, leaving four spaces after the longest left side. Definition rows use two spaces and phase rows use four.

Tools can call [N.format](../Formatter.lean) directly. It returns formatted text or an error without doing file I/O. [N.parse](../Parser.lean) reads the program and supplies concrete names and rows to the [verifier](../Verifier.lean). The verifier imports nothing. It checks agreement between headers, field uniqueness and phase alias consistency. Studio applies its own additional limits on drawable programs.

## Local checks

From `N/Studio`, install the locked dependencies with `npm ci` on a fresh checkout.

```sh
npm run typecheck
node --test tests/ring-clock.test.ts tests/ring-view.test.ts tests/billiards.test.ts tests/program.test.ts tests/program-lean.test.ts
npm run build
npm start
```

Open [Studio](http://127.0.0.1:4173/). Keep the server on a trusted network. The separate API provides scratch creation, save, formatting and native execution for existing clients.
