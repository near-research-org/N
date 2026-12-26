# N Studio

Studio opens [Math/Primitives.n](../../Math/Primitives.n). The six primitives occupy the nearest lattice points around the origin. Press **Play** or **Step forward** to move them outward. The panel icon in the upper right opens the source sidebar. Explorer stays pinned on the left of the tab row.

## Composites

In the sidebar, open [Composites.n](../../Math/Composites.n). All 15 pairs share the same lattice, camera and playback controls. Each meeting point comes from its coordinates in the file.

| Tick | Visible balls | What you see |
| --- | --- | --- |
| 0 | 30 | Two incoming primitives per pair |
| 1 | 15 | Three gray Zeros and 12 other composites |
| 2 | 27 | The three Zeros stay put while the other 12 pairs split and exchange steps |
| 3 | 15 | The 12 moving pairs rejoin at translated points |
| 4 | 27 | The moving pairs split again |

When a pair splits, each primitive keeps its own symbol and color while moving one step along the other primitive's axis. For example, Up stays green as South pushes it south, and South stays cyan as Up pushes it up. Only the shared site shows the composite symbol and mixed color.

The three blocks for `N and S`, `U and D` and `E and W` share the header `dynamize Zero as 0`. Each pair [collapses irreversibly](../README.md#particle-scenes) into one gray ball labeled `0` at its own meeting point. Rewinding shows the incoming primitives from the recorded history. During forward playback a Zero stays in place forever.

Studio holds the scale through the first reunion, then zooms out as the particles travel farther. Select a merged pair to follow its midpoint through the split. Select an individual particle to follow it through later meetings.

Step forward once in [Composites.Math.n](../../Math/Composites.Math.n) to see the 12 signed sums and three zeros. Each sum gives the displacement over a complete cycle. For example, NorthWest combines `i` and `-k` into `i-k`. The [Physics](../../Math/Composites.Physics.n) and [Computation](../../Math/Composites.Computation.n) masks still use `?` for 15 and nine unknown symbols respectively.

## Run the program

Open a mask file such as **Primitives.Math.n** to switch symbols on the balls and axes. The particles, colors and motion stay the same. Math uses a minus sign for the opposite of `i`, `j` or `k`. Physics uses an overbar for the anticolor of Red, Green or Blue.

| Notation | North | South | Up | Down | East | West |
| --- | --- | --- | --- | --- | --- | --- |
| [Primitives](../../Math/Primitives.n) | N | S | U | D | E | W |
| [Math](../../Math/Primitives.Math.n) | i | -i | j | -j | k | -k |
| [Physics](../../Math/Primitives.Physics.n) | r | r̅ | g | g̅ | b | b̅ |
| [Computation](../../Math/Primitives.Computation.n) | `100` (OneHot₀) | `011` (OneCold₀) | `010` (OneHot₁) | `101` (OneCold₁) | `001` (OneHot₂) | `110` (OneCold₂) |

In **Primitives.Computation.n**, the `dynamize` header supplies the three-bit symbol on each ball and in Composites imports. The `Direction` field labels the positive axes `OneHot` and the negative axes `OneCold`. The subscript follows coordinate order, with X at index 0, Y at 1 and Z at 2. Opposite directions flip all three bits.

In **Explorer**, expand **Primitives** or **Composites** to find the base file and its masks. These folders group the existing files in the sidebar only. Opening a file creates a tab or selects its existing tab. Use × to close a file. Closing the last file returns to Explorer and leaves the scene visible.

Type directly into the editor. Studio saves automatically after a short pause, including incomplete syntax. Switching files, closing a tab or hiding the sidebar keeps pending writes active. If the file changed on disk, Studio preserves your edits in the tab and reports the conflict.

An unknown symbol displays as `?` in either the base file or a mask. The [N linter](../README.md#masks-and-unknown-symbols) warns about each unknown symbol. The program still compiles and runs.

Editing the running file is available over loopback and the configured Tailscale hostname. Anyone with access to Studio over those addresses can save changes. The existing save endpoint checks the original file contents and replaces the file atomically. Saving never requires a successful parse.

Studio starts the checkout's `n lsp` automatically. The `n.playback` command returns the checked primitive model from the same source snapshot used for highlighting. Studio uses the CLI for composite imports. After a short pause in typing, the editor sends the current draft to `POST /api/highlight` on the same Studio server. This endpoint requires editor access. It sends the text to the language server in memory and closes that document after each request. Highlighting and autosave run independently.

Studio reloads the saved file on page load, when opening the source preview and after saving. If a draft cannot run, Studio shows the error and keeps the source accessible for editing.

Base and Physics use named headers such as `dynamize North as N` and `dynamize Red as r`. Math and Computation use the symbol alone, as in `dynamize i` and `dynamize 100`. Each header is followed by `with Direction as …` and then `and Position at …`. The direction sets the color. One tick moves the particle one lattice edge along that axis.

| Direction | North | South | Up | Down | East | West |
| --- | --- | --- | --- | --- | --- | --- |
| Axis | +X | −X | +Y | −Y | +Z | −Z |

The example intentionally repeats each compass letter in the declaration and its `Direction` field. The alias labels the ball. The direction controls its motion and color. A compound label such as `NE` identifies the two incoming directions.

Each primitive starts one step from the origin in its direction. At tick t its position is (t + 1) times that direction. The six paths stay disjoint, so each block can run independently.

## Watch a run

- The camera starts centered on the origin, with equal spacing between the six neighbors. Click or tap the ball to follow it. Click it again, click the background or press Escape to return to the origin. With the ball focused by keyboard, Enter or Space toggles following.
- Drag to orbit. Scroll or swipe across the unit symbols above the scale bar. The centered symbol is the current unit. The bar always measures one of the displayed units. Scroll back to **ℓₚ** for the fitted particle view.
- One lattice edge represents 1 ℓₚ. The **Gpc** view spans the approximate [observable diameter](https://www.nasa.gov/science-research/astrophysics/how-big-is-space-we-asked-a-nasa-expert-episode-61/) of 92 billion light-years. A marker locates particles smaller than a pixel. Scale changes only affect the camera.
- The viewer uses React Three Fiber with Three.js and Drei. A single open grid follows the coordinate plane through the focus. At the horizon it switches to the more visible vertical plane. At wide scales the grid skips intermediate lines, keeping each line on an integer coordinate.
- The transport controls reset playback, rewind at double speed, step backward, play or pause, step forward, and fast-forward at double speed. Normal playback advances one tick per second. Reset pauses at tick zero and keeps camera focus.

The [N runtime](../Runtime.lean) computes encounters and checks for a repeating pattern. [program.ts](src/lib/program.ts) uses those events to draw each tick. The default scene has no encounters. Programs with a `dynamize` phase table still play the original single-particle cycle.

## Check and run the same file

From [Flake/Lean](../../Flake/Lean), use the [N CLI](../README.md) to verify the scene and compare its output with Studio.

```sh
lake exe n --verify ../../Math/Primitives.n
lake exe n --run ../../Math/Primitives.n --ticks 9
```

Studio additionally checks that the fields describe a particle it can draw.

## Local checks

From `N/Studio`, install the locked dependencies with `npm ci` on a fresh checkout. Both `npm run dev` and `npm run build` build the local CLI using Lake in `Flake/Lean`. Run `npm run build:cli` after changing Lean files during development. The production server needs the checkout and its built `Flake/Lean/.lake/build/bin/n` executable.

```sh
npm run typecheck
node --test tests/ring-clock.test.ts tests/ring-view.test.ts tests/billiards.test.ts tests/program.test.ts tests/program-lean.test.ts tests/cli.test.ts tests/lsp.test.ts tests/composites*.test.ts tests/source-edit.test.ts
npm run build
npm start
```

Open [Studio](http://127.0.0.1:4173/). Keep the server on a trusted network.
