# N Studio

Studio displays the model’s particle on the lattice. The ball’s fill shows the direction of its next one-unit step. Its number spot shows the symbol for the current state in the draft.

## View the draft

Open **Source** to see the read-only preview beside the graphic or below it on a phone. The highlighted line and the symbol on the ball follow the same frame, even during rewind. The camera and playback continue when the panel opens or closes.

Studio uses [Math/FTN.lean](../../Math/FTN.lean) as the example file. Loading the page or opening **Source** reads the saved text. The preview shows the name and alias from the declaration. Studio neither compiles the scaffold nor uses its fields to configure the model.

In the Zeta example, the four `with` rows under `dynamize Zeta as ζ` supply their short aliases in order. For the clockwise +X / +Z square, τ, ι, π and ι correspond to +X, +Z, −X and −Z. The two Iota rows occupy separate steps even though their symbols match.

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

The viewer reads its frames from [ring-clock.ts](src/lib/ring-clock.ts). Its model and the older [Lean world model](../World.lean) have separate tests.

## Local checks

From `N/Studio`, install the locked dependencies with `npm ci` on a fresh checkout.

```sh
npm run typecheck
node --test tests/ring-clock.test.ts tests/ring-view.test.ts tests/billiards.test.ts tests/source-draft.test.ts
npm run build
npm start
```

Open [Studio](http://127.0.0.1:4173/). Keep the server on a trusted network. The separate API provides scratch creation, save, formatting and native execution for existing clients.
