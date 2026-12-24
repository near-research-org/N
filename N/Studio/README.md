# N Studio

Studio shows the same lattice through Physics (σ) and Math (ℙ). Close the periodic table to work with the scene. On mobile, open the particle controls.

## A closed run

Choose **Math**, then **Mixed Prime** to prepare both particles at tick zero. **Syntax** lets you inspect the setup or load the isolated example. **Start**, **Step forward** and **Fast forward** each lock the initial conditions before the first step. Pausing, rewinding, changing lenses, moving the camera and selecting particles are observational. **Reset time** returns to the locked seed, even beyond the 500-frame history. **New setup** ends the run and makes an editable copy of its initial state.

Paste one declaration at a time into **Syntax**. The Lean examples live in [Physics/Encounter.lean](../../Physics/Encounter.lean).

```lean
dynamize universe isolated
    with τ  on Red  at (-1, 0, -1)
```

```lean
dynamize universe approach
    with τ  on Red  at (-1, 0, -1)
     and ι′ on Cyan at (2, 0, 3)
```

Each row records a phase, the **base orbit** and a site. The base distinguishes rays with identical turning symbols but different future directions. The six bases are Red, Green, Blue, Cyan, Magenta and Yellow. The phases τ, ι, π and ι′ also accept the spellings g, γ, W and Z. Use distinct sites and exactly one moving phase (τ or π) and one turning phase (ι or ι′) for a pair. The text box accepts a literal subset of the Lean syntax with indented rows and safe integer coordinates. It never evaluates arbitrary Lean.

## What the symbols tell us

The isolated ray returns to τ four ticks later at (0, 0, 0). In the second run, the Manhattan distance falls from 7 to 1. The order of the two rows fixes the order of the symbols. The plus sign displays both components together.

| Tick | Math | First site | Second site |
| --- | --- | --- | --- |
| 6 | π + ι | (1, 0, 0) | (1, 0, 1) |
| 7 | ι′ + π | (1, 0, 1) | (0, 0, 1) |
| 8 | τ + ι′ | (0, 0, 1) | (−1, 0, 1) |
| 9 | ι + τ | (1, 0, 1) | (0, 0, 1) |
| 10 | π + ι | (0, 0, 1) | (0, 0, 0) |

At tick 6 both free steps would land at (1, 0, 1). The pair rule pushes the second ray along −x. The phases alone would look the same under free motion. The ordered symbols repeat after four ticks, but the sites at ticks 6 and 10 differ. The whole modeled scene repeats every four ticks from tick 8 onward.

[The world model](../World.lean) defines a frame by iterating one deterministic step from a checked seed. [The invariant proofs](../../Flake/Lean/WorldInvariant.lean) establish continued validity and persistence of contact. [The encounter proofs](../../Flake/Lean/EncounterTest.lean) connect the spatial run to the existing Prime and Fermion cycles. The model covers one ordinary ray or a closed mixed pair, with no other particles or pending emissions. It omits rendering details such as trails and camera position.

Studio uses the full [lattice step](src/lib/lattice.ts). In a separate run with a gray particle at (1, 1, 0) from the beginning, the original two rays match the pair at tick 6 but give π + ι′ at tick 7. A connected component of three uses the global resolution rules. This is a [viewer test](tests/universe.test.ts) outside the pair theorem. The label ℙ₁¹ covers both orders.

[Correspondence tests](tests/correspondence.test.ts) elaborate the presets and snapshots in Lean, then compare ordered phases, bases, velocities and sites across both examples, 24 single rays and 2,016 pair steps. They exercise JavaScript and the WebAssembly primitives. These finite comparisons do not prove every browser execution equivalent to Lean. A general proof would need an encoding of the runtime state, matching initializations and a proof that every supported step preserves the encoding, including integer precision and particle order.

## Running locally

Build the Lean modules and tools in the running `n-dev` container from the repository root.

```sh
docker exec -w /workspace/N/Flake/Lean n-dev env -u GIT_DIR -u GIT_WORK_TREE sh -c 'lake build && lake lint && lake test'
```

From `N/Studio/`, install locked dependencies with `npm ci` on a fresh checkout. Run the following checks and open [Studio](http://127.0.0.1:4173/).

```sh
npm run typecheck
node --test tests/universe.test.ts tests/correspondence.test.ts
npm run build
node --test --test-name-pattern='sandbox opens' tests/studio.test.ts
npm start
```

Keep the server on a trusted network. The separate API provides scratch creation, save, formatting and native execution for existing clients.
