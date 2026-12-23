# N Studio

Studio displays Lean source from disk. Use the breadcrumbs to switch files. The viewer reloads external changes and shows live Lean and lint diagnostics. Expand the diagnostics summary for messages on lines hidden by the current view.

- The time rail selects Forward, Static, or Backward. The three swatches select the color gauge. When the source declares companion blocks, Studio shows the matching rows and names from the file.
- A moving pair of three-row blocks shares two endpoints. The first block shows ticks 0, 1, 2 and the second shows ticks 2, 3, 0. A final equilibrium can serve several cycles.
- Drag or scroll a chip vertically to rotate its loop, or focus it and use the arrow keys. Rotation is a local preview. Verification always uses the file on disk.
- Gutter numbers include the expanded time and gauge variants. Diagnostics use the original source locations.

## Running locally

Build the Lean modules and tools in the running `n-dev` container first.

```sh
docker exec -w /workspace/N/Flake/Lean n-dev env -u GIT_DIR -u GIT_WORK_TREE lake build Sugarizer N StandardModel nLint nCompile
```

From `N/Studio/`, install the locked dependencies with `npm ci`, then run `npm run build` and `npm start`. Open [Bosons](http://127.0.0.1:4173/StandardModel/Bosons) to see all seven source views.

Keep the server on a trusted network. The viewer is read-only. The separate API still provides scratch creation, save, formatting, and native execution for existing clients.

Run `npm run typecheck` and `node --test tests/studio.test.ts` from `N/Studio/`. The integration tests start a production server on an ephemeral loopback port and require the Lean dependencies of the files they exercise, including the ComputerScience modules for Hello.
