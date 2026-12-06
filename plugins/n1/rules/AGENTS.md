# N1 plugin workflow

The repository’s [root AGENTS.md](../../../AGENTS.md) is the canonical FTN architecture specification.
Build programs and proofs in one language from the zero-axiom stage-8 Four-Pillar theorem.

- **Use the single `n1` MCP tool** for every `.n` read, graph traversal (`/`, `go FTN`), live chalkboard
  proof, edit (`write`, `edit`, `apply`, `delete`), Universal IO run, bootstrap, CAD query and Lean export.
  Writes pass the atomic compile gate before reaching disk. Avoid manual `.n` edits and standalone CLI wrappers.
- On Apple Silicon, `n1-mcp` is the pure-N1 server for the self-hosted `nc-arm64` compiler and pure-N1
  EL1 hypervisor `nc-hv`. Keep the native stack dylib-free and free of C, Python and Node.js.
- Reuse (`use`) the checked terms in `nc/ftn/FTN.n`, `nc/nt/NTheory.n`, `nc/nt/FTN_v2_4Pillar.n`
  and `nc/lib/`. Reflect across `s < t` and consume the reflected witness. Respect cumulative universes.
- Use `HQ` in `space` for continuous algebra, Four-Pillar `Nat` for discrete arithmetic and Chu morphisms
  for witness and refutation transport. Follow the root single-syntax rules as each code path migrates.
- Keep small pure `math`/`law`/`prove` declarations at `@ U₀`. Quarantine `obs` symbols on the right
  of `matches` or `refute ... matches`. Declare IO grades (`Ram`, `Disk`, `Sys`, `In`, `Out`, `Clock`).
  Call `disk.fsync()` before `disk.commit()`.
- State unconditional main results with `unconditional theorem`. Resolve `[FAIL | COND-BLK]` by
  discharging hypotheses or labeling the result conditional. Use `lemma` for helper implications,
  `Pi`/`forall` for universal claims, and `probe_tear`/`probe_saddle` for genuine boundaries.
- Preserve both locked paper baselines and their exports as listed in the root rules. On the Mac Mini
  check native exports by `cmp`. Run full Lean 4.34.1 axiom audits on AWS.
