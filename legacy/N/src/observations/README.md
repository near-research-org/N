# N integration audit

This utility checks N implementation compatibility and the current formal RH
obligation. It does not run physics/economics predictions through N: the required
state-to-observation maps are not implemented. No subsystem tests are run.

```sh
python3 src/observations/run.py --output /absolute/path/to/a/new/run
```

The runner lives in N and imports `src/kernel/N.bend` directly. It checks:

1. The Bend kernel gate and all 256 exported frames, including arrows and force.
2. Agreement with a freshly compiled GRH `093-ftm/N.lean` on all 256 ticks.
3. The whole-run square ledger, `F_N^2 = sum(s_n^2) + 2 sum(F_(n-1) s_n)`.
4. The proposed bound `F_N^2 <= number of unit clocks`, reporting its first
   counterexample rather than assuming conservation implies that bound.
5. A fresh compile of `RH.lean`, preserving the exact remaining goal and the
   distinction between checked conditional reductions and an unconditional proof.

`Readout.bend` exports the real kernel state, not another implementation of its
rule. Its negative representation is read correctly: `Behind k` is `-(k+1)`.

`--grh`, `--bend` and `--lean` select explicit tools and the GRH checkout. The
Lean check needs the existing `.build/pos093/EXTERNAL` dependency receipt and
build overlays. Source hashes, Git revisions, local changes, commands, return
codes and logs are recorded in the output directory. Existing reports are never
overwritten. Exit 2 means an execution error; exit 1 means the RH gap is open;
exit 0 requires a completed check without that gap.

## Previous observation baselines

The physics and economics baselines are excluded from the default RH run. The
previously requested baseline runner is retained behind the explicit option
`--include-observation-baselines`; it requires cached uv environments containing
NumPy and SciPy. It copies the model sources and generates reports only inside
the output directory. It does not modify ToE or FTE.

Those baselines are not predictions derived from the native N run. A dependency
probe supplies a deliberately invalid N kernel to the physics exporter: its
predictions remain identical, showing that selecting N_REPO only locates the
catalogue/scorer. Native observation coverage is reported as zero. The stored
single-spin experiment `all_primes.txt` is identified as cached input. Catalogue
failures use the exporter's declared uncertainties, which require separate
review; in particular, it currently overwrites supplied derived uncertainties
with zero.

The previous complete baseline run produced 83 failed and 181 open physics
catalogue rows, and 11 partial / 5 mismatched economics rows. These are background
results, not evidence that a changed N rule has been tested against those data.

Status: integration audit infrastructure, not a unified observation runtime. The conditional arithmetic
reductions check; RH is still open. No new inference rule or axiom is introduced.
