# Reproducible Lean environment

The restoration sources are owned by N and do not read a previous Codex checkout or
`~/Developer/Near/infra`. All 12 library targets now build in the restored AWS workspace;
the validated run reused compiled cache, so it is not a clean build from zero. The provenance lock
supplies all 21 package commits and the OAI commit. `sources.json` checksums the 330 retained source,
overlay, and configuration files. `oai-sources.json` restores the original
4,463-file import closure, with its original audit hashes, from that OAI commit.
`src/nix/dev.nix` pins the official Lean 4.34.1 binary
release by SHA256 on Linux and macOS. `src/nix/flake.lock` pins the supporting tools.

From the N repository:

```sh
nix develop path:./src/nix
python3 -B src/environment/restore.py --verify-only
```

The verification command is a small, offline source-integrity check. The shell supplies
Lean/Lake, a C toolchain, AWSCLI, OpenTofu, Git, Python, and uv.

## Restore and build on the worker

Run inside `nix develop path:./src/nix`, which sets `N_LEAN` and `N_LAKE`:

```sh
export N1_LEAN_SLICE=/var/lib/n/slice
export N1_LEAN_ENV=/var/lib/n/artifacts/environment.json
python src/environment/restore.py --destination "$N1_LEAN_SLICE"
N1_CLOUD_BUILD=1 python src/environment/build.py \
  --slice "$N1_LEAN_SLICE" --jobs 2 --output /var/lib/n/artifacts
```

After inspecting the build report, pass `-e "$N1_LEAN_ENV"` to CLI operations needing
that slice. The record may exist after a partial failure: its presence is not a passed build,
and its absolute paths apply to the machine where it was generated.

Restoration fetches exact Git commits, reapplies the retained overlays, and
checks their hashes. Existing unrelated destinations are refused. The preserved
root Lake manifest is copied with each `inputRev` set to its already-resolved
commit; branches/tags are never resolved anew. Upstream lakefiles stay intact;
their old version requests are overridden by that fixed root manifest. Do not
run `lake update` in this workspace.

`targets.json` lists the precise targets. Each gets its own log and exit status;
one failing target does not conceal results from the others. `build-report.json`
is updated after every target. `environment.json` records Lean/Lake paths,
`LEAN_PATH`, package commits, and overall status for the CLI. Heavy local builds
are rejected unless explicitly requested with `--allow-local`.

There is no `OAI.lean` root module. The OAI targets are the actual modules
`OAI.NumberTheory.DirichletL.Nonvanishing` and
`OAI.NumberTheory.TwoPointCorrelations.FinalMain`, whose combined import closure
contains the 4,463 preserved OAI files. The default build checks that every one
has an OLean artifact and reports missing modules explicitly. This scope does
not include additional files from the full upstream repository.

All build commands use `lake --no-cache` to disable package archive downloads.
That flag alone does not disable Lake's local artifact cache. Each invocation also
sets `LAKE_ARTIFACT_CACHE=false`, uses a new empty `LAKE_CACHE_DIR` and an empty
`LAKE_CONFIG`, and sets `MATHLIB_NO_CACHE_ON_UPDATE=1`. These settings are applied
after inherited Lean/Lake/Elan overrides are removed and recorded in `cache_policy`.
The new cache directory is retained because explicit package settings can enable
storage of this run's products there.

Zero initial OLean files alone do not establish a fresh source build. The report
also counts compiled sidecars, native artifacts, saved traces, and files in Lake
build/cache directories. Directory symlinks produce `incremental-or-external-state`
because their contents are not inspected. Only a workspace without that state, together with
the isolated caches, is classified `fresh-workspace-isolated-cache`; resumed runs
remain `incremental`. The pinned official Lean core is reused in both cases.
Workspaces with unexpected root Lean files or modified sources are rejected.
`--jobs` sets `LEAN_NUM_THREADS`; it does not limit the number of compiler processes.
The cloud worker separately enforces aggregate memory limits; compiler-slot limits,
when used, come from the worker's compiler wrapper.

Compilation is separate from the CLI's declaration-level axiom and round-trip
audit. In particular, the pinned LeanCert source has lightweight interfaces
depending on `sorryAx` and separate heavy verification targets. These must
remain visible in package manifests; compilation alone cannot certify them as
standard-axioms results. The preserved root also names three auxiliary targets
whose source closure was not retained; they are explicitly excluded.

## Status

Source preservation was audited against the old checkout: all 21 package
commits, 80 modified/untracked package files, and 242 retained slice files
matched. The original 4,463 OAI source hashes match their recorded upstream
commit. The initial Linux cloud run failed three targets:
`@PrimeCert/PrimeCert`, `@PrimeNumberTheoremAnd/PrimeNumberTheoremAnd`, and
`@PrimeNumberTheoremAnd/PrimeNumberTheoremAndSiegelZeros`. At the 2026-11-05 05:10 UTC
check, Init, Lean-core and LeanCert round trips had passed according to uploaded reports;
Mathlib, StrongPNT and openai-math checks were still running. These are per-package results,
not a successful complete environment build, and used the earlier metadata comparator.

At 05:55 UTC, all three failed targets passed incremental builds in the isolated phase-2
workspace. Seven compatibility overlays restore the two retained PNT theorem wrappers,
remove an obsolete command, restore the SiegelZeros aggregate, and port PrimeCert's Boolean
and multiplicity APIs. PrimeCert's all-moduli congruence helper now explicitly uses exponent
`if n = 0 then 1 else multiplicity p n`: current Mathlib gives `multiplicity p 0 = 0`,
making the literal old statement false. The zero case preserves the old source's meaning;
the nonzero case agrees with current multiplicity. Pocklington's statements are unchanged.
The original pins and preservation snapshot remain in history; these are reviewed ports,
not a claim that every historical statement has identical syntax.

Fresh `#print axioms` reports for six PrimeCert declarations and `SmoothExistence`,
`WeakPNT_AP`, `MediumPNT` list only `propext`, `Classical.choice`, `Quot.sound`.
Seven pre-existing `IwaniecKowalskiCh1` sorries remain visible. These selected reports do not
constitute a complete library axiom audit. Evidence is under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/`,
in `ports-001/` and `primecert-002/`. The PrimeCert evidence archive SHA256 is
`5fe76ceab023cde9b075821bbc5f1644ce646fa074288cdd874ef273b3aec16c`.

[The takeover report](../shelves/phase0.md) records the verified partial cache: 14,129
OLean files, with `all_requested_targets_passed: false` and `n1_roundtrip_certified: false`.
Its hashes establish backup integrity, not correctness of every library.

At 06:37 UTC, `environment-002` passed the complete 12-target list with the updated lock.
[The exact build report](validated-build.json) records 14,143 OLean files before and after,
4,463 of 4,463 OAI source modules compiled, and no missing OAI modules. The four source/target
lock hashes and all 12 target log hashes were checked against the retained evidence. This is
a coherent incremental build in `/var/lib/n/phase2/workspace`, without reading the old Mac
checkout; it is not a clean rebuild or a complete axiom audit. The historical sorries above
remain visible. Evidence is under the same request prefix in `environment-002/`, with archive
SHA256 `61844f5c41eabf97b25ba219c5bc166f96d8bba82deaaaf718cb3868d96e7bc0`.
The completed cache is preserved under `phase2/requests/cache-full-001/results/` in the same
run prefix: `lean-cache.tar.zst` is 3,493,043,969 bytes, SHA256
`0e02abdd1b7285bf90b83e531f42c1883ef31a49e7152a377eb39d17f6396ea2`. Its exact effective
environment-build source archive has SHA256
`aecd66ba53fac5b7f84fb65b132fb85e4fd8f78f5032380df288a2704ba11c26`. Both uploaded objects
were streamed back and hashed independently; `remote-verification.json` records matching
build/source bindings. This preserves compiled output, not a proof certificate or the latest
CLI source: use current Git sources for the adapter. The old partial backup remains intact.
New-adapter Init and full Lean/Std/Lake verification passed; Mathlib is still in progress
([receipts and axiom scope](../README.md#fresh-aws-result-2026-11-05)). The old Codex workspace remains until
the remaining pipeline checks finish and removal is approved.
