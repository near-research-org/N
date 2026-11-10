# Phase 0 — preservation and takeover

Audit date: November 4, 2026 (Matamoros). Scope: [GOAL.md](../../docs/GOAL.md).
The original goal required confirmation that the other session had finished.
Pedro instead explicitly authorized taking over before it finished and stopping
its agent runs. The identified N1 Claude session was stopped; physics was left
alone. Pedro subsequently approved removing both retired worktrees. They were
removed only after their remote preservation and source hashes were verified.

## Preserved on GitHub

All eight legacy repositories in [the shelf index](README.md) remain private and
archived. The active `near-research-org/N` remains private and unarchived, ID
1432308932. These were rechecked using the authenticated GitHub CLI because the
connector could not access the private repository.

| Work | Preservation |
| --- | --- |
| Uncommitted N1 work from Claude session `b1359fa4-9c50-407a-a95d-219e37568235` | `053530250` on main; preserved as found, not accepted as finished |
| Interrupted Codex RH work: 079, unfinished 080, index and goal corrections | `d0f34ccef` on main; no new RH result claimed |
| Old extraction clone's main tip | `shelf/phase0-20261104-history-main`, `d70e66488bea983770d125d7c413ff826524b8d1` |
| Its hypertui-app tip | `shelf/phase0-20261104-hypertui-app`, `915e8a1bc6bd94615df2e6fcb8d04b4fba2c3f91` |
| Its extraction-map tip | `shelf/phase0-20261104-extraction-map`, `6efb1076371db4b8482b994512b963270a26c59d` |
| N-resume ignored sources and research history | `shelf/phase0-20261104-n-resume-ignored`, `bbfde26ee3ce4c71fbb102a59b50153156b9e3a0` |

The last shelf adds 179 files (8,885,344 bytes): Artin/Liu sources, provenance,
Claude prompts/results, and small verification records. Its parent is the
existing shelf containing `RoughSieveBudget.lean`. An independent Git index
preserved these without changing the old worktree or its normal index.
[The manifest](phase0-20261104.json) records every file hash and verified remote
ref. Large generated native exports and compiled caches were removed with the
retired worktree, as explicitly included in Pedro's approval.

## Worktree disposition

| Location | State |
| --- | --- |
| `~/Developer/Near/N` | Keep: main checkout, now owned by Codex |
| `~/Developer/Near/N-physics` | Keep: Claude's physics worktree |
| `~/Developer/Archive/n1-precompiler-20261103-90fe35c/held-filtered-worktree` | Removed after approval. HEAD `24084667747680b5b7418cee3802c0def789ff97` remains pushed on `archive/held-filtered-import` and `worktree-held-filtered-import`. The stale `.git` pointer was repaired before normal `git worktree remove`; the tree was clean with no ignored files. |
| `~/Developer/Near/N-resume-20261103` | Removed after approval. HEAD `1d588c95d87f5c10651a3d86df249e8d135423f4` remains pushed; unique source/history files are on the verified shelf. Roughly 9 GB of generated exports/build artifacts were removed. |

`git worktree list` now contains only N and N-physics. No branches or commits
were deleted. Physics changes arriving on origin during preservation were
merged without editing their contents or rewriting history.

## Clones and dependencies retained

- The bare extraction clone under
  `~/Documents/Codex/2026-10-29/hello/work/n-architecture/context-recovery-20261030/hypertui-migration/n-history-extraction.git`
  has all eleven branch tips preserved. Eight were already ancestors of
  `archive/bend-final-20261104`; the three remaining tips are shelved above.
- The bare `stores/n-app.git` under that workspace's
  `claude-workers/cross-invention-source-import/` matches the archived n-app
  repository. Neither bare store is removed.
- `~/Developer/Research/riemann-hypothesis` and its `-resume-20261103` worktree
  have clean tracked/untracked status and pushed branches. Their ignored files
  have not all been certified disposable, so they remain.
- **Keep the old November 1 Codex workspace.** Its
  `goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice` supplies
  dependencies still referenced by 34 executable/config files. Removal must
  wait for an independent environment build and Pedro's confirmation.

## Review findings for later phases

All 22 new/changed Python files parse; no code was executed for that check.
The preservation review found no apparent credentials or large generated
artifacts among the newly tracked N1 files. This is not a functional test run.

- Export deduplication and comparison still ignore some Lean syntax-source
  metadata. Exact metadata round-trip claims need correction and repair.
- Package names need validation at installation, not only import, to keep
  externally supplied manifests inside the registry directory.
- Hammer verification must require a zero process exit status and the exact
  allowed axiom set.
- Unsigned package-supplied receipts do not establish that a checker ran;
  external packages require a fresh local check or a defined trust mechanism.
- Several READMEs are stale, including the infra provisioning status and the
  axiom comparison method. They were preserved as found for phase 1.

## Existing cloud run

The already-running corpus job was retained: instance `i-011975bbfb1f805df`,
run prefix `s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/`.
Its enabled termination schedule is November 5, 06:47:45 Matamoros time.
Uploaded reports record passed Init, Lean-core and LeanCert round trips;
Mathlib, StrongPNT and openai-math checks were still running at takeover.
PrimeCert and two PrimeNumberTheoremAnd build targets failed. These are read
from the existing reports, not independently replayed here.

The normal cache publisher requires every build target to pass. The successful
compiled libraries were therefore preserved separately as an explicitly partial
cache at `preserved-partial-build/partial-lean-cache.tar.zst` under the run prefix.
The 3,478,558,444-byte archive contains 14,129 OLean files. Its full S3 read-back
SHA256 matches `2da7659137689abe2423392a63733c05216c0b4917af0e4bf64006b1c0c8310f`.
The accompanying `preserved-partial-build/manifest.json` records the unchanged
input metadata, source bundle hash, and the three failed targets; it explicitly
says `all_requested_targets_passed: false` and `n1_roundtrip_certified: false`.
Verification completed at 2026-11-05 05:09 UTC. This backup is not a successful
full build or an N1 round-trip certificate.

## Status

Phase 0's preservation, ownership handoff and approved worktree removal are
complete. The old dependency workspace and other
clones remain, as the goal requires until an independent build and separate
removal approval. The partial cloud cache is backed up and verified; the corpus
checks continue with their individual results. Phase 1 is in progress.
