# Repository shelves

[Phase 0 takeover and worktree audit](phase0.md) records the November 4
preservation commits, additional shelf branches, retained dependencies and
approved worktree removals. [Its manifest](phase0-20261104.json) includes the
179 recovered source/history file digests.

All eight approved legacy repositories were transferred to `near-research-org` and archived.
Their numeric GitHub IDs, private visibility, default branches, and all advertised Git refs
were checked before and after. The active `near-research-org/N` repository (GitHub ID
`1432308932`) was checked separately: its identity is unchanged, and it remains private and unarchived.

| Shelf | Refs verified at transfer |
| --- | --- |
| [near-research-org/riemann-hypothesis](https://github.com/near-research-org/riemann-hypothesis) | 4 |
| [near-research-org/theory-of-everything](https://github.com/near-research-org/theory-of-everything) | 2 |
| [near-research-org/fundamental-theorem-of-economics](https://github.com/near-research-org/fundamental-theorem-of-economics) | 1 |
| [near-research-org/prime-axioms](https://github.com/near-research-org/prime-axioms) | 1 |
| [near-research-org/N-legacy](https://github.com/near-research-org/N-legacy) | 10 |
| [near-research-org/n-language](https://github.com/near-research-org/n-language) | 5 |
| [near-research-org/n-compiler](https://github.com/near-research-org/n-compiler) | 161 |
| [near-research-org/n-app](https://github.com/near-research-org/n-app) | 1 |

`PedroAVJ/N` became `N-legacy`; it is not the active N repository. The `n-app` transfer was
explicitly approved. The RH shared local origin and the n-app bare-store origin now use their
new URLs.

[manifest.json](manifest.json) records IDs, complete ref snapshots, preservation commits,
verification times, and local-origin changes from the original transfer. Later preservation
commits, approved worktree removals, retained dependencies and the partial cloud-cache backup
are recorded in [phase0.md](phase0.md), with file hashes in
[phase0-20261104.json](phase0-20261104.json).

## Status

The eight legacy repositories remain archived and the active N repository remains unarchived.
Phase 0 preservation and the approved worktree removals are complete; the old dependency
workspace remains. Shelving and backup hashes preserve work, not its mathematical validity.
The complete independent environment build and corpus round trips remain unfinished.
