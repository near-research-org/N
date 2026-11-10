# n1

N1's packages, prover adapters and the `n` command line. Lean is the first prover brought in
([FTN/src/GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md)). The package format is [FORMAT.md](FORMAT.md); the Lean
adapter is [adapters/lean](adapters/lean/README.md). N's core is not touched: Lean's kernel
rules enter as a rule of space (`lean4.kernel@4.34.1`) and its syntax trees as standard
library (`lean4.ast@4.34.1`).

## Running a round trip

From the repository root, enter N's pinned Nix environment. It sets `N_LEAN` and `N_LAKE`
to Lean 4.34.1. Outputs go to `src/.build/` (gitignored): the adapter build, packages and registry.

```sh
nix develop path:./src/nix
uv sync --project n --locked
alias n='uv run --project n --locked n'

n env --lean "$N_LEAN" -o src/.build/env-core.json        # the bundled library only
n import lean src/requests/lean/init-nat-add-comm.json src/.build/packages/init-nat-add-comm -e src/.build/env-core.json
n check src/.build/packages/init-nat-add-comm -e src/.build/env-core.json
n install src/.build/packages/init-nat-add-comm
n list
```

- `import lean` runs the pinned `Export.lean` on a request (`{"modules": [...], "roots": [...]}`)
  and encodes the result as a package. Omit `roots` for the whole imported environment;
  explicit names select their dependency closures, while `roots: []` selects no declarations.
  An import is unchecked.
  `--compress` stores `terms.n` gzip-compressed without changing the package digest.
- `export lean PACKAGE OUT.json` rebuilds the exporter's JSON from `terms.n`.
- `check` rebuilds that JSON, runs `Audit.lean` and then `Replay.lean`, each in its own `lean`
  process (`-M 8192 -j 2` by default; `--max-rss-mb` kills a run that grows past a limit), and
  writes `checks/receipt.json`. Exit status 0 only if every check holds.
- `install` requires a consistent receipt and a matching execution record written by `n check`
  outside the package. `install --check` runs the audit and kernel replay first. For an external
  receipt, `--trust-receipt` instead records an explicit decision to trust its producer.
  `list --verify` validates the receipt and recorded trust decision; it does not rerun Lean.
  `show` reports `receipt_consistent` separately from `locally_checked`.

A file that imports Mathlib needs a built slice. On a worker with N's restored slice and a
successful build of the needed modules, record that environment explicitly before compiling:

```sh
export N1_LEAN_SLICE=/var/lib/n/slice
n env --lean "$N_LEAN" --lake-workspace "$N1_LEAN_SLICE" -o src/.build/env-slice.json
n build src/native/066-flowers/AgreeingLine.lean --root src/native/066-flowers \
  --output src/.build/flowers-build -e src/.build/env-slice.json --memory-mb 8192
n import lean src/requests/lean/flowers-agreeing-line.json src/.build/packages/flowers-agreeing-line \
  -e src/.build/flowers-build/environment.json --compress
n check src/.build/packages/flowers-agreeing-line -e src/.build/flowers-build/environment.json
n install src/.build/packages/flowers-agreeing-line
```

`build` compiles one source file whose imports are already built. It keeps the source snapshot,
diagnostics, compiled module sidecars, and hashes in a new output directory. A successful build
writes an environment and import request; failure retains diagnostics and isolates partial
outputs. Compilation alone does not certify a proof or rule out `sorry` and extra axioms.
Use the separate environment builder for Lake dependencies.

The generated request selects the complete imported environment. Use a request with named roots
to package only their dependency closures. Chained builds preserve sibling modules in the same
namespace through a separate import overlay; compiler outputs remain regular files. Native
LeanHammer environments retain their original compiler binding through each build, so final
kernel replay still uses the pinned compiler without the solver plugin.

The earlier local Mathlib results below used the November 1 Codex workspace. The complete
target list now builds in the restored AWS workspace; fresh corpus checks are still running.
See [environment](environment/README.md)
for build requirements and [the takeover report](shelves/phase0.md) for the partial cloud cache.

Tests on the AWS worker: `N_LEAN="$N_LEAN" uv run --project n1 --locked pytest src/tests`.
For lightweight local checks, unset `N_LEAN`; the Lean integration tests then skip. Negative
controls forge statements, metadata, receipts and hammer results and require rejection.

## Verification and receipt limits

- **Audit:** declarations match the original module under `sameConstant` / `sameExpr`, and
  the package is the closure of its roots. Comparisons include every expression field,
  complete syntax/source metadata, binder annotations and declaration safety flags.
  Export deduplication compares serialized rows; pointer identity only avoids repeated traversal.
- **Replay:** every declaration is re-checked by a kernel that starts empty at trust level 0,
  in dependency order, and the kernel's stored constants equal the package's.
- **Axioms:** per theorem, the axioms found in the source environment, in the replayed kernel
  and in the package's `declarations.jsonl` (computed in Python over the N1 graph) are the
  same. Lean's own `collectAxioms` must agree on up to 64 root theorems in the replayed kernel.
- The receipt binds the package digest, adapter sources, environment record, Lean version and
  reports. It is unsigned: consistent hashes and reports do not establish that anyone ran Lean.
  A separate private local execution record binds the exact package and receipt to a successful
  `n check`. Imported receipt files cannot create that record. The local OS user and checker
  code remain trusted; this is not cryptographic authentication of remote workers.

**Historical fidelity limit:** earlier exports used `ExprStructEq` and comparisons used
`Expr.equal`, which can ignore distinctions inside syntax-source metadata. New comparisons
cannot recover metadata already merged by those exports: the source must be exported again.
The exact comparator and adversarial controls pass on AWS. Fresh full-library runs with that
adapter passed Init and the full Lean/Std/Lake library; Mathlib is still in progress. Kernel acceptance alone does not establish
metadata fidelity.

## Fresh AWS result (2026-11-05)

The corrected adapter passed all 21 receipt checks for all of `Init`: **66,187 declarations,
45,589 theorems, 64,719 fresh-kernel groups**, with unchanged statements, values, complete
metadata, safety flags and theorem axiom sets. The package was installed using its worker-local
execution record. Its 15 axiom declarations include `sorryAx` and compiler primitives; the
theorems' actual axiom use is limited to `propext`, `Classical.choice`, and `Quot.sound`.
The 39 cached axiom under-reports described below remain explicitly recorded.

Package SHA256: `7db697386cde3e45a755ee9550f61a986628e06552202b8ebeda8b92ef6f0d78`.
Receipt SHA256: `8f7784410f735eeb38cf313a74cee53957e31c645d0c6467377150a9fbbb9511`.
The current adapter's six source hashes match this run. Its evidence is under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/corpus-001/`.
This first result covers Init.

The subsequent full Lean/Std/Lake run passed all 21 checks: **218,626 declarations across
2,516 modules, 91,361 theorems, 209,751 fresh-kernel groups**, with no failures. Statements,
values, complete metadata, safety flags and theorem axiom sets are unchanged. Normal local
execution admission and `list --verify` passed. Package SHA256:
`232fa043f30051de590cc29b123e0f822daea49fb9cacc332ed28a2d57f93bdc`;
receipt SHA256: `f1213682c59e14ed8e9ed63fea698adb006039932af6142f8ff7a008b9467026`.

Of those theorems, 91,070 use only standard axioms (17,628 are axiom-free); 291 retain Lake's
own `DataType`, `FacetOut`, or `OpaqueConfigTarget` axioms. No theorem depends on `sorryAx`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`, or `Lean.trustCompiler`, although those declarations
occur in the library inventory. Source and replay agree on all these dependencies; 79 cached
axiom under-reports remain explicit. The source audit took 604 s and replay 407 s, each peaking
near 8.3 GB RSS. The checked portable archive is 275,494,584 bytes, SHA256
`57352bb551043854c9f08da03e8085e222211820a24624e74145f590937c755c`.
Evidence is under `corpus-001/core-evidence/` in the same S3 request prefix. Fresh Mathlib
export has completed and encoding is running with the same exact adapter; its audit and replay
have not yet passed.

The retained 066 agreeing-line theorem also passed the documented CLI sequence in
`flowers-001`: source build, targeted import, exact source audit, empty-kernel replay, ordinary
registry install, and `list --verify`. All 21 checks passed for 6,565 declarations, 3,714
theorems and 6,160 kernel groups, using only `propext`, `Classical.choice`, and `Quot.sound`.
Receipt SHA256: `3f34f8a493087749b04837db64f34586982195dd7f4d3576df98473a2ae7b566`;
evidence SHA256: `4d9204938444b95ec396496ee72e95a0a6ac86be2ab70b8f95b854c93f2320f8`.
This certifies the characterization and uniqueness under the file's explicit structural
assumptions. It does not prove the existence of that structure or RH.

Three further retained results passed the same CLI sequence, all 21 checks and ordinary registry
admission. Statements, values, metadata and axioms are unchanged:

| Request | Declarations / kernel groups | Axioms | Mathematical scope |
| --- | --- | --- | --- |
| [placement-soundness](requests/lean/placement-soundness.json) | 433 / 348 | `propext`, `Quot.sound` | A placement proof is sound when its named holes hold; a closed proof has no holes. |
| [birth-certificate](requests/lean/birth-certificate.json) | 6,299 / 5,935 | The three standard axioms | Birth/prime and Matula-drawing identities; product/depth identities retain their nonzero hypotheses. |
| [grh-to-rh](requests/lean/grh-to-rh.json) | 59,610 / 58,238 | The three standard axioms | `N.GRH → RiemannHypothesis`; Dirichlet GRH is assumed. |

Evidence is under `maturity-placement-001/`, `maturity-birth-001/` and `maturity-grh-001/` in the same S3 prefix.
Receipt SHA256s, respectively:
`d65b027128d4daacfcd203ee214528acca2d158f0f229969ab623b1be6975556`,
`41eb2a892030158320272841736cad694106d5fa10fcfc834e6677e7672e6e70` and
`9e61de51913dfca69be43cf7da5d9cf38690654feeca4a8e9e049b5891ba3341`.
None of these results discharges the analytic hypotheses or proves RH unconditionally.

AWS `source-build-003/004` also passed the public build/import/check/install path using an
unchanged generated request, compilation with a relative resource, and two native builds sharing
a namespace. The ordinary and native packages contain one and two declarations respectively,
with no axioms and all 21 checks passing. Evidence archive SHA256s:
`4bc602f28b707d764db3e7ac3ae99dbb78b5574ddd70b7718a39108d91ed5934` and
`0016a1d80c65cc05f593e29b4a606be3f17b743678b60feafe29c23b54981859`.
Run `source-build-002` remains a failed test: its native replay passed, but the fixture read
replay provenance from the command summary instead of the receipt. The corrected fixture
checks the receipt and registry admission. Full registry payloads are preserved and remotely
hash-verified under `proof-registries-006/` in the same S3 prefix.

## Prior local results (2026-11-04, Lean 4.34.1)

These are the inherited local run records, not new checks from the takeover. Their comparison
results have the fidelity limit above; they do not certify byte-for-byte source metadata.

| Package | Declarations | Theorems | Audit | Replay, fresh kernel | Axioms per theorem |
| --- | --- | --- | --- | --- | --- |
| `init-nat-add-comm`: `Init`, root `Nat.add_comm` | 47 | 5 | comparator passed | 47 in 37 kernel groups | unchanged; none |
| `init`: all of `Init`, no roots | 66,187 | 45,589 | comparator passed | 66,187 in 64,719 groups | unchanged |
| `flowers-agreeing-line`: `AgreeingLine` (066, imports Mathlib), root `N.Flowers.agreeing_line_unique` | 6,565 | 3,714 | comparator passed | 6,565 in 6,160 groups | unchanged |

Package digests (`package_sha256`):

- `init-nat-add-comm`: `651593adca510240d28ea87eec0814ee50b7f21db6880559c0056ecf3d20e5bb`
- `init`: `0834f0fc9918664f553002f49396a85f519377352a5eac8ef61cf9691fe6b811`
- `flowers-agreeing-line`: `3e7b43361bf0ef9c76c364a0cf9c23f98852206ecfaa7ddbf7142eb3b5a3d92c`

For `init-nat-add-comm` and `flowers-agreeing-line`, `n export lean` also equals a fresh
`Export.lean` run as parsed JSON (only key order differs), and the exporter is deterministic: a
fresh export is byte-identical to the one each package was made from.
This compares exporter outputs; it cannot detect metadata already merged by that exporter.

`flowers-agreeing-line` is the dependency closure of one theorem out of Mathlib: 6,565
declarations, replayed from an empty kernel without Mathlib. Its closure declares three axioms;
`N.Flowers.agreeing_line_unique` uses all three (`propext`, `Classical.choice`, `Quot.sound`) in
the source environment, in the replayed kernel (Lean's own `collectAxioms`) and in the package,
as `#print axioms` reported when the file was compiled. Export 32 s (6.1 GB, mostly Mathlib's
import), encoding 13 s, check 23 s (Audit 10 s at 7.4 GB, Replay 4 s at 1.5 GB); 9.9 MB stored.

All of `Init`: 15 axioms are declared (including `sorryAx` and the compiler's `lc*`), but the
theorems use only `propext` (36,387 theorems), `Quot.sound` (23,652) and `Classical.choice`
(10,918). Export 17 s (4.4 GB), encoding 188 s, check 236 s (Audit 31 s at 4.4 GB, Replay 67 s
at 4.0 GB). The exporter's JSON is 515 MB and the package 174 MB compressed: 71% of the JSON is
whole source files repeated inside `Syntax` metadata (`_recApp`), which Lean shares in memory.

**A finding about Lean 4.34.1.** `#print axioms` reads axiom data cached when each `.olean` was
written. That cache under-reports 39 theorems of `Init`: `#print axioms Float.Model.valid` says
"does not depend on any axioms", while `collectAxioms` from a fresh state finds `propext` and
`Quot.sound`. The cut starts at `Float.Model.Format.Valid`, whose cached entry omits what its own
constructor carries (the cache cuts the inductive–constructor cycle short). Receipts therefore
compare the full closure and list Lean's cached view separately (`lean_precomputed_axioms_underreported`);
it may omit axioms, and a check fails if it ever adds one.

## Agent tools: syntax trees, search, goals, hammer

So that proofs are not written by guess-and-check. Each is its own module (`src/n/search.py`,
`goals.py`, `hammer.py`) and prints JSON. Positions are Lean's: lines from 1, columns from 0.

```sh
n tree src/.build/packages/init-nat-add-comm Nat.add_comm --part type --depth 2
n tree src/.build/packages/init-nat-add-comm Nat.add_comm --part value --max-nodes 100
n search index                       # per package, cached by digest: Init 24.8 s, 931 MB peak
n search name add_comm               # --exact, --prefix, --regex, --kind theorem
n search uses HAdd.hAdd LE.le Nat    # constants in the statement (--in any: or in the proof)
n search like Nat.add_comm           # the same statement elsewhere
n search statement '∀ {a b c : Nat}, b ≤ c → a < b → a < c' -e src/.build/env-core.json
n goals sorries FILE -e ENV          # messages, and the goal at every sorry
n goals at FILE 43:2 46 -e ENV       # goals at positions (tactic state, or a term's expected type)
n hammer provers -e ENV              # what is available
n hammer fetch                       # E, Vampire, z3, cvc5 from the nixpkgs pinned in src/nix/flake.lock
n hammer build -e ENV                # Lean-auto and Duper (Lean 4.34.1 tags), tools/hammer/N1Hammer.lean
N1_CLOUD_BUILD=1 n hammer build-leanhammer -e ENV --destination NEW_DIRECTORY  # AWS worker
n hammer try FILE LINE -e ENV        # a portfolio on one sorry (-t picks entries)
n hammer prove '(p q : Prop) (hp : p) : p ∨ q' -e ENV [--n1]
```

**Syntax trees.** `tree` reads the authoritative package graph, including binder and source
metadata. It shows the selected declaration's type or value as named constructors with references;
unexpanded references are listed explicitly. Depth, node count and compact JSON byte limits bound
the output. The command validates the whole package, so those limits do not bound input-reading
cost. It does not rewrite syntax or check proofs.

**Search.** Statements are fingerprinted over the N1 terms. `alpha` is the statement up to
renaming (binder names, binder annotations and metadata dropped, universe parameters numbered by
first occurrence). `perm` is also up to reordering the leading hypotheses as their dependencies
allow; it is exact (the least serialization over the orders colour refinement leaves open),
except where tied classes allow more than 7! orders: there it is the refinement hash
(`perm_exact: false`, 24 statements in Init). `statement` elaborates the text with Lean (about
1 s with Init) and fingerprints it with the same code; the query above finds `Nat.lt_of_lt_of_le`.
In Init, 2,661 groups of theorems (9,377) share a statement up to renaming and 2,900 (10,004) up to
reordering, such as `le_trans` and `ge_trans`. A match proves nothing by itself.

**Goals** come from Lean's language server, as text and as case, hypotheses and target.
`066-flowers/AgreeingLine.lean` (Mathlib) elaborates in 8.3 s at 5.6 GB.

**Hammer.** `try` and `prove` put each tactic in place of the `sorry` (`focus (tac; done)`, or
`(by tac)` in a term). Each candidate must pass a fresh `lean` process with exit code zero,
complete diagnostics and no errors. Acceptance uses the uncached declaration-axiom closure,
restricted to `{propext, Classical.choice, Quot.sound}`; cached `#print axioms` is reported
separately. Other axioms remain visible as a trusted result and do not count as proved.
Ordinary acceptance uses imported library declarations. `--n1` also requires the complete
source audit and empty-kernel replay, with unchanged standard axioms. The AWS integration suite
passes these checks, including ordinary and `module` files, cached-axiom under-reporting and
custom-axiom rejection. A successful `prove --n1` installs its checked package in the registry
and reports its retained path (`--registry` selects the destination). Failed admission is an
error and retains the checked package for diagnosis. The earlier Mac run recorded:
- Lean's own grind, omega, simp, decide, exact?, try? and bv_decide. bv_decide calls the bundled
  CaDiCaL 2.1.2, but its proofs depend on a generated `…_native.bv_decide.ax_…` axiom.
- In the slice: Aesop, Plausible, and Mathlib's linarith, nlinarith, positivity, norm_num, tauto,
  itauto, hint and polyrith (remote Sage service; not tried). No LeanHammer, Duper or Lean-auto.
- From Nix: E 3.2.5-ho, Vampire 5.1.0, Z3 5.3.2 and cvc5 1.4.0 (113 MB). Zipperposition pulls in
  OCaml (625 MB), so it comes only with `fetch --zipperposition` (not fetched here).
- Built here, against the slice's Batteries: Lean-auto 6b2774c and Duper 9e09cd0, 145 modules in
  105 s, 248 MB. Both rely on Lake's `precompileModules`. Without native code, plainly imported
  modules' initializers do not run, so each plain import in a `module` file is also imported with
  `meta` in a staged copy (129 files, recorded in `build.json`).

End to end: from `∀ x, R x → P x`, `∀ x, P x → Q x`, `P a` and `R b`, prove `Q a`. Lean-auto writes
the problem in THF, E (or Vampire) refutes it using 3 of its 5 facts, and Duper rebuilds a proof
from those. The prior run reports fresh Lean acceptance (axioms `propext`, `Classical.choice`
and `Quot.sound`). With `--n1`, its 8,414 declarations passed the source comparator and fresh
trust-zero replay, with unchanged axioms (2 min 41 s). Lean-auto 4.34.1 cannot
parse these provers' output, so `tools/hammer/tptp_adapter.py` passes back the input facts each
refutation used, in Lean-auto's own syntax. It is not trusted: Duper and the kernel check.
In that prior run, nlinarith proved a Mathlib real inequality on which E gave up. Its Z3 route
used `autoSMTSorry` (`--trusted`; reported `kernel_checked: false`), and cvc5 1.4.0 failed with
"non UTF-8 data". Those results did not establish checked SMT reconstruction.

The new AWS `z3-duper-003` run passes: Z3 selected three of five premises, Duper rebuilt a Lean
proof, and all 8,414 declarations passed the exact source audit and 7,789 empty-kernel groups.
All 21 receipt checks passed; its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
Disabling reconstruction fails even though Z3 reports unsatisfiable. This uses Z3 for premise
selection, not as a trusted oracle or a proof-object parser. The checked CLI route is `auto+z3`;
`auto+z3 (trusted)` remains a separate, explicitly unverified choice.
Receipt SHA256: `7ee5023393fe2a920e7bcef2710b2c4408a81e2607104ff1f2a3efd299b56253`;
evidence is under the same S3 request prefix at `z3-duper-003/`.

AWS `solver-cli-001` then passed the actual `n hammer prove … --n1` commands for E, Vampire
and Z3, including fresh source checks, empty-kernel replay, retained package installation and
registry verification. Each selected three of five premises, reconstructed with Duper, and
checked 8,414 declarations in 7,789 kernel groups with only the three standard axioms. All 21
receipt checks passed. Solver use is recorded separately from proof acceptance: `solver_assisted`
requires an observed solver result and reconstruction in the generated single-goal source.
For `try FILE`, observations cover the source process and are not attributed to one declaration.
Use `-t auto+eprover-ho`, `-t auto+vampire` or `-t auto+z3` to select these routes.
The `solver-cli-001` evidence archive has SHA256
`696249a5755f5c4c66bbecfc91e66d88491dff9f226f0878cf2f18600d133659`;
its manifest binds the tested sources, and each retained receipt binds its reports and logs.
After the shared native-CLI changes, `solver-current-001` passed all three routes again with
fresh Lean checks. Their generated proof sources are unchanged, so the complete replays above
were not repeated. Current-code evidence SHA256:
`7401090943a14623e09345eb7ea95aac866792c2bcf05185228d4c81eec6be9a`.

The separate native `leanhammer-008` pilot also passed: LeanHammer and SMT-only cvc5 produced
proofs whose 8,549 declarations passed all 21 checks and 7,916 empty-kernel groups, using only
standard axioms. Receipt SHA256:
`2e97ee3acb3086acb279b4735f0d84ee9de62aa13d71342ca98ce813ca61a47d`.
Its source, native binaries and imported tactic artifacts are bound into the checked
environment; the separate `verified_build` admission check passed against those exact files.
This certifies the two fixtures, not a general theorem benchmark. `native-cli-001` also passed
their public CLI routes through registry admission: 30 declarations in 23 kernel groups for
LeanHammer, and 8,548 in 7,915 groups for the isolated cvc5 route. All 21 checks passed, with
only standard axioms. Evidence SHA256:
`ab4e685f72ead7a834e51759e776f9d6ca1aa2a761bdb4c381f57c54240054d6`.
Those tests used restricted fixture settings. The subsequent `leanhammer-009` build removes
both registered and fallback cloud selectors and passed its fresh proof check and build
admission. `native-cli-003` then passed the full offline portfolio with local premise retrieval:
no user-supplied premises, the retrieved `LocalWitnessData.certificate` directly used in the
proof, and no backend warnings. Its 228 declarations passed all 21 checks in 194 fresh-kernel
groups, using only `propext`, and the package was admitted to the registry. The winning proof
used simplification and the retrieved certificate; this does not mean every configured solver
ran. Receipt SHA256: `8989db56f449e3d1ed25d32aa1c4c9a1ff3894e06c3df24c4bc26973038b461c`;
evidence SHA256: `66276365f6430a59dd2a84df1b74a3c6a7ff2e1701ab56d33ff14dad1936bed9`.
Run `native-cli-002` remains recorded as a failed test: its proof and replay passed, but the test
incorrectly required a wrapper lemma instead of the retrieved certificate the proof actually
used. Run 003 checks the direct proof dependency on that certificate.
The first five retained CLI packages are preserved under `proof-registries-002/results/` in the
same S3 request prefix. Full-object read-back verified both archives; their file inventories
are bound by manifest SHA256 `f31eb23248d3ba5944d4763d6df5c5fe5d8fa9fb0b5f1aef883278920877ff25`.
The full `native-cli-003` and `flowers-001` registry payloads are preserved under
`proof-registries-003/results/`, also verified by reading back and hashing the S3 objects.
Private local execution records are excluded, so moving these packages still requires the
normal recheck or explicit producer-trust decision before registry admission.
The locked upstream sources target Lean 4.34.0 and are compiled here with Lean 4.34.1;
the staging changes and original source hashes are retained in the build report.
Their Linux x86_64 build shell is `nix develop path:./src/nix#leanhammer`: pinned LLVM 19 with
libc++, selected ahead of Lean's bundled compiler. AWS `leanhammer-shell-002` verified its
C++ ABI and plugin loading. Source compilation may load the solver plugin; the final replay
uses the separately hashed original Lean compiler, a separately built adapter, and no solver
library search paths. The native pilot's replay used precisely this separation.
`build-leanhammer` also fetches pinned Zipperposition for the default Duper backend; an existing
installation without it reports that backend limitation. The helper's current staging removes
the registered and fallback cloud selectors. A changed staging transform requires a new checked
build; prior native receipts remain records of their original code.

## Status

The prior local results above report fresh-kernel replay and unchanged axiom sets, with the
metadata and receipt limits described here. The existing AWS run is provisioned: at the
2026-11-05 05:10 UTC check, uploaded reports recorded passed Init, Lean-core and LeanCert round
trips; Mathlib, StrongPNT and openai-math checks were still running. PrimeCert and two
PrimeNumberTheoremAnd build targets failed. [The phase 0 report](shelves/phase0.md) records those
failures and the verified backup of 14,129 compiled modules, explicitly a partial cache.
The three target ports subsequently passed on AWS; the [environment report](environment/README.md)
records their changed APIs and selected axiom checks. At 06:37 UTC the coherent all-target
rerun passed all 12 targets; all 4,463 preserved OAI modules are compiled. This was an incremental
build with 14,143 existing OLean files, not a clean rebuild or a complete axiom audit.

At 06:15 UTC, AWS `integration-005` passed 351 tests with one optional solver-environment skip;
the separate `module` smoke test also passed. This clears the six hammer failures in
`integration-004`. The run checks exact metadata comparison, stricter hammer acceptance and
explicit package trust; it does not validate the pending optional SMT/LeanHammer additions.
The immutable source snapshot and evidence are under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/integration-005/`
(evidence SHA256 `b30e59e9cb5ed12fa5b8648691120d9409a35f94677250141d26de09ab26ec2f`).

Phase 2 is unfinished. The restored library builds and full-cache preservation pass;
the new-adapter Init and full Lean/Std/Lake round trips pass, and Mathlib is still running.
AWS `integration-006` passed 471 tests with one optional solver-environment skip, including
real source compilation, import/check/install, and retained hammer proof packages. Its separate
post-suite tree probe used an incorrect test-directory glob; `tree-smoke-001` corrected that
probe and passed both actual `Nat.add_comm` type and proof views without rerunning the suite.
That run records the 14 Python source hashes of its tested snapshot. Evidence archive hashes are
`197837d5919ab5f25603da8c7b43834097864fc3a56df717b23d0fcb7b5b8874` and
`d21a50698e551725005e8f19e68f10cf6e669f1520c17cac8fb1377b26dfe4b8`, under those request names
in the same S3 prefix. The Z3/Duper and native LeanHammer/cvc5 proof pilots passed separately
as recorded above. All five tested solver routes pass the public CLI through registry admission;
full offline LeanHammer premise selection also passes in `native-cli-003`. The lightweight local
suite passed 552 tests with 23 integrations skipped because their Lean/solver environments were
not enabled locally. The AWS results above identify which integrations ran there.

`core-cli-001` indexed the full 218,626-declaration Lean library in 144 s at 2.38 GiB peak RSS.
Exact-name, dependency and statement-shape queries then passed in 0.5–0.75 s. The type-tree
query initially timed out after 600 s at 1.81 GiB RSS.
The immutable package was unchanged. Evidence SHA256:
`7d381c13fb55c8e84597f05b3e60facceff3583c4e44b30155664ba23c6d3f30`.
After removing unused decode fingerprints and repeated gzip seeks, `core-tree-002` passed
the same query in 375 s at 440 MiB RSS, with full schema/reference, metadata and digest checks
preserved. Its evidence SHA256 is
`992d264ed093759892ec2ffd005b0f4c3917da3691ef467ca2847c48070b0b6e`.
Tree inspection still validates the entire archive and temporarily spools its uncompressed
contents to disk. Mathlib-scale inspection timing has not yet been measured.
Other prover adapters come on demand. Imported kernel
rules are recorded rules of space, not derived from bare 𝒩.
