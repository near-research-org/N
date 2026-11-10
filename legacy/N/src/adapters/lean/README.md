# Lean kernel adapter

This package mirrors Lean 4.34.1's kernel syntax as an imported N1 standard library.
Its rule of space is Lean's kernel inference system. It does not change N's core.

The implementation is ported from `riemann-hypothesis`, commit
`af3e37cc7aa6e28a617dda4c4bc40d44c3065f8c`,
`iterations/015-rh-theory-import/{ExportDependencies,KernelArchiveRead,ReplayKernel,ReplayKernelChecks,VerifyDependencies}.lean`.
The old numeric/arrow carrier is not used.

## Commands

From the repository root, enter `nix develop path:./src/nix`; its shell sets `N_LEAN` to
N's pinned Lean executable. Use the [CLI recipe](../../README.md) for an explicit
environment record. For direct adapter use, set `LEAN_PATH` to the needed compiled
libraries, build with `./build.sh OUTPUT_DIR`, then prepend `OUTPUT_DIR` to
`LEAN_PATH`. Run separate processes from this directory:

```sh
"$N_LEAN" --run Export.lean request.json original.json
"$N_LEAN" --run Audit.lean recovered.json audit.json
"$N_LEAN" --run Replay.lean recovered.json replay.json
```

Run these commands from this directory, or use absolute source paths. The `n` CLI
handles the intervening N1 package encoding/decoding. Receipts bind source and archive
hashes, but are unsigned consistency records: they do not authenticate who ran the
checker. Registry admission requires a matching local execution record or an explicit
`--trust-receipt` decision. Use `n install --check` to check an external package afresh.

`request.json` contains `{"modules":["Init"],"roots":["Nat.add_comm"]}`.
Omit `roots` to export **every declaration** in the imported environment, including
runtime declarations. Root names must resolve uniquely; all dependencies are included.
Full libraries and corpus checks run on AWS, not on the laptop.

## Wire contract

The version is `lean-kernel-environment-v1`. Required fields are `format`, `modules`,
`roots` (name-table indices), `names`, `levels`, `expressions`, `declarations`,
`dependency_edges`, and `metadata_preserved: true`. Zero-based references and tagged
array rows preserve the earlier export format; `Export.lean` and `KernelArchive.lean`
define the encoder and reader. Rows carry names, universes, binders, metadata, recursor
rules, safety flags and opaque bodies. This is elaborated kernel syntax, not original
tactic text. Export deduplication uses exact serialized rows, including syntax-source
metadata. Pointer identity memoizes traversal only. Older exports used `ExprStructEq`,
which could merge metadata distinctions; those need re-exporting from the source.

Expression tags 0–11 are bound variable, free variable, metavariable, sort, constant,
application, lambda, forall, let, literal, metadata and projection. Declaration tags
0–7 are axiom, definition, theorem, opaque, quotient, inductive, constructor and
recursor. A declaration row is `[tag,name,levelParameters,type,payload]`; an edge row
is `[name,expressionDependencies,structuralDependencies]`.

`Audit.lean` imports the original modules independently and compares every declaration
with `sameExpr` and `sameSyntax`, including source-info tags, backing strings and byte
offsets, metadata order, binder names and annotations. `Replay.lean` starts
from an empty trust-level-zero kernel and checks declarations in dependency order.
Both receipts list `theorem_axioms` as `[name,[sorted axiom names]]` rows. Package
verification must compare those rows and require both complete receipts. Arbitrary
source axioms are preserved as assumptions, not proved; `sorryAx` is reported explicitly.
Unsafe/partial flags are preserved under Lean's own runtime-declaration policy.

Audit and Replay compute axiom closures over their respective environments using
`collectAxioms`' traversal: types and values, an inductive type's constructors, nothing
from a quotient. Strongly connected components avoid repeating that traversal per theorem.
Audit separately reads Lean's cached `.olean` axiom data with `loadExts`; this runs module
initializers. The cached view is reported separately because the prior Init run found
39 under-reported theorem dependencies. Receipt evaluation allows omissions from that
cached view, but rejects additions. Replay also runs `collectAxioms` itself on up to
64 root theorems and fails if it disagrees with the closure.

Export and Audit find `Init` through the running executable's prefix (`leanSysroot`), not
`findSysroot`, which asks whichever `lean` is first on `PATH`.

`KernelArchive` is a public Lean module, so the same axiom reporter can be imported by
ordinary files and `module` files. The CLI's v2 adapter build cache binds every compiled
artifact, including private/server OLean and interpreter sidecars. Its cache version is
separate from the unchanged v1 wire format.

## Status

The predecessor has saved evidence for 52,601 declarations and 6,091,126 expression
nodes: its source comparison and empty-kernel replay succeeded. Its source hashes
were checked against the shelf commit during this port. These historical receipts
are not evidence for the new package path. The port compiled on Lean 4.34.1 and its
18 small replay controls passed in the prior local run. Those results and the ongoing
AWS corpus checks are distinguished in [../../README.md](../../README.md) and the
[takeover report](../../shelves/phase0.md). The corrected adapter passes all 32 controls on AWS.
Its synthetic metadata round trip, forged-metadata rejection, check/install CLI and package
search tests also pass. The follow-up `integration-005` fixes the hammer helper's import form
for legacy files: 351 tests passed, one optional solver-environment test skipped, and the
separate `module` smoke test passed. This clears all six failures from `integration-004`.
The core adapter sources are unchanged between those snapshots. Evidence is under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/integration-005/`
(archive SHA256 `b30e59e9cb5ed12fa5b8648691120d9409a35f94677250141d26de09ab26ec2f`).
The fresh full Init run also passed: 66,187 declarations, 45,589 theorem checks and 64,719
kernel groups, with all 21 receipt checks true. Its six adapter source hashes match this tree;
the package and receipt hashes are in [the pipeline report](../../README.md#fresh-aws-result-2026-11-05).
The full Lean/Std/Lake run also passed all 21 checks: 218,626 declarations, 91,361 theorems
and 209,751 empty-kernel groups, with unchanged metadata and theorem axioms. Of its theorems,
291 retain Lake-specific axioms; none depends on `sorryAx` or compiler/native axioms.
[Counts and receipt hashes](../../README.md#fresh-aws-result-2026-11-05) distinguish that
faithful import from a standard-axiom-only claim. Fresh Mathlib remains pending.
Historical receipts retain the old comparator's limits.
Local execution provenance is separate from unsigned portable receipts; remote authentication
is not supplied. Unsupported declarations or detected statement, metadata or axiom changes
fail verification.
Importing a proposition named `RiemannHypothesis` does not prove RH.
