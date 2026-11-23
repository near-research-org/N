# N1 kernel in Swift: an independent second implementation

`n1check` re-checks every theorem of an N1 export with a kernel written from scratch in Swift. It
reimplements the semantics of [`../kernel.py`](../kernel.py) from the spec ([`../README.md`](../README.md))
and that source. It shares no code with the Python kernel and calls no Python and no prover. Python
is used only as the front end that writes the export: `n1.py export` for the library, and
`tactics/export_mm.py` for set.mm's translation ([below](#setmm-the-n1-export-v2-stream)).

| file | role |
| --- | --- |
| `N1Kernel.swift` | the kernel: canonical placements, substitution, holes and binders, contexts, merging, `distinct`, disjoint pairs, the theorem checker |
| `main.swift` | a strict JSON reader, the n1-export-v1 decoder, the check loop and the report |
| `Stream.swift` | the n1-export-v2 reader: one pass over a line stream of numbered nodes |
| `check.sh` | export with the Python front end, build if needed, re-check |
| `test_negative.py` | tampered exports that must be rejected, plus positive controls (`json` and `subprocess` only; it never imports the Python kernel) |
| `test_stream.py` | the same for an n1-export-v2 stream of set.mm |

## Run

```sh
./check.sh                                       # export, build if needed, re-check; exit 0 iff all pass
./check.sh --mm set.mm --upto cdj3i              # the same for set.mm's main part (n1-export-v2)
swiftc -O -o n1check N1Kernel.swift main.swift Stream.swift   # build by hand
./n1check EXPORT [-v] [-q]                       # -v also lists the axioms as they load; -q no ok lines
python3 -I test_negative.py [EXPORT.json]        # negative tests (exports to a temp file if no file is given)
python3 -I test_stream.py STREAM.n1x             # negative tests on a set.mm stream
```

The JSON reader is its own because Foundation's `JSONSerialization` refuses nesting deeper than about
512 levels. The checker runs on a thread with a 512 MB stack, so deep terms cannot overflow it.

## What it checks

It reads `{"format": "n1-export-v1", "rules": [...]}`, or an n1-export-v2 stream, in definition order.
Axioms load as rules. Each theorem is re-checked against the rules defined before it, and only a
checked theorem becomes a rule.

- **Placements.** A placement is unordered, with multiplicity. Every node is hash-consed in a store,
  and a placement's petals are sorted by store index: a deterministic total order of this
  implementation, unrelated to Python's tuple order. Two lines are equal exactly when they are the
  same store index. A petal `x*` with `x` a placement merges `x`'s petals in. `x*` with `x` a mark is
  an error. Any other `x*` stays as an opaque merge.
- **Substitution.** Term variables, spread variables (spliced among the petals), contexts filled with
  one argument or several (`P[a, b]` binds `_1 := a`, `_0 := b`: the last argument fills `_0` first),
  bare contexts (the value goes in holes and all), defined functions (opaque).
- **Holes and binders.** Holes are de Bruijn indices. The binder is a placement with the mark `all`
  among its petals. Filling decrements the holes beyond the filled index. Loose holes are computed
  relative to each node.
- **Each step:**
  - every variable of the rule gets a value, and nothing else does;
  - kinds: a term variable gets one closed term, a spread variable a list of closed petals, a context
    a term whose loose holes are within its arity;
  - fresh variables: the value is a single variable of the proof that is not in the theorem's
    statement, not in any other value of the step, and not in the extra hypothesis lines;
  - disjoint pairs (Metamath's `$d`): for a rule's pair `(a, b)`, every variable of `a`'s value and
    every variable of `b`'s value differ and are declared in the theorem's `proof_dv`;
  - cited lines equal the rule's hypotheses after substitution;
  - a rule-premise `[H |- C]` is discharged by an earlier theorem, or by a rule without fresh
    variables. Its hypotheses must equal the instantiated `H` followed by the extra lines, and its
    conclusion the instantiated `C`;
  - the result has no loose hole.
- **Each theorem.** Its hypotheses are statements, with no rule-premises. It declares no fresh
  variables. Its last line equals its statement. Its own disjoint pairs (`dv`) are recomputed as the
  pairs of `proof_dv` among its statement's variables, and the exported `dv` must equal them, so an
  export cannot drop a pair the proof needed. Every statement (axiom or theorem) gives each variable
  one kind and each context one arity, has only term variables in its disjoint pairs, and has no
  loose hole.
- **`distinct`.** It takes exactly `A` and `B`. Both must be ground placements (marks and placements
  only) and neither may be a role mark. It holds iff their unfoldings differ. A mark unfolds to
  `(() tail ((())))`, where `tail` nests the chains of its name's code points. It concludes
  `not(eq(A, B))`.

## What it trusts

- **The exported axioms.** They come from the Python front end. `syntax.py` turns `.n` text into
  statements. `n1.py` checks that marks and functions are declared, refuses equations between
  constructor terms, and generates each `p.induct` rule from an `inductive` declaration after its
  closed-world checks. `tactics/import_mm.py` translates set.mm's axioms. This kernel loads axioms as
  given. It does not re-derive inductive rules or redo those front-end checks. It does check that
  every axiom is well-formed as a rule (kinds, arities, fresh variables that occur, disjoint pairs of
  term variables, no loose hole).
- **The statements and their order.** What is proved is what the export states, in the export's
  definition order.
- **The platform:** the Swift compiler, Foundation (used only to read the file), the OS.

## set.mm: the n1-export-v2 stream

[`../tactics/export_mm.py`](../tactics/export_mm.py) writes set.mm's translation into N1: the rules
and proofs that `import_mm.run` hands to kernel.py, in the same order. First come the importer's four
rules: `mm.dummy.wff`, `mm.dummy.class` and `mm.dummy.setvar` (`|- type(X) fresh X`), and
`mm.restate` (`X |- X`). Then each `$a` is an axiom (layer `metamath`). Each `$p` is a theorem with
its translated proof, its disjoint pairs, and the pairs its proof may use, dummies included. The
exporter never calls kernel.py's checker.

n1-export-v1 repeats whole trees in every substitution, which for set.mm would be many gigabytes. An
n1-export-v2 stream writes every node once and then cites it by number, one record per line:

| records | meaning |
| --- | --- |
| `A "name"`, `V "name"`, ..., `P i...` | a node, in the forms of v1; it gets the next number |
| `axiom "name" "layer"`, `theorem "name"` | a rule starts; its statement's nodes come before it |
| `hyp i`, `premise c h...`, `concl i`, `fresh "X"...`, `dv "a" "b"`, `pdv "a" "b"` | the statement, its disjoint pairs, the pairs its proof may use |
| `step "label" "rule"`, `val "X" i`, `vals "Xs" i...`, `ref "label"`, `thm "name" "line"...` | a proof step: its values, then what it cites |
| `end` | an axiom loads; a theorem is checked |

A node outside a rule belongs to the global table, which holds every statement. A node inside a
proof belongs to that proof, and after `end` its number is given again. The largest proof table in
set.mm has 2,507 nodes. Numbers are only the export's shorthand: each node is interned in the
kernel's store, and the store decides equality. The reader is as strict as the v1 reader: one space
between fields, names as JSON strings, no unknown record, and a statement cites global nodes only. A
record that breaks the format refuses the whole stream. The kernel's store keeps every node it makes,
so memory grows with the number of distinct nodes the checks make, not with the size of the stream.

**Results** (set.mm commit `bb40d1b`, sha256 `7d332a1e…`; Apple M4, 24 GB; 2026-11-05):

| scope | theorems re-checked | steps | axioms | stream | Swift | kernel.py (`import_mm.run`) |
| --- | --- | --- | --- | --- | --- | --- |
| the cone of `mm.musum` | 5,293 of 5,293 | 138,162 | 335 | 11 MB, 4 s | 1.0 s | 6.9 s |
| the main part (`--upto cdj3i`) | 31,212 of 31,212 | 2,311,191 | 1,865 | 199 MB, 42 s | 12.9 s, 0.8 GB | 97 s, 1.8 GB |
| all of set.mm | 48,188 of 48,188 | 3,916,454 | 3,086 | 345 MB, 78 s | 22.0 s, 1.4 GB | 176 s, 3.3 GB |

- **The verdicts agree.** Both kernels accept the same theorems, in the same order, and count the
  same steps.
- **What the times cover.** Times are wall clock. Swift's covers reading the stream and checking
  it; for the main part that is 2.5 s reading and 10.2 s checking. kernel.py's covers reading set.mm
  (1.5 s), translating the proofs (28.6 s) and checking them (66.6 s). The stream column is the
  Python front end that writes the export, reading and translating included.
- **The axioms.** The axiom counts include the importer's four rules: set.mm's main part has 1,861
  `$a` statements, and all of set.mm has 3,082.
- **The checks.** Every step's substitution, cited lines, disjoint pairs and fresh dummies are
  checked. In the main part, 17,568 proofs declare pairs. Each theorem's own pairs are recomputed
  from its proof's pairs.
- **Negative tests.** `test_stream.py` on the cone of `mm.musum`: 17 of 17 as expected. Each case
  tampers with a copy of the stream:
  - a proof: swapped values, swapped premises of ax-mp, ax-mp replaced by ax-1, the last step
    dropped, a dummy taken from the statement, disjoint pairs removed from the proof or the
    statement;
  - a theorem citing a rejected one;
  - seven breaks of the format.

  The positive control writes every placement's petals in reverse order.

**What this re-check trusts**, beyond the kernel and the platform:

- **The exported axioms.** These are set.mm's `$a` statements as parsed by the untrusted importer
  (`tactics/import_mm.py`: its grammar, variable names and argument order), and its four rules.
- **The theorem statements as the importer parsed them.** Each proof must derive its exported
  statement. Whether that N1 statement says what the Metamath statement says rests on the importer,
  which requires each statement to have exactly one parse.
- **The selection and order:** database order, up to `cdj3i` for the main part.

## Stricter than kernel.py

kernel.py leaves some invariants of the spec to its parser. This kernel checks them itself, because
proofs also reach a kernel without the parser: through tactics, `n1.py run` and this export.

- **A term variable's value is one term.** It is not a spread, a merge or a tuple, and not a role
  mark. A context's value is a term with holes, under the same conditions. Spread values are petals.
- **Spreads and merges** stand only among the petals of a placement. A tuple is only the argument of
  a context, with at least two arguments.
- **One kind per variable** across all of a rule's patterns, also within a single pattern.
- **A bare context** takes one argument wherever it is applied.
- **A rule-premise discharged by a theorem or rule with disjoint pairs:** those pairs must be declared
  in the proof's `proof_dv`. The theorem is used with its own variables, since its statement equals
  the instantiated premise, so its side condition becomes this proof's.
- **Strict input.** Every node, step and reference must have exactly its expected fields, hole
  indices are natural numbers, and names compare by exact Unicode scalars. An unknown key is refused,
  so a condition the export adds later cannot be skipped silently.

### What kernel.py accepted when this kernel was written

kernel.py has since closed these gaps, with regression tests: most in commit `fe6f2908e`, and the
last, a context used both bare and with two arguments, in commit `286ef7d1d`, where kernel.py now
refuses it as this kernel does. The record as first found:

**Through `.n` text (a soundness gap).** A rule-premise discharge ignores the discharging rule's
disjoint pairs. This module checks under `n1.py`'s `World`, with no pair declared:

```
theorem gap.ded: setvar(Sx) |- imp(wff(Ph), wi(Ph, wal(Ph, Sx)))
proof
  1: ded {A := wff(Ph); B := wi(Ph, wal(Ph, Sx))} (mm.ax_5[h1])
qed
theorem gap.instance: setvar(Sx) |- imp(wff(wceq(cv(Sx), cv(Sy))), wi(wceq(cv(Sx), cv(Sy)), wal(wceq(cv(Sx), cv(Sy)), Sx)))
proof
  1: gap.ded {Ph := wceq(cv(Sx), cv(Sy)); Sx := Sx} (h1)
qed
```

`gap.instance` is ax-5 with x free in φ: x = y → ∀x x = y. `mm.ax_5` refuses that instance directly
("needs Ph and Sx disjoint; both hold Sx"). This kernel refuses `gap.ded` ("mm.ax_5 needs Ph and Sx
declared disjoint").

**Through `check_theorem` directly** (values `.n` text cannot write; tactics and `n1.py run` build
their own):

- `petal.not.home` with `X := ()*` proves `not(eq((), ()))`. A merge of the lone center has no petal.
  With `eq.refl` and `absurd` that gives `eq(a, b)`, while `distinct` gives `not(eq(a, b))`.
- `X := Ys...` does the same once `Ys := {}`.
- A role mark is accepted as a value: `eq.refl {A := #1}` proves `eq(#1, #1)`, and `f(#2, #3, #1)` and
  `f(#3, #1, #2)` are the same placement.

**Smaller points:**

- within one pattern, a name used as a term and as a spread is not detected;
- a context used both bare and with two arguments is accepted or refused depending on the order in
  which its patterns are walked;
- `distinct` given a list raises a Python `TypeError` rather than rejecting the step.

The library uses none of these. This kernel accepts every library theorem with all its checks on,
and every set.mm theorem kernel.py accepts.

## Results (2026-11-05)

| export | theorems | axioms | result |
| --- | --- | --- | --- |
| `be61c4954` (when this kernel was written) | 89 | 103 | 89 of 89 ok, 1084 steps |
| `263828083` | 95 | 115 | 95 of 95 ok, 1105 steps |
| `9784dab79` (set.mm's first theorems, disjoint pairs) | 2044 | 161 | 2044 of 2044 ok, 14532 steps, 0.4 s |
| set.mm's main part, n1-export-v2 ([above](#setmm-the-n1-export-v2-stream)) | 31,212 | 1,865 | 31,212 of 31,212 ok, 2,311,191 steps, 12.9 s |
| all of set.mm, n1-export-v2 | 48,188 | 3,086 | 48,188 of 48,188 ok, 3,916,454 steps, 22.0 s |

- **Negative tests:** `test_negative.py`, 28 of 28 as expected; on exports without set.mm, 23 of 23
  with 5 skipped. They tamper with real proofs:
  - a wrong substitution;
  - a fresh variable put in the statement;
  - `distinct` on equal placements, also written in another order, and a mark against its own
    unfolding;
  - a rule-premise discharged by the wrong theorem;
  - disjoint pairs removed from a proof or from a theorem's statement.

  They also add appended theorems for each other check, with positive controls.
- **Differential fuzz** (one-off scratch runs, not in this folder): 59,000 mutated copies of library
  theorems were checked by both kernels against the same rules, including mutations of disjoint
  pairs. They gave the same verdict on all but 50. Those 50 are accepted by kernel.py and rejected
  here by the stricter checks above: 22 role marks, 14 merge or spread values, 14 misplaced merges.
  There was never the reverse.

## Status

Infrastructure, working: an independent re-check of the N1 kernel's verdicts on every exported
theorem.

- **Agreement.** It agrees with kernel.py on the whole library and on all of set.mm: 48,188
  theorems, the main part's 31,212 included. For set.mm it trusts the `$a` statements as the
  importer parses them.
- **Gaps found in kernel.py, now closed there.** Rule-premise discharge ignored disjoint pairs,
  which was reachable from `.n` text. Merge, spread and role-mark values were accepted, which was
  reachable only through `check_theorem`.
- **No known difference remains.** The last one, a context used bare and with two arguments, is
  refused by both kernels since commit `286ef7d1d`.
