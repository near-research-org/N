# N prover, stage 1: the kernel's checking in Bend 2

Decision (Pedro, 2026-11-06, recorded in [FTN/src/FTN.md](https://github.com/near-research-org/FTN/blob/main/src/FTN.md)): N's prover is written in
Bend 2, and the Lean suite stays as the independent double measure. During the transition the Python
kernel (`src/lang/kernel.py`) stays as a cross-check. The Bend checker gets sole authority only when
the golden suite passes identically through both kernels.

**Source naming.** N's native source extension is `.n` from now on. The existing `.n` files are the
legacy format. They stay readable through the transition and they make up the golden suite. The
serialized files written here end in `.terms`, never `.n`.

## What stage 1 covers

- `check.bend` holds the trusted logic, run by the installed Bend 2.0.29 (`~/.bend/bin/bend`). It covers:
  - placements as an ADT: marks, placements, term, spread and context variables, tuples, bare
    contexts, de Bruijn holes, merges, defined functions, plus an error node standing for the cases
    where `kernel.py` raises;
  - canonical form: merges flattened into place and children sorted (Bend uses its own total order;
    only equality of canonical forms matters, and that is order-independent);
  - substitution, spread splicing, context filling (`fill`, `apply_ctx`, curried several-argument
    contexts, binders, loose holes);
  - every check in `check_theorem`: duplicate line labels; unknown rules; exact variable sets; the
    value shape rules for term, spread and context variables (role marks, merges carrying role
    petals, tuples, loose holes, context arity); fresh variables (single, not in the statement, not
    in other values, not in extra hypotheses); Metamath-style disjoint pairs (rule pairs against the
    theorem's declared pairs); premise counts; line premises; `[.. |- ..]` rule-premises answered by
    a checked theorem with extra lines (no fresh variables, its own disjoint pairs held here); the
    result's loose holes; the last line equal to the statement;
  - the builtin `distinct`, with the kernel's actual unfolding of marks into character-code chains,
    not a structural shortcut. A mark `a` and the pure placement it unfolds to are equal for
    `distinct`, just as in Python;
  - admission of a checked theorem as a rule, as `Rule(...)` does it: a variable used as two kinds,
    conflicting context arities, a loose hole in a hypothesis, and well-formed disjoint pairs. Bend
    builds each accepted theorem's rule itself and later steps cite it.
- `shim.py` is untrusted. It parses `.n` text and loads modules with the existing loader (`n1.py`'s
  `World`). It records each call the loader makes into `check_theorem`, and serializes the inputs
  (rules, statements, substitutions, citations) as a stream of U32 words.
- `golden.py` is the gate. It runs both kernels over the suite and over corrupted proofs, then
  writes `out/report.json`.

## What stage 1 defers (the boundary)

- **Parsing stays in Python** (`syntax.py`), and so does **loading**: resolving `uses`, declared marks
  and functions, duplicate names, the equation-between-constructors guard, and generating `inductive`
  rules. Bend receives the generated induction rules as rules. Stage 2 ports the parser and loader.
- **Search stays in Python** (`tactics/`). It is untrusted anyway, and porting it is stage 2.
- The Bend checker returns accept or reject, not the kernel's error messages.
- **Termination is not Bend-proven.** Every def is `@unsafe`; see the obstructions below.

## Golden gate (run 2026-11-06)

`python3 -B src/checker/golden.py --negatives 100` built the binary with `bend check.bend -o build/check`
and ran it on 10 CPU cores, though the code makes no parallel calls.

| what | count |
| --- | --- |
| theorems checked by both kernels | **12,649** (128,957 steps) |
| identical verdicts | **12,649 / 12,649**, no divergence |
| `src/lang/lib/*.n`: all 91 modules | 1 world loading all of them, plus 45 modules that only load alone (their scratch-bank theorem names clash), each in its own world; every module loads |
| `loop/rounds/*/proved/*.n` (N repository) | 56 / 56 files (12 candidate-module worlds) |
| negative tests (20 each: wrong citation, wrong substitution, swapped dependent steps, altered conclusion, wrong line cited) | **100 / 100 identical**; 99 rejected by both, 1 substitution change accepted by both (that corrupted proof is still valid) |

Fine print:
- The theorems of a module that loads alone are counted once in its own world, and possibly again in
  the combined world for the part that loaded before the clash.
- In a round world, only the proved file's theorems are checked. Library theorems enter that world
  as rules, already checked in the library job.
- The 28 proved files of round 021 repeat theorems that their candidate module already holds under
  the same names, so they are checked under renamed copies (`.golden`). The names are not semantics.

## Benchmark (checking only; parsing excluded on both sides)

| | seconds |
| --- | --- |
| Python kernel, timed inside the loader | 19.6 |
| Python kernel, warm re-run of the same `check_theorem` inputs | 11.4 |
| Bend binary, full run | 2.13 |
| Bend binary, decode only (`check golden.terms decode`) | 0.93 |
| **Bend checking (full − decode)** | **1.20** |

Bend checking is about **9.5× faster** than the warm Python kernel, and about 16× faster than Python
timed inside the loader. Both numbers are single-threaded. The gain is modest because checking is
cheap in Python too: about 1 ms per theorem. It matters for the scale of search, not for the current
library.

## Bend 2.0.29 obstructions met

- No mutual recursion outside `@unsafe`. A placement holds a list of placements, so a term walk needs
  a term function and a list function. Every def is therefore `@unsafe`, which also lets a def call
  one written below it.
- `match` scrutinizes only parameters and pattern fields. A computed value, a `let`, or a variable
  bound inside a multi-scrutinee case must be passed to a helper def, and the same holds for
  destructuring a computed tuple. As a result the code is a long chain of small continuation defs.
- Constructor names are global and clash with Base (`MTip`), so the trie uses `ITip` / `ILeaf` /
  `INode`.
- `File.open` accepts `"r"`, not `"rb"`. The input is read as a list of bytes, one cons cell each, and
  packed into U32 words.
- Strings are slow, so names are interned to U32 in the shim. Roles `#k` are encoded as
  `0x40000000 + k`.

## Honest status

Infrastructure. The Bend checker agrees with the Python kernel on every kernel-checked proof in the
repository and on 100 corruptions. It is not yet the authority:
- parsing and loading are still Python;
- its termination is unproven;
- the Python kernel and the Swift re-checker remain the cross-checks.

Sole authority waits on stage 2 (parser and loader in Bend) and on the same gate passing again.
