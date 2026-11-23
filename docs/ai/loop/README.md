# The research loop

Three kinds of intelligence and one checker:
- **Pedro: the first prime.** He chooses where to start and states it precisely (`TARGET.md`), then
  picks what goes to Codex (`TASK.md`).
- **Claude: births.** Many diverse candidates: restatements, lemmas, invariants, new definitions. They
  are written as N1 modules (`candidates/*.n`), each from a different angle so the samples are not
  correlated.
- **N1: the only labeller.** The kernel plus N1's own auto prover, run by `loop/check.py`. They label
  every birth: REJECTED if the kernel will not load it, PROVED-BY-N1 if it is easy (banked on the
  spot), OPEN otherwise. Nothing is thrown away; every birth reaches Pedro.
- **Codex: veritas.** It proves the one candidate Pedro picks, exactly as `TASK.md` states it, in N1
  with N1's tools. The kernel checks the proof, and verified lemmas go into the library.

## One round

1. **Target (Pedro).** `TARGET.md` holds:
   - the target, in N1 or in plain words;
   - where to start, and the modules that matter;
   - what is ruled out;
   - what has already failed.
2. **Births (Claude).** Up to 8 angles run in parallel ([BIRTHS.md](BIRTHS.md)). Each writes one
   module into `candidates/`, with a short reason for every target.
3. **Labels (N1).** `python3 -B loop/check.py loop/rounds/NNN-name` writes `LABELS.md`. Every target
   ends up REJECTED, PROVED-BY-N1 or OPEN.
4. **Pick (Pedro).** He chooses one OPEN target and nails `TASK.md`. Claude can draft it; Pedro
   decides.
5. **Veritas (Codex).** Pedro hands `TASK.md` to Codex. Codex proves the target in N1 and writes
   `RESULT.md`.
6. **Next round.** Verified lemmas join the library, and failures and obstructions go into the next
   `TARGET.md`. The library is the loop's memory: the models' weights cannot learn, but the library
   can.

## Rules

- **Only N1 labels, and nobody filters.** Codex never filters or ranks births, and Claude never vetoes
  them. Pedro sees every birth and may drop any.
- **Claude and Codex never talk to each other.** Handoffs go through the round folder, and Pedro
  carries `TASK.md` to Codex.
- **Depth comes only after a direction verifies.** Codex works only on an OPEN target that Pedro
  picked.
- **Breadth for births, depth for veritas.** Births are many and short: moderate effort, diverse
  context. Codex runs at high effort on one task.
- **No numerics as evidence.** Finite cases are checked in N1, or labelled as experiments that decide
  nothing.
- **The core 𝒩 never changes.** A new rule of space needs Pedro's approval, as `chord.grow` does in
  088. Every new library definition is marked as new in its candidate.
- **Library changes go through Codex,** which owns `n/` ([GOAL.md](../docs/GOAL.md)). The loop
  folder only reads N1.
- **Budget per round,** unless Pedro says otherwise:
  - at most 8 birth angles;
  - 20 s of the auto prover per target (`LOOP_SECONDS`);
  - at most 3 Codex attempts per task.
- **Honest status in every `RESULT.md`:** proved and kernel-checked, conditional on named holes, or
  open.

## Files

- [check.py](../../../src/research/ai/loop/check.py): the labeller.
- [BIRTHS.md](BIRTHS.md): the angles, and the prompt every birth agent receives.
- [rounds/TEMPLATE](rounds/TEMPLATE): `TARGET.md`, `TASK.md` and `RESULT.md`.
- [rounds/000-demo](rounds/000-demo): the labeller's own test. It holds one REJECTED target, two
  PROVED-BY-N1 and one OPEN.

## Status

Infrastructure only. The labeller runs on the demo round, and no round has run on a real target yet.
`check.py` loads candidates through N1's module roots (`N1_PATH`, in Codex's current work), or
through a temporary copy of the library when an N1 has no roots.
