# Goal (Codex): build the N1 prover, then Near's Hypothesis and the open problems

Read first: [AGENTS.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/AGENTS.md), [N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md), [N-kernel.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md), [WHY.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/economics/WHY.md),
[PLAN.md](PLAN.md). Repository: `near-research-org/fundamental-theory-of-n` (private), local at `~/Developer/Near/N`,
branch `main`.

**Who works where.**
- **Codex** owns everything in this goal.
- **Claude works only on physics,** in its own worktree `~/Developer/Near/N-physics` (branch
  `physics`, merged into `main`). Do not edit `N/research/physics/theory/`.

Work in this order. Each phase is done before the next one starts, except where noted.

## Phase 0: one repository, one tree

- **N is the only repository.** The related repositories are already shelved: transferred to
  `near-research-org` and archived, with local work on shelf branches (`N/src/shelves/`). Keep them
  archived.
- **The main checkout may hold uncommitted work from another session** (`n/` adapters, infra,
  packages; `GRH/src/GOAL-RH.md`). Ask Pedro whether that session has finished. Once it has, review
  that work and commit it as it is, with a message saying where it came from. Then `n/` is
  yours.
- **Stray worktrees and clones.**
  - **What exists.** `git worktree list` shows extra trees, such as
    `~/Developer/Near/N-resume-20261103` and
    `~/Developer/Archive/n1-precompiler-20261103-90fe35c/held-filtered-worktree`, besides the
    main checkout and Claude's `N-physics`.
  - **Preserve first.** For each one, make sure every commit is pushed to a branch on `origin`
    (a shelf branch if needed).
  - **Remove only after confirming.** Then list them for Pedro, and remove a worktree only after
    he confirms. Never delete unpushed work.
- **Local duplicates.** The same applies to the local Codex workspaces and duplicate checkouts
  mentioned in the old goal: they may be removed only once N builds without them, and only after
  Pedro confirms.

## Phase 1: clean up

- **One index.** A short `AGENTS.md` saying what each document is for, and one place listing
  every iteration with its honest status: N proof, Lean-checked, conditional on named holes, or
  numerics. `GRH/src/README.md` stays the RH index.
- **Docs that match the work.**
  - **N1's notation.** `AGENTS.md` still describes the 027 gear core and the 040/041 glyphs as
    N1. N1 is now 𝒩, its placement and the bracket form (`N/src/docs/N-kernel.md`, 066, 067). Update
    `AGENTS.md` to say so, and mark the older notations as history.
  - **References.** Fix references to missing files (for example `GOAL-CODEX.md`).
  - **Status lines.** Every README ends with an honest status.
- **One command to check everything that should build:** the Lean folders in `GRH/src/iterations`,
  the checker (067, 078), and the Python records. Report what fails.
- **Shelve, don't delete.** Anything retired moves to a shelf branch or a `shelves/` folder.

## Phase 2: build the N1 prover (the main work)

**What N1 is.** N1 is its own prover. Proofs are written in N1 and checked by N1. The checker is
built for N1, runs N1's rules, and does not call Lean or any other prover to decide whether a
proof is valid. N1 may export to Lean afterwards, as an extra cross-check, but it is not Lean,
and it is not a front end for Lean. Its surface syntax may look like Lean's where that makes it
easier to use.

**What Lean is for.** Lean and Mathlib are material to absorb, not the engine:
- **Learn from them** how to build a kernel: terms, definitional equality, inductive types,
  universes and elaboration.
- **Absorb their library.** The existing import of Lean's declarations into N1 packages (done in
  November) is the starting library. Once N1's own kernel can check those declarations, they
  become N1 theorems checked by N1.
- **Cross-check.** Exporting an N1 proof to Lean is optional, afterwards.

**Status (2026-11-05, Claude, overnight).** A working N1 kernel and language exist in
[N/src/lang](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/lang/README.md). The kernel is Python, about 560 lines, and calls no other prover.
A second kernel, written independently in Swift (`N/src/lang/swift`), re-checks the export of every
theorem.
- **The rules of space** are modules: time (S1, S2) and arrows (S3), with the space, force and
  hierarchy statements imported.
- **Checked universal theorems.** The divisor-arrow balance at every tick (Σ_{d|n} μ(d) = [n = 1]),
  and the balance of every flower the birth rule reaches. Also the whole-universe identity
  Σ_d μ(d)⌊N/d⌋ = 1, the function-field twin's exact balance, and the twisted balance.
- **The library: Metamath's set.mm, checked by N1's kernel.** N1's kernel checks all 48,188 theorems
  of set.mm from ZFC (3.9M steps, 0 failures), and the Swift kernel agrees on every one. Metamath's only inference is
  substitution, like N1's, so each proof becomes an N1 proof step for step (087). That covers the
  reals, analysis, algebra and number theory: the prime number theorem, Dirichlet, Selberg, and
  Σ μ(n)/n = O(1).
- **RH and GRH as targets** in set.mm's vocabulary (ζ, Mertens, clock and twisted forms).
- **Tools:** search over the library, and lemmas extracted from checked proofs.
- **Imports.** Mathlib's ζ statements, as named facts with receipts.

**Left for phase 2:**
- the universal birth certificate in N1 (drawn flowers = the numerals);
- re-checking imported Lean declarations inside N1, which needs Lean's typing rules as an N1 module.
  For the analytic library, set.mm now gives N1-checked reals, sums and asymptotics;
- a bridge from the native modules to set.mm (an interpretation of the rules of space in ZFC);
- the middle rung `mm.pnt.clock` (C(x) = o(x), equivalent to PNT) derived in N1.

**Build, in this order:**
1. **The N1 kernel.** A small trusted checker, in `n/`, written for N1. It grows from the 067
   checker: N's core 𝒩, placements, the bracket form, and every rule of space named per step.
   - Write it in a language you can keep small and auditable (Rust or OCaml preferred). It must not
     call Lean.
   - **First milestone:** 067's and 078's statements (births are the primes; generated flowers
     equal the Matula–Göbel flowers) and 079's pair-floor identity, proved in N1 and checked by
     the N1 kernel alone.
2. **The library.** Re-check the imported Lean core library in the N1 kernel, then Mathlib's
   number theory (ζ, the Euler product, the functional equation, nonvanishing on Re s = 1, the prime
   sums). Report counts and failures. Use AWS only where one machine is not enough, and stop every
   instance when its job ends.
3. **The `n` CLI** for writing and checking N1 proofs (Codex and Claude both use it): syntax
   trees, search over the library, the hammers (E, Vampire, Z3, cvc5) as proof suggesters whose
   output N1 re-checks, and Lean export as an optional cross-check.
4. **Claude's files.** `N/research/physics/theory/{time,space,force,hierarchy}` and
   `GRH/src/iterations/081-locking` have N1 statements with Lean translations. Re-state and check them
   in N1 as the kernel matures; do not edit `N/research/physics/theory/`, put the N1 versions under `n/`.

**Done means.** The 078 and 079 results and the 081 statements are checked by the N1 kernel with
Lean switched off, and the library needed for RH work (ζ, its functional equation, the prime sums)
is available as N1-checked packages.

**Stop the old pipeline work.** Do not continue the Lean round-trip verification runs or the
Mathlib corpus checks for their own sake; use what was imported as input to the N1 kernel.

## Phase 3: Near's Hypothesis

Continue [GOAL-RH.md](https://github.com/near-research-org/GRH/blob/main/src/GOAL-RH.md) from 078 (the birth certificate and the scale-transfer gap).

**What Near's Hypothesis is now.**
- **The birth rule** (075) draws the agreeing line.
- **RH is a whole-universe balance** of its arrows (075, 076).
- **The open step** is carrying the tick-time conservation over to scale-time (078's
  scale-transfer gap).
- **The readers form** (074): the class arrow does not see the chain drawing. Readers cheap in
  both drawings are exactly χ(n)·n^(−iτ), so RH and GRH are its both-cheap corner.

**Deliverables.**
- **One N1 statement of Near's Hypothesis,** with an explicit cost bound that is neither false
  nor empty.
- **Green's theorem** (μ against bounded-depth circuits) as a checked instance.
- **RH and GRH as stated instances** (068: GRH ⇒ RH).
- **The checker prints** RH ⇐ (Near's Hypothesis) ∧ (named analytic holes).

## Phase 4: every open problem in N1

With N1 working, give it the problems. For each one:
- the N1 statement;
- the corner it lives in;
- a checked dependency record, which says one of:
  - it cracks;
  - it is conditional on GRH or on Near's Hypothesis, with every hole named;
  - it sits in the same space as RH, and shows more of its shape.

**The problems:**
- **The Millennium problems left open:**
  - RH / GRH;
  - Birch and Swinnerton-Dyer (start from 069);
  - P vs NP (Near's Hypothesis claims they are the same kind of bottleneck as RH);
  - Hodge;
  - Yang–Mills existence and mass gap (Near's prediction: it depends on GRH or on the same
    underlying conjecture);
  - Navier–Stokes, scrutinizing OpenAI's claimed blowup (September 2026).
- **The extra problems:**
  - Collatz;
  - Goldbach (even);
  - twin primes, to test whether the parity wall and the space hole are the same thing;
  - abc.

Phases 3 and 4 may run together once the N1 kernel checks the 078 and 079 results on its own.

## Rules

- **The core of N never changes.** A prover's inference rules enter as rules of space; its
  definitions enter as standard library.
- **N1 checks N1.** A proof counts when the N1 kernel accepts it. Lean is an optional cross-check
  afterwards. Numerics are records, labelled as such.
- **Nothing is proved until its last hole is closed.** No claim of RH or of any Millennium
  problem without the N1 kernel's check. Say when a result is a known equivalence.
- **Never delete repositories or unpushed work.** Shelve it instead.
- **Nothing external.** Send no email and post nowhere without Pedro's approval.
- **Push.** Commit and push to `main` as you go.
