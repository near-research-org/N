# How we work here

The goal is the fundamental theorem of economics: what wealth is, and so what intelligence is
(FTE's [WHY.md](https://github.com/near-research-org/FTE/blob/main/src/WHY.md)). Mathematics comes first, with RH as the benchmark, then physics.
The current work and its order are in FTN's [GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md).

## N1

The N language and prover (the kernel, formerly “N1”) is described in [src/docs/N-kernel.md](src/docs/N-kernel.md). Keep the three layers
of [src/docs/N.md](src/docs/N.md) distinct:

- **Core:** only 𝒩. The core never changes; it does not assume numbers, primes or a chain.
- **Space:** how 𝒩 is placed. These inference rules are provisional. Every proof records
  which rules it uses; a prover's imported inference rules enter here.
- **Library:** everything built using those rules, including flowers, numbers and the chain.
  The bracket text form is library too: `( … )` is a center with unordered contents; `()`
  is a lone center. See `src/native/066-flowers` and `067-n1-checker`.

The 027 gear notation and 040/041 glyph notation are **history**, not the current core.
Their results, and the 064 catalogue, remain a mathematical library with their recorded
assumptions and verification status. Reuse them without treating their old syntax as N1's
current definition.

## The loop

1. **State it in N1.** Use the current placements or bracket form, and name the rules of
   space and library definitions used. Translate classical sources before building on them.
2. **Prove it as N steps.** Name every law each step uses and every remaining hole.
3. **Check finite cases by reading records back.** Small Python checkers are fine. Numerics
   are experiments: label them as such and keep them short.
4. **Find the pattern.** Ask which laws a result uses, where it stops, and what N1 is
   missing.
5. **The N1 kernel checks it.** A proof counts when N1's own kernel accepts it. Exporting to Lean
   is an optional cross-check afterwards.

**N1 first, Lean last applies to mathematical proofs.** The export, replay, package and
verification pipeline is Lean-facing infrastructure and can be developed directly. Importing
an existing proof records its source, rules of space, library and verification status.

## Order and ownership

- Follow FTN's [GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md): phase 0 preservation, phase 1 cleanup, phase 2 the
  working pipeline, then phase 3 Near's Hypothesis and phase 4 the open problems. Only phases
  3 and 4 may run together, after phase 2 works.
- Codex owns that goal. Claude owns physics: the model in the [ToE](https://github.com/near-research-org/ToE)
  repository's `src/`; do not edit it.
- A second Codex thread owns the physics checker, [research/physics/scorer/GOAL-CHECKER.md](research/physics/scorer/GOAL-CHECKER.md),
  and works only in `research/physics/scorer/`.
- N is the active repository. Keep legacy repositories archived. Shelve retired work;
  never delete unpushed work. Remove preserved worktrees or duplicates only with Pedro's
  confirmation and the build-independence checks required by the goal.

## Don't

- **Don't grind Lean proofs** before the N1 proof exists; the infrastructure exception above
  does not make an unfinished mathematical argument a proof.
- **Don't drift into a classical framework** (Hilbert spaces, operators, sieves) without
  translating each step back into N1.
- **Don't claim an open problem is proved** until every hole is closed and a fresh kernel
  checks it. Say when a result is a known equivalence. Every README ends with an honest status:
  N proof, Lean-checked, conditional on named holes, numerics, or infrastructure still pending.
- **Don't send email or post anywhere external** without the user's approval.

## Layout

Two folders at the top:

- `src/`: N itself.
  - `src/kernel/`: the canonical N in Bend 2, in progress: one law (the isomorphism: the run from the
    big bang, one isomorph per tick), everything else a theorem, no axioms. Gate: `src/kernel/check.sh`.
    The versions below retire once it covers them (see its README).
  - `src/checker/`: the proof checker in Bend 2, gated against the Python kernel (`golden.py`).
  - `src/lang/`: the Python kernel, the standard library (`lib/*.n`) and tactics.
  - `src/n/`: the `n` command line (packages, Lean import/export, hammer, cloud).
  - `src/docs/`: what N is (`N.md`), how it is written (`N-kernel.md`) and module docs.
  - `src/shelves/`: preservation reports and manifests.
  - `src/native/`: native modules run by the loader, including the bracket form (`066-flowers`) and
    the placement checker (`067-n1-checker`).
  - `src/environment/`: the locked Lean slice (`upstream/`, `dependency-lock.json`) and its restore
    and build scripts.
  - `src/nix/flake.nix` also exports N to modules: `packages.kernel` and `lib.checkModule`.
- `research/physics/scorer/`: the physics scorer, which scores ToE's predictions against the observation
  catalogue for SM, GR and Cosmology. It stays in N for now (its AWS runs use N's tree). The proof
  checker's golden suite is `src/lang/lib/` plus the N1 repository's proved rounds.
- **Modules are their own repositories,** each pinned to N with Nix, next to this checkout in
  `~/Developer/Near/`. Each is `AGENTS.md`, an N module, `flake.nix` and `src/` (work in progress and
  history); `nix flake check` runs N's kernel on it. A tagged release is finished; `main` is work in
  progress. Three cores hold the assumptions, and only a core may add rules of space, logic,
  imports or axioms; every other module is checked `--downstream` (definitions, theorems and
  targets only) on top of its core:

  ```
  FTN ──► GRH, PvsNP                                                 math
   └──► ToE ──► SM, GR, Cosmology                                    physics
         └──► FTE ──► GE, GameTheory, AssetPricing, SocialChoice     economics
  ```

  All are in [near-research-org](https://github.com/near-research-org) under those names.
- Nix config sits in a `nix/` folder inside the part that runs it, and those folders hold only
  Nix: `src/nix/` (local dev: Lean, Python; the hammer's Linux build shell), `src/cloud/nix/` (AWS
  machines) and `research/physics/scorer/cosmology/cloud/nix/` (cosmology runs). Module repositories keep
  their `flake.nix` at the root.
