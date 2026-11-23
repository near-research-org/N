> Moved here from the N repository (`src/math/P-vs-NP/iterations/096-learner`) on 2026-11-08:
> the learner is N1's. Paths below that name N files refer to that repository.

# 096 — The learner in N, and the efficiency foundations

**Context.** Pedro, 2026-11-06, end of the long day: write the 092/094 learner
architecture in N's own syntax, then name the mathematics — beyond NSC — that
would prove the architecture "most efficient," or constrain it, before any
empirical campaign. Statement-first discipline throughout.

## The architecture in N

[`src/lang/lib/learner.n`](../../lib/learner.n), kernel-loaded:
`lstate(B, L)` — a budget of ticks and a ledger; one market day either banks a
receipt (`lstep.buy`) or dissipates a tick (`lstep.burn`). **The door is not in
the building:** `receipt()` has no constructor in the module — nothing inside
the learner's universe can mint one; only the kernel, outside, settles. Zero
drift is thereby a construction, not a policy: hallucination is unbankable by
the absence of a rule. The loop proved the module's floor the same hour
(round 019: `floor.learner.lives`, `floor.learner.burns`, PROVED-BY-N1 — the
searcher found a shorter proof of the second than its author intended).
Induction-shaped laws (ledger-only-receipts via `lstate.induct`; books balance)
are named Codex work.

## The efficiency foundations (the program beyond NSC)

- **F-A, the reframe (Blum).** By the speedup theorem, "the most efficient
  learner" is ill-posed in the absolute: for some problems every program has a
  faster one. The correct crown is: *dominant up to constants, and tight
  against the wall.* All claims below are stated in that frame.
- **F-B, the Levin baseline.** Universal (Levin) search is optimal up to a
  multiplicative constant. The loop is Levin search whose enumeration order is
  continually re-weighted by settlements. Target theorem: the loop never does
  worse than blind Levin search by more than the re-weighting overhead —
  **Levin-dominance** of the architecture. Stateable now; proof imports
  standard material.
- **F-C, wall-tight regret.** Decompose regret against the omniscient
  structure-buyer: (structure not yet learned) + (fair residue). The residue is
  irreducible for every possible learner — that is Near's Hypothesis read as a
  bound on cognition (094). The learnable part obeys online-learning regret
  bounds (provable today for bucket oracles). Together: **no learner beats
  this one by more than the structure gap, and no learner at all crosses the
  wall.**
- **F-D, the greedy constitution (submodularity).** If the marginal value of a
  banked lemma (its cost-reduction over future purchases) is submodular, then
  greedy portfolio choice is (1 − 1/e)-optimal (Nemhauser–Wolsey–Fisher) — a
  mathematical justification of the first prime's greedy TARGET allocation.
  Partially provable; submodularity itself checkable per-world.
- **F-E, the frontier theorem (curriculum is forced).** A sound settler accepts
  a birth-claim only when its prerequisite frontier is banked; hence every
  sound learner's purchase order respects the births' partial order. Found
  empirically in the round-2 toy (counterfeit epidemic under random order;
  17× wealth collapse); order-theoretic, N1/Lean-provable. Curriculum is a
  soundness constraint, not a hyperparameter.
- **F-F, the wealth identity (MDL).** Prediction is compression: the oracle's
  log-loss on settlements equals the ledger's codelength under the oracle as
  prior. Theorem-izes "intelligence is wealth is compression" (the economics
  face) rather than leaving it a slogan. Standard MDL duality; provable.

**Status.** learner.n loaded and floor-proved; F-A/F-B anchors are classical
theorems to import with citations; F-C's learnable half and F-F are provable
with standard material; F-D/F-E are provable targets with empirical companions;
the residue bound in F-C is Near's Hypothesis itself — open, as it should be:
the learner's optimality proof and the Hypothesis are the same wall seen from
the inside.

## The constraint map: existing theorems that settle arc decisions

Decisions settled by known theorems: target allocation (Gittins index), order
within comparables (Smith's rule), oracle-search interface (A* admissibility,
Dechter–Pearl — never overestimate), oracle updates (multiplicative weights /
Hedge), worker restarts (Luby's universal schedule), exploration floor
(Lai–Robbins — dissipation below the log-regret line is rent, not waste),
library pruning (PAC-Bayes/Occam codelength-to-risk), engine-tier delegation
(PCP/GKR — the kernel need not replay GPU-sized searches). Bounded-but-tuned:
oracle features (VC/PAC), submodularity of lemma value (per-world, decides
F-D's greedy guarantee), throughput constants. Irreducibly empirical: exactly
one quantity — the world's structure-share, the NH-gauge reading, which is the
Hypothesis's content seen from inside. The architecture's shape is
theorem-pinned; experiments are instruments, not guesses.
