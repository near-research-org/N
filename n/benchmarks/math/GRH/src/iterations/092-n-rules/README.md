# 092 — N defined formally: the rule inventory, the goal in N's notation, and the missing rules

**Context.** Pedro, 2026-11-06: write the problem — Near's Hypothesis, generalized,
hence GRH — in the fundamental N notation, which first means fixing N's formal
definition; harvest the laws the RH work proved as inference rules; list the
decisions. His working conjecture, recorded here: *the inference rules still
missing are exactly what is missing to prove RH.* This iteration is design and
inventory; nothing here proves anything.

## 1. What is already formal

- **The grammar is formal today.** 𝒩 and placement are implemented exactly in
  `N/src/lang/kernel.py`: finite rooted unordered trees, substitution as the only
  inference, eigenvariables, disjointness, inductive definitions
  ([N1.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N-kernel.md)). The 1D bracket text is a faithful encoding.
  What remains *informal* is the 3D-over-time drawing ([N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md)
  §"Drawing, not lines") — semantics design, deferred by Pedro to a dedicated
  session, borrowing from `N/research/physics/theory/MODEL.md`.
- **The rules of space are S1–S6** (082, locked from physics: tick, birth, arrow,
  force, switch, mirror), plus the **chord law G1–G3** (088, approved 2026-11-06,
  classical certificate [Chord.lean](../090-n-kernel/Chord.lean)).

## 2. The harvest: laws the RH work proved, sorted

| law | status | layer verdict |
| --- | --- | --- |
| turn cancellation (`turn.cancel`) | proved, in use | **space** (stays) |
| per-tick and reachable-state balance (085) | N1-checked | library |
| whole-universe identity, twisted form (085/086) | N1-checked | library |
| Parseval for every clock, from the raw signal | N1-checked | library |
| the first bounding square law (square.n) | N1-checked | library |
| sieve spacing; large sieve at constant L | N1-checked | library |
| chord law (chords grow to half a turn) | **approved rule**, certified | **space** (G3) |
| prime clocks independent; doubling positivity; coupling energy finite ⇔ σ > ½ | Lean-checked (081) | library (imported facts) |

## 3. The missing rules (the decision list for Pedro)

Named from where the proofs stop (084 §3.3, 090 T3), these are the candidate
"missing inference rules" of Pedro's conjecture:

- **R1 — the sphere weight.** S4's weighting, n^(−σ), as a usable movie rule:
  force weighted by the sphere at depth σ. Without it the growing-time face of
  Near's Hypothesis cannot be *stated* natively (090 T3). Classical shadow to
  certify against: Dirichlet series convergence for σ > ½ on squares (081 already
  holds the energy fact in Lean).
- **R2 — the mirror, activated.** S6 as a movie rule: every reach centred on its
  observer; a tick and its mirror come home together. Needed for home-and-mirror
  (the pole pair) to exist natively. Classical shadow: the functional equation —
  certify like the chord law, against an imported Lean fact.
- **R3 — the concentration rule.** The uncertainty principle as S1's order read on
  rhythm: *an arrangement of bounded log-length cannot concentrate its rhythm in a
  band narrower than its budget allows.* This is the engine the ring bands need —
  084 §3.3 shows the one band nothing classical pays is paid only by this; the
  chord law (G3) is its first fragment. Classical shadow: prolate/time-frequency
  bounds (Landau–Slepian–Pollak; Connes–Consani's Sonin estimates). **This is the
  sharpest form of "the missing rule is what's missing for the proof": with R1, R2
  stated and R3 strong enough, the balance law becomes provable movie-side; R3 at
  full strength carries the kernel's weight.**

  **R3's candidate mechanism (Pedro, 2026-11-06): conservation of energy as time,
  plus the spin-plane rigidity of three dimensions.** Read as Noether inside N:
  energy conservation is the charge of time-translation symmetry, and time
  translation is S1 — so the conservation half is S1's Noether pairing, already
  kernel-checked per clock as Parseval (`parseval.n`, `energy.n`). N1.md itself
  records why that half cannot suffice: the square law "moves energy between
  rhythms and readings without bounding it." The bounding half is proposed to come
  from the spin geometry: every clock turns in one plane about one axis (quaternion
  composition, associative — S3's one turning product; octonions lose
  associativity, which is why composition dies above 3D, matching Pedro's earlier
  physics result that only 3D works). Conjectured chain: one plane per clock →
  chords grow to half a turn (G3, certified) → budgeted energy cannot concentrate
  in a band narrower than the budget. To mine next: whether the 3D spins-on-a-plane
  result on the physics side is a positivity statement — R3 needs a positivity
  engine, and 084 §3.3 says the ring band accepts nothing weaker.

  **Mined (2026-11-06): it is a positivity statement.** The physics source is
  `N/research/physics/theory/MODEL.md` §"Why 3, and colour's 8" with
  `N/research/physics/theory/suite/algebra.py` and `suite/cross.py`: lengths are kept under
  multiplication only in the clean systems of size 1, 2, 4, 8 (classically
  Hurwitz's theorem; suite-checked to 1e-13), and cross products — a turning axis
  orthogonal to two directions — exist only in 3 and 7 directions (blind search,
  mismatch 1e-15, none in 2, 4, 5, 6, 8). The positivity core: energy is conserved
  exactly under S3's one product, |ab| = |a||b|, with ab = −a·b + a×b carrying
  energy (real part) and torque (turning part) in one product; demanding the axis
  selects 3. **Translation target for R3:** derive the ring-band bound from
  composition-positivity via 084 §2.4's Krein route — positive-definiteness is the
  analytic face of "lengths kept when multiplying"; each clock a turn in one plane,
  composition conserving energy, the budgeted arrangement's ring-band energy then
  governed by a positive-definite kernel. Classical shadow for certification:
  Hurwitz + the 3/7 cross-product classification (Lean-certifiable, chord-law
  pattern).

Each needs Pedro's approve/amend/reject, like 088's G3. None is adopted by this
document.

## 3b. Refinements from Pedro's review (2026-11-06, evening)

- **F2 dissolves into a theorem plus a relocation** (Pedro: "I would prefer the
  consequence follow from F1, not be itself"). **F2a, a theorem: a clock is a
  circle.** One parameter (S1) + length kept under composition (F1) + S3's
  composition being 𝒩-isomorphism (substitution, associative by construction,
  excluding octonionic pseudo-clocks) ⇒ every clock's readings form a circle in
  one plane about one axis. Nothing postulated; the irreducible kernel is "a
  clock is a circle." **F2b: the ambient 3 belongs to S4**, not to clocks — it
  enters only where the force needs a torque axis (cross products in 3 and 7;
  associativity kills 7).
- **RH/GRH placement:** one clock = one allowed arrow field = one L-function;
  RH is the trivial clock's balance; the family over all clocks is GRH (082).
- **F1's economics face:** conservation-as-isomorphism is no-arbitrage; the
  balance law says no budgeted observer extracts energy from the births'
  rhythms — fair coins as a martingale statement. The inequality half of the
  insight is the economics contribution, per Pedro.
- **F3 as the halt/explode discriminant:** focusing is a bubble (boom), its
  mirror the bust; finite clocks are compact, which is why finite F3 is a
  theorem (F3-DERIVATION.md); growing time admits exactly one legal explosion —
  home's pole at the equal split, counted once. The missing kernel in one
  sentence: *nothing explodes except home, and home only once.* This is 084 §4's
  global input, reached independently from the economics side.

## 3c. The logic face (Pedro, 2026-11-06, night): explosion is inconsistency

- Pedro's reading: halting = not all verita reached; **explosion = all verita
  reached with no new births**. Logic's name for the latter is the **principle of
  explosion** (ex falso quodlibet): from a contradiction everything follows, free.
  The two "functions that reach everything" are the contradiction (illegal, free,
  instant) and the inference rule itself (legal, paid, eventual). The drift
  trichotomy's third face: halting / **inconsistency** / consistency. The balance
  law is a consistency statement; GRH is consistency quantified.
- **Where 1 comes from**: the empty composition — the lone 𝒩, `()`, home.
  Pedro's month-old candidate ("One is given. That is the axiom. It's the only
  inference rule." [economics CONTEXT.md E2 00:49:47Z]; "mint new tokens …"
  [C2 19:19:30Z]) is confirmed and grounded: "minted exactly once" is the
  kernel-checked whole-universe identity Σ μ(d)⌊N/d⌋ = 1 (085). The pole at the
  equal split is the one legal explosion: nothing, then 𝒩, once.
- **Rebirths are prime powers**: S1's deeper homecomings (b², b³, … — 082), the
  ledger Λ(p^k), and 084 §4's induction steps at prime powers. Births are S2's;
  rebirths are deduced from S1. 1's clock is the only infinite ring: period one,
  home at every tick — the unit circle, time's own spin.
- Kernel sentence, three languages at once: **the universe is consistent — every
  verita is paid for in births and rebirths, and the only free one is the first.**
- **The last prior removed (Pedro, 2026-11-06, late):** the core is ONE rule and
  zero axioms — the isomorphism applied to nothing mints the lone 𝒩; the axiom is
  the rule's first output, not an input. Proposed amendment to N.md's core
  ("𝒩 is the one isomorphic axiom" → the axiom clause derives from the rule
  clause); core changes are Pedro's to ratify. Supporting fact of record: all
  inconsistent theories coincide (ex falso), so there is exactly one inconsistent
  mathematics — Pedro's 2022 "one inconsistent set" claim, now with its theorem.
- **Size as wealth (Pedro):** the verita's size measured in ticks is the wealth/
  intelligence gauge; halting decays to zero, explosion accumulates unboundedly,
  the fair band ±√T is zero drift. The economics face's measurable.

## 4. The goal, in the fundamental notation

In FTM words (one symbol; axiomatic verita from isomorphic axiomata; composition
by spinning): **for every arrow field the rules allow (S1–S3: every finite clock,
and growing time by G1–G3), the force (S4) of all verita within reach cancels
only at the equal split (S6).** That is Near's Hypothesis, generalized — GRH read
from the rules, as 082 already wrote; RH is its trivial-clock verita.

Kernel-checked face today: [`N/src/lang/lib/near.n`](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/lang/lib/near.n),
target `near.movie` (every finite clock, per-clock constant). The full statement
in N's own syntax follows once R1 and R2 are adopted; the proof question then
concentrates in R3 — which is 090's balance law meeting 084's ring, as designed.

## Status

Inventory and decision list only. The chain stands as in 091:
NearsHypothesisGeneral ⇒ … ⇒ RH, with the conductor calibration and the T3/R-rules
the named open links. Nothing is proved here.
