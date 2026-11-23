# 093 — The Fundamental Theorem of Mathematics, final form (draft for Pedro)

## Current diagnostics: within-block energy and between-block alignment (2026-11-09)

The former `FirstSaving` / `FeedbackDescent` list was not a set of separate
diagnostics. It has been removed. `FeedbackBound`, `WalkLaw` and `CrossStep` are
RH-equivalent reformulations, kept as reductions rather than advertised as easier
conjectures. The original open `gap` in `RH.lean` is preserved.

### State the two targets in N first

Read the **same** birth-generated run, without changing its spin rule. At tick n,
let s_n be the arrow (+1, 0, or -1) and F_n its accumulated force, with F_0 = 0.
At reach N, fix H = max(1, floor(sqrt(N))). Divide ticks 1 through N into consecutive
blocks of H ticks, truncating the final block. Let B_j be the sum of arrows in
block j. The blocks are chosen from N alone, before looking at their arrows.

| Separate conjecture | Exact target, for every epsilon > 0 and all N >= 1 | What it tests |
| --- | --- | --- |
| **C1: `BlockEnergyBound`** | E_N := sum_j B_j^2 <= C_epsilon N^(1+2 epsilon) | Do arrows cancel within blocks, on average? |
| **C2: `BlockAlignmentBound`** | X_N := sum_(i<j) B_i B_j <= D_epsilon N^(1+2 epsilon) | Do the surviving block forces reinforce each other too much? |

Constants are independent of N. Each target is stated directly about the run;
**neither has the other conjecture as a premise.** X_N is signed. Replacing it by
its absolute value or the sum of positive pair terms would be another, stronger
target. These are proposed estimates, not new rules or axioms.

**First research focus: C2, collective alignment.** It is the term that length
conservation and a scalar count of energy leave uncontrolled. Test C1 alongside
it to distinguish excessive local energy from excessive alignment. This is a
research choice, not a claim that C2 is already known to be easier than RH.

### The native derivation and the exact dependency graph

Only grouping arrows and the force update are used:

1. B_j = F_(end j) - F_(start j), by summing F_(n+1) = F_n + s_(n+1).
2. Squaring that update over one block gives
   F_(end j)^2 - F_(start j)^2 = B_j^2 + 2 F_(start j) B_j.
3. Sum over the blocks. Since F_(start j) = sum_(i<j) B_i, this gives exactly
   **F_N^2 = E_N + 2 X_N**.
4. If both targets hold, F_N^2 <= (C_epsilon + 2 D_epsilon) N^(1+2 epsilon).
   Taking the square root yields Littlewood's RH bound.

Thus **C1 AND C2 => RH**. Also **RH => C2**, because E_N >= 0 and X_N <= F_N^2/2.
These implications are cross-checked in `Diagnostics.lean` and `RH.lean`.
No implication C1 => C2 or C2 => C1 is established here for N's run. Mathematical
logical independence is **not** claimed. In particular, assuming C1 makes C2
equivalent to the remaining RH obligation. This is a decomposition of the work,
not two new names for RH or a proof that the work is easier.

C1 is an additional proposed estimate; no RH => C1 proof is supplied. Failure of
C1 would reject this sufficient route, not RH. The short-interval cancellation
heuristic has classical precedent in [Ng's paper](https://www.cs.uleth.ca/~nathanng/RESEARCH/mobiusshort.pdf);
that conditional heuristic is not a proof of this particular block estimate.

The distinctions can be checked algebraically. At N = r^4, there are r^2 blocks
of r^2 arrows:

- Give each block net force r. Then E_N = N, but X_N = (r^6 - r^4)/2: small
  internal energy does not by itself prevent collective reinforcement.
- Give alternate blocks net force +r^2 and -r^2 (r even). Then F_N = 0,
  E_N = r^6, and X_N = -r^6/2: no positive reinforcement does not by itself bound
  internal energy.

These are control sequences, **not N's birth-generated run**, and demonstrate
separate failure modes at finite reaches, not logical independence of arithmetic
conjectures. `diagnostic_scan.py` checks the controls and reads the actual run.

### What physics contributes, and what it does not yet supply

The current Bend `N/src/kernel/N.bend` computes `Spin.at(t)` from birth/divisibility
history. `Run.next` adds that spin to `Run.force`; the accumulated force does not
change later spins. `Balls.sign` also discards the direction field. Thus the
quantity called force is currently an accumulated reading, not a coupled
particle evolution. The prime history couples the readings arithmetically;
it is not a rule making the accumulated force act back on the next arrow.

The physics repository's `ToE/src/force/README.md` already identifies the same
boundary: F1 conservation is established per finite clock; F3 no focusing in
growing time and R1-R3 remain open. `Force.lean` proves cancellation for an odd
pull on a mirror-closed set and the resting-phase condition |D| <= 2K. Neither
proves a growing-time estimate for the arithmetic run. The physics model even
permits phase locking, so interaction can produce reinforcement too.

Every enlarged frame is still a finite set. The issue is **not** an inability
to apply conservation to the next finite frame. It is the difference between
energy summed over components and the square of their coherent sum, with the
required dependence on the frame size. For example, finite Parseval can bound
all Fourier energy while allowing it to concentrate entirely in one frequency.

Conservation alone is insufficient: m unit arrows may all point in the same
direction. Their summed squared lengths are m, but their sum has squared length
m^2. Reciprocal forces or conserved norms must therefore be accompanied by a
bound on alignment or on the observation that reads out the total force. In the
block decomposition this is precisely why C1 and C2 are different questions.

**The shared-rule requirement:** any proposed interacting state X, update T and
arithmetic reading pi must establish

    pi(T(X)) = Next_N(pi(X))

on reachable states, as well as a quantitative bound relevant to E_N or X_N.
This compatibility identity is a specification to prove once the interacting
update is defined; it is not an extra, undefined conjecture in the list.
Changing the arrows merely to damp the force would not retain the established
Möbius/RH interpretation. One N for physics and mathematics is compatible with
different readings of its states; the link must be derived and checked.

### Cross-discipline check (2026-11-09)

The same core rule should have explicit, checked readings in each discipline;
using the same names for quantities is not such a check. The native loader was
run on the current local FTN, GRH, ToE and FTE modules and on `energy`:

- FTN, ToE and FTE each replay the same 57 inherited theorems. ToE and FTE also
  carry 21 trusted imported facts. FTE adds no own formal theorem or target yet.
- GRH replays 135 theorems and retains four open inherited targets.
- `energy` replays 219 theorems, including the finite `energy.parseval`,
  `energy.cross` and `energy.frame`. Successful loading does not prove open
  targets, discharge trusted imports, or identify economic observables.
- The physics `force_integral.py` check reproduces both mirror cancellation and
  phase locking: at its r = 1, the average projection is +0.992; at r = 2.2 it is
  about -0.001. Its assumed coupling permits reinforcement as well as cancellation.
- The FTE frozen-data postdiction suite reports 0 MATCH, 11 PARTIAL, 5 MISMATCH
  across 16 rows. In particular, its predictions that larger ledgers grow slower
  fail for mature firms and the top wealth group. This tests the proposed economic
  reading; it does not refute the arithmetic birth rule or prove RH.

The useful constraint across disciplines is therefore to explain **which
reachable states align, and which do not**, rather than postulate universal
damping. The physics page's F1/F3 status cites the mathematics record; it is not
an independent derivation of the missing arithmetic estimate. The economics
statement explicitly leaves the positive-resource/Weil-form identification open.

Even a conserved signed form with a positive initial value does not suffice:
the finite matrix T = [[5/4, 3/4], [3/4, 5/4]] preserves x^2 - y^2 exactly, yet
has eigenvalues 2 and 1/2. Starting at (1,0), that conserved value stays 1 while
x grows. A resource argument must establish positivity and control of the
specific observed force, not merely a conserved expression.

### Verification status

The targets are open. The finite scan checked the tick ledger through 1,000,000
and the block ledger at 13,674 prefixes (every prefix through 10,000, then a
sample including every change of block width). At N = 1,000,000 it reads
F_N = 212, E_N = 618,224, X_N = -286,640. The stronger guess X_N <= 0 fails
already at N = 5, where E_N = 2 and X_N = 1. N's Bend reader accepted all 128
emitted prefix-force records. These are observations, not proofs of C1 or C2.

The grouping and squaring derivation above is a native
arithmetic argument; its generalization is not yet an N-kernel theorem. The
canonical Bend reader currently accepts concrete runs, not these universal
bounds. `Diagnostics.lean` provides an optional algebraic cross-check.
`diagnostic_scan.py` reports finite observations, never an asymptotic proof;
its small run records are replayable by the Bend reader. No physics source or
core rule is changed, and no new assumption is added to the downstream module.

**Context.** Pedro, 2026-11-06, night: write it mathematically, with the only
assumption being the inference rule itself, and see if it works out. This is that
draft, assembled from the day's record (089–092) and the kernel-checked base. It
replaces FTM.md's gear-notation sketch once Pedro ratifies; core changes are his.
**Naming note:** Near finishes the chase L began — all the way to the end.

## The statement

**Assumption — all of it.** One rule: **𝒩 isomorphs** — a placement may stand
wherever its pattern stands (substitution; `N/src/lang/kernel.py` is this rule and
nothing else). Zero axioms: there is no starting symbol.

**Theorem 1 (the mint).** Applied to nothing, the rule yields the lone placement
`()` — the unique verita requiring no premise. There was nothing, then 𝒩, once.
*Status: immediate from the rule's form; the kernel's base case.*

**Theorem 2 (generation).** Iterating the rule — the tick — draws every placement:
flowers are the counting numbers (tick n draws the numeral n; merging flowers is
multiplication), and the placements at which nothing comes home are exactly the
primes, with their rebirths at every depth.
*Status: kernel-checked — [Minted.lean](Minted.lean) (`all_verita_minted`, `minted_iff`: the mint and births alone reach every verita — the enumeration face, fresh 2026-11-06), 078 (births are the primes), 080 (`value_matula`,
`birthLine_birth`, `generated_injective`, fixed and green 2026-11-06), the movie's
counting and multiplication checks (`play`, every frame checked).*

**Theorem 3 (the one illegal totality).** All extensions that derive every verita
without new births coincide: **there is exactly one inconsistent mathematics**, the
trivial one (ex falso). Consistent mathematics are the many.
*Status: classical; transcription into N1 routine. (Pedro's 2022 claim, with its
theorem.)*

**Theorem 4 (conservation; clocks are circles).** Composition keeps size (F1 —
lengths kept, no arbitrage, Noether charge of the tick), and each clock's readings
form one circle in one plane (F2a, derived from S1 + F1 + S3's associativity — the
rule's substitution is associative by construction).
*Status: F1 kernel-checked per finite clock (`parseval.n`, `signal.n`,
`energy.n`); F2a derivation recorded in 092; growing-time form needs R1/R2.*

**The Hypothesis (Near's — the one open clause).** The only free verita is the
first: at every clock the births' arrows balance to fair odds — nothing explodes
except home, and home only once. Equivalently, through the 091 chain:
**the generalized Riemann hypothesis.**
*Status: OPEN. Stated in Lean (`NearsHypothesisGeneral`), in N1's own syntax
(`near.movie`), and in classical notation (090); carries GRH's full weight by
construction.*

## Does it work out? The honest verdict

- The assumption is genuinely one rule; the kernel that runs the whole repository
  is an implementation of it and nothing else.
- Theorems 1–2: work out, machine-checked at the base.
- Theorem 3: works out, classical.
- Theorem 4: works out per finite clock (checked); its growing-time completion is
  the named T3/R-rule work, routine in shape.
- The Hypothesis: is the open content, by construction — the theorem's final
  clause names its one unknown instead of hiding it. The FTM is **well-posed**: a
  definition that earns four theorems and points at exactly one question.

**Gödel guardrail.** Theorem 2 is about generation of placements and their
arithmetic reading, not semantic completeness of all mathematics; "some truths
need more births" (NEAR-HYPOTHESIS.md) remains the recorded position, and the
prime-category conjecture (all formal languages as representations of the primes
plus one) stays labeled a conjecture in the economics context notes.

## The Euler bridge and the N1 model (for the symbolic AI)

Pedro, 2026-11-06, night: the Σ = Π bridge (`verita_are_births_composed`,
[FundamentalTheoremOfN.lean](FundamentalTheoremOfN.lean)) is marked **important
for the symbolic AI** — the N1 learning model (the loop that walks set.mm from
nothing, learning only from its own kernel-checked proofs). Why: the bridge is
the canonical case of one object with two encodings — additive (enumerate, read
the series) and multiplicative (factor, compose births) — whose *translation*
is the skill, not either encoding alone. Learning to move an expression between
encodings, rather than just factorizing given input, is the difference between
symbol-pushing and algebra. The curriculum keystone triple, all kernel-checked:
the movie's merge (multiplicative face), the rolls/mint (additive face), and
Parseval/Euler (the translation theorems). The regime beyond both encodings —
the strip, where only laws carry the expression — is the reasoning target.

**Naming, for the record:** the mathematics is **N**; the "1" in N1 was appended
by iteration speed, and earned.

**The movie's motion (Run.lean), from the physics record.** Each ball carries its spin with its
local arrow (+1 away, −1 home once, 0 home deep); ball 1, the 1 the spin's product starts from,
always carries +1. Birth directions are a convention: ball 1 along red, each birth green × the
previous. Then the spin force (N/research/physics/theory MODEL.md §3, THEORY.md O4, force/ F2a–F2b): a spin
is a unit vector and momentum, so a ball rolls along it; the force on a spin is every other spin
with its sign; it turns the spin about the force's direction at the ball's clock rate 2π/p (the
total turn is the phase) and does not drag the ball; no force, or a force along the spin, rolls
straight. Applied per tick. *Status: the birth directions are Lean-checked in Run.lean
(dirOfIndex_laws: unit, at right angles to green, consecutive births at right angles and
right-handed, every second birth reversed; dir_one), standard axioms only; the motion is Float
numerics run by Lean (Run.lean motion), and the arithmetic (home, spin, walk) does not depend on it.
The per-tick update and the unweighted sum over all spins are this page's reading of the physics
record, not yet ratified, and they break the rule: the laps do not close (by tick 60, 78 of the 79
homecomings due are missed; ball 2 is 0.92 from home at tick 6). So TwoClocks.html does not draw
Run.lean motion: each ball rolls its own lap, circumference p through the origin in its birth
direction's plane, home at every multiple of p.*

**Status: draft for ratification.**
