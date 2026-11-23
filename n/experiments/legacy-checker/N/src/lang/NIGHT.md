# Overnight goal (Claude, 2026-11-05, until 11:00 America/Chicago = 17:00 UTC)

Pedro: build N1 for real, then use it to understand RH and GRH and try to prove them.

## Hard rules

- **N1 is its own language.** `.n` files, its own syntax, checked by N1's own kernel
  (`src/lang/`). Never write N1 proofs as Lean. Lean and Mathlib material may be *imported* as N1
  packages: their statements serialized into N1, with provenance, counted as named imported facts
  rather than N1-checked proofs.
- **N's core never changes:** 𝒩 and its placement. The rules of space are the spin force,
  S1–S6 (GRH/src/iterations/082). Logic and the library are modules built on them.
- **No random search, no numerics as evidence.** Search is over structures: which ideas, objects and
  rules must be representable, and which step lacks an analogue.
- **Honest status always.**
- **Commit and push to main** after every unit of work. Log progress below.

## Design (v1)

- **The kernel** (`kernel.py`, small, trusted).
  - **Terms are placements:** finite rooted unordered trees with multiplicity, plus metavariables.
  - **A rule** is (hypotheses, conclusion), patterns over placements.
  - **A proof** is a list of steps. Each step names a rule or an earlier theorem, gives an explicit
    substitution, and cites the earlier steps that match its hypotheses.
  - **Checking** is substitute, put in canonical unordered form, compare. This is Metamath's
    discipline (substitution is the only inference: 𝒩 isomorphs) on placements instead of strings.
  - **S1–S2 also run:** a tick is a rule application, so running the birth rule is a derivation.
- **Serializations** (`serial.py`). The same placement printed as bracket text, as the labelled
  notation, as the tick number (Matula), and as an optional Lean export (a cross-check only).
  Labels, such as `imp` or `merge`, are notation that unfolds to fixed placements: names are 𝒩
  placed.
- **Modules** (`lib/*.n`):
  - logic (propositional and quantifier rules, as rules over placements);
  - placement;
  - time (S1, S2, induction along the tick line);
  - space (S3, arrows);
  - force (S4, S5);
  - mirror (S6);
  - arithmetic from births (merge = multiply, tick = +1);
  - arrows and characters.
- **The CLI** (`n1.py`): `check FILE`, `show`, `serialize`, `search` (untrusted, emits
  kernel-checkable proofs), `import` (from the registry packages, as named facts).

## Tasks (in order; tick when done)

- [x] **K1.** Kernel, parser, serializations, CLI; tests; a first module that checks.
- [x] **K2.** Logic module, plus placement rules (067's refl, swap, inside, symm, trans, wrap,
  merge) as rules.
- [x] **K3.** Time module: S1, S2, induction on ticks. Births are the primes, and birth flowers are
  the Matula–Göbel flowers, as checked theorems. (Runs to tick 30 are checked; the universal birth
  certificate in N1 is still open, done in Lean by 078 as material.)
- [x] **K4.** Arrows: μ is structural (a repeated petal gives 0, otherwise the parity of the petals).
  Prove Σ_{d|n} μ(d) = [n = ()] natively, by petal cancellation.
- [x] **K5.** Imports: serialize the key Mathlib statements into N1 as named facts with provenance:
  ζ, the functional equation, nonvanishing on Re s = 1, `RiemannHypothesis`, Dirichlet L-functions.
  (Done for ζ; Dirichlet L-functions next time a package is built.)
- [x] **K6.** Any theory in mathematics: Metamath's set.mm translated into N1 with its proofs, and
  every step checked by N1's kernel (disjoint-variable conditions added to the kernel). Done for all
  of set.mm: 48,188 theorems from ZFC, with 0 failures (087).
- [x] **R1.** RH and GRH as N1 statements in the force library (082). (RH in Littlewood's
  births form, `lib/rh.n`; GRH's twisted arrows next.)
- [x] **R2.** The function-field twin. The birth rule over F_q[t] balances exactly: M(n) = 0 for
  n ≥ 2. Prove it in N1, and name what the integers have extra: the place at infinity, which is
  space.
- [x] **R3.** RH criteria as N1 structures, each with the rule it lives in (map: 083 §2):
  - Nyman–Beurling / Báez-Duarte: clock positions {x/k}, which is S1;
  - Weil positivity: force energy, S4;
  - Li's criterion;
  - de Bruijn–Newman (heat flow in growing time);
  - Hilbert–Pólya / Berry–Keating (xp is the growing-time generator);
  - Connes (time ring × space).
- [x] **R4.** Map the Weil/Bombieri–Stepanov proof of RH for curves step by step into N1 (the
  Frobenius is the tick; positivity is force energy). Find the step with no integer analogue. That
  step is the target. (083 §1: C × C with Hodge index, and a global Frobenius.)
- [x] **R5.** Search in N1, and the target in one vocabulary (087). Done as far as it goes:
  - **Search** over the whole library and the rules (`tactics/mm_search.py`): backward chaining by
    matching, and closed theorems lifted into a context by syl, syl2anc, syl3anc or a1i. The kernel
    checks what it finds.
  - **The ladder** in set.mm's vocabulary: `mm.whole.universe`, `mm.clock.positions` and
    `mm.twisted.whole.universe` are kernel-checked, and RH's clock form is a target.
  - **Not done:** the attack on Target 1 itself. 084 shows the first step is tight, so search
    cannot replace the missing identity.
- [ ] **R6.** Target 1 by structure: an exact identity for the first birth (084's inequality (R)),
  then the template for every birth. Open.
  - Its edge (s = 1) is done in N1's own rules (`lib/edge.n`). Every flower, under any real
    turning, has a majority of pos in its turned divisor arrows, and at a square one more.
  - The strip is open.

## Summary for Pedro (overnight, 2026-11-05)

**N1 is its own prover, and it now checks real mathematics.** Proofs are N1 proofs, checked by
N1's kernel (`src/lang/kernel.py`, about 560 lines of Python). The only inference is substitution on
placements, and no other prover is called. A second kernel, written independently in Swift
(`src/lang/swift`), re-checks the export of every theorem. To try it, start with
`src/lang/PLAY.md`.

**What N1 holds tonight:**

- **All of Metamath's set.mm, checked by N1's kernel:** 48,188 theorems from the axioms of ZFC,
  3.9 million steps, 0 failures, about 3 minutes (`GRH/src/iterations/087`, receipt in `src/lang/mm/`).
  - Metamath's only inference is substitution too, so each proof becomes an N1 proof step for
    step. N1 gained disjoint-variable conditions for this.
  - That is logic, set theory, the reals and complex numbers, analysis, algebra and number theory,
    including the prime number theorem, Dirichlet's theorem, Selberg's formula and Σ μ(n)/n = O(1).
  - It is the "very simple set of axioms and inference rules from which any theory follows", now
    with N1 doing the checking.
- **The native modules** (N1's own rules of space and its own theorems): time (S1, S2), arrows
  (S3), counting, the birth rule's universal facts, the whole-universe identity, the twin's exact
  balance, the twisted balance, and the edge of Target 1 (`lib/edge.n`: every flower, under any
  real turning, has a majority of pos in its turned divisor arrows, and one more at a square).
  190 native theorems in all.
- **Two kernels.** The Swift kernel, written independently, re-checks everything with the same
  verdicts: all 48,188 set.mm theorems (22 s, against 3 minutes in Python) and all 2,139 theorems of
  the text modules. Writing it found gaps in the Python kernel, all fixed with tests (38 pass). The
  serious one: a theorem used as a rule-premise did not carry its disjoint-variable conditions.

**The tools** (untrusted; the kernel checks everything they produce):

- `n1 check / show / run / prove / search / export`;
- `n1 metamath set.mm` (the whole import);
- `n1 mm-prove set.mm '|- ...'`: type a statement and get a kernel-checked proof from the library.
  Re-proving sampled theorems from earlier ones, it gets 167 of 200 propositional theorems and 69
  of 400 across the whole library;
- `extract`: any line inside a checked proof becomes a theorem of its own;
- `mm_mine.py`: 51 lemmas mined from the proofs around PNT and Dirichlet.

**What this gives on RH and GRH:**

- **One ladder, in one vocabulary.** Let C(x) = Σ_{n≤x} μ(n)·{x/n}, the clock positions from 085.
  - The library has `mm.whole.universe` (Σ_{n≤x} μ(n)⌊x/n⌋ = 1: the native whole universe in
    classical form) and `mm.clock.positions` (x·Σ μ(n)/n = C(x) + 1), both taken out of the proof of
    `mudivsum`.
  - **C(x) = O(x):** proved (`mm.clock.bound`, mined).
  - **C(x) = o(x):** equivalent to the prime number theorem. PNT is proved and the equivalence is
    classical, but it is not derived in N1 yet (target `mm.pnt.clock`). No theorem in set.mm takes
    a limit of a μ sum.
  - **C(x) = O(x^(½+ε)):** this is RH (target `mm.rh.clock`). It is also stated in ζ form and in
    Mertens' form, next to ζ(1 + it) ≠ 0 (provable, not in set.mm). There are seven targets in
    `lib/mm_rh.n`.
  - **The same ladder for the births** (Λ in place of μ), from the proof of Mertens' theorem:
    - x·Σ Λ(n)/n − log ⌊x⌋! = Σ Λ(n){x/n} ≤ ψ(x), both proved;
    - given PNT, the sum is (1 − γ)x + o(x);
    - RH says it is (1 − γ)x + O(x^(½+ε)) (target `mm.rh.clock.lambda`).
  - **In one sentence:** every tick's clock positions add up to (1 − γ)x + O(√x) (Dirichlet). RH
    says the births' clock positions follow them to within the equal split.
- **GRH:**
  - the same ladder for characters starts proved: Σ χ(n)μ(n)/n = O(1);
  - the twisted whole-universe identity holds for every character (the slice needed 6 of 12
    hypotheses);
  - GRH is stated in twisted Mertens form.
- **Positivity at the edge.** Dirichlet's L(1,χ) ≠ 0 rests on one positivity: [n is a square] ≤
  (1∗χ)(n). In N1 terms it is a turned count of divisors, taken birth by birth: each birth's factor
  1 + χ(p) + … + χ(p)^k is never negative, and is at least 1 when the birth appears an even number
  of times. That is Target 1 (083) at s = 1, where it is proved.
  - It is now proved in N1's own rules as well (`lib/edge.n`, 131 theorems checked by both
    kernels): composing turned arrows by S3 keeps a majority of pos, and so do unturned and flipped
    births.
  - **Every flower:** `edge.flower` gives Σ_{d|n} χ(d) ≥ 0 for every flower written by its births,
    under any real turning. `edge.square.flower` gives ≥ 1 when every flipped birth has an even
    exponent.
  - Classically this is (a − b)(c − d) ≥ 0 together with multiplicativity.
- **084, Target 1's first step past s = 1** (the birth 2): written exactly. It is tight, with
  smallest eigenvalue about 6·10⁻⁸, so it needs an exact identity, and it is not proved. Its √2
  range is Yoshida's (1992); the attribution in 083 is now fixed.


**What to try next:**

1. **The middle rung in N1:** M(x) = o(x) from ψ(x) ~ x, then C(x) ≤ x/K + o_K(x) by the clock
   blocks. This would be new to set.mm, and it puts every rung but the top inside one checked
   library (087, Next).
2. **Target 1 from the edge into the strip:** start from the turned-count positivity at s = 1
   (each birth's factor ≥ 0, the squares as margin). Then take Yoshida's range, then 084's
   inequality (R).
3. **Search:** make unification of open variables pay off (it is implemented, but at 1 s per
   theorem it costs more than it finds), add equality chaining, then point the search at small
   statements under the top rung.

## Log

- **11:04 UTC. K1, K2 done.**
  - **The kernel:** `src/lang/kernel.py`. Placements are unordered trees with marked leaves,
    variables are term, spread and context, holes use de Bruijn indices, the binder is `all`, and
    rules can require eigenvariables. The only inference is substitution.
  - **The language:** `syntax.py`, its own syntax.
  - **Serializations:** `serial.py`, labels, brackets and numerals read through the birth rule.
  - **The CLI:** `n1.py`.
  - **Modules.** `logic` has mp, Łukasiewicz ax1–3 and ∀ intro/elim, with theorems id and syl.
    `placement` has eq.refl and Leibniz eq.subst (with contexts) and petal induction, with theorems
    eq.symm, eq.trans and merge.comm.
  - **Tests.** 13, including rejecting a generalization over a variable the statement mentions.
  - **Fixed along the way:** the first role encoding (nested wraps) was not one-to-one; f((y), b)
    and f((b), y) collided. Replaced by role marks #i.

- **11:15 UTC. K3, K4 done.**
  - **Time** (`lib/time.n`). S1 and S2 as rules: each born center is a clock, an odometer of its own
    clicks, and every tick advances all clocks at once. A carry is a homecoming, more carries come
    home deeper, and where nothing comes home a center is born drawing the flower of the birth count.
  - **The tick runs** (`tactics/ticks.py`, untrusted). They emit the derivations, and the kernel checks
    ticks 2, 3, 4, 12 and 30 (645 steps in 0.35 s). Each drawn flower equals the numeral, resting
    only on S1, S2 and builtin.distinct.
  - **Two kernel additions.** Merge-splice `T*` (merging is N's own act). Rule-premises
    `[H |- C]`, discharged by checked theorems (with extra lines). Induction and case analysis use
    derived rules, so no deduction theorem is needed.
  - **A soundness fix** (found while writing K4). Defined functions were encoded as placements,
    so a definition like dsg(()) = (pos) together with builtin.distinct would have proved a
    contradiction. N1 now has **marks**, free constructors whose placement is their identity, and
    **functions** (`function ...`), opaque terms fixed only by their equations; `distinct` refuses
    them. There is a test for it.
  - **Arrows** (`lib/arrows.n`). The universal theorem `tick.balance`: for every placement Z,
    Z = () or the arrows of Z's divisors are balanced. That is Σ_{d|n} μ(d) = [n = 1]. It is proved by
    petal induction, with cases for a new birth (divisors double, and the new half is flipped, S3) and
    a repeated birth (it comes home twice deep: no new arrow, S1). It rests on S1, S3, placement,
    logic and library definitions. 23 theorems checked; 16 tests pass.

- **11:18 UTC. R1.** `lib/rh.n`.
  - **The arrow of a flower,** μ, is structural (S3, S1).
  - **arrowsto(T)** merges the arrows of every tick up to T along the drawn flowers (S1, S2).
  - **RH in N1, Littlewood's form:** for every k there is C with excess(arrowsto(N))^(2k) ≤ C·N^(k+1).
    The arithmetic used only to state it (plus, times, pow, le, excess) is imported from Lean's
    Nat/Int, hand-serialized.
  - **A structural reading** (to develop in R3/R4). Summing tick.balance over the ticks gives
    Σ_d μ(d)⌊N/d⌋ = 1 exactly, where the weight ⌊N/d⌋ is clock d's homecomings. Hence
    N·Σ_{d≤N} μ(d)/d = 1 + Σ_{d≤N} μ(d){N/d}, where {N/d} is clock d's position at tick N. So
    RH ⇔ the arrow-weighted clock positions stay within √N. Over F_q[t] the clocks are aligned with
    the degree, every position is 0, and the balance is exact. Over the integers, size is the real
    ruler (space), which is not aligned with time's clocks. That misalignment is the whole wobble.

- **11:23 UTC. Proof search** (`tactics/search.py`, untrusted).
  - **How it works.** Backward chaining over the rules: one-sided matching on unordered placements
    with spread variables, missing variables filled from known lines, and equation rewriting by
    Leibniz in both directions (with eq.symm). Defined-function subterms are tried first, and there is
    a time budget.
  - **What it found.** Proofs of library lemmas, for example the again-case of tick.balance:
    dsg.again, eq.symm, eq.subst. Every proof found is re-checked by the kernel.
  - **CLI:** `python3 -B tactics/search.py MODULE GOAL --hyp H`.

- **11:25 UTC. K5 (importer)** (`tactics/import_lean.py`, untrusted translation).
  - **What it reads:** an N1 package from `n import lean`: the terms table, the manifest and the
    receipt.
  - **What it writes:** `lib/<module>.n`, with one `import`-layer rule per root declaration.
  - **The translation.** Lean's vocabulary is kept as marks (`lean_...`). Applications become
    lean.app, and pi and lambda become lean.pi(T, all(B)). Lean's bound variables are de Bruijn
    indices, so bvar k is N1's hole _k.
  - **First run:** our Time.lean package becomes `lib/import_time.n` (8 statements; the package
    digest and its "all checks passed" receipt are in the header). The N1 kernel accepts the module.
  - **Imported facts** are named and never counted as N1-checked.
  - **Running now:** the 081 package with Mathlib's ζ statements (RiemannHypothesis, the functional
    equation, nonvanishing on Re s ≥ 1, the Euler product).

- **11:37 UTC. K5 done for ζ.**
  - **The package.** 081's Lean file with Mathlib's ζ statements was built, imported and checked by the
    `n` pipeline: 10 minutes to build, all 21 checks passed, standard axioms.
  - **The translation.** `lib/import_zeta.n` holds 9 statements as import facts:
    - Mathlib's `RiemannHypothesis` and its definition body;
    - `riemannZeta_one_sub` (the mirror);
    - `riemannZeta_ne_zero_of_one_le_re`;
    - `riemannZeta_eulerProduct`;
    - 081's prime_clocks_independent, doubling_positivity, no_lock_from_one,
      rh_iff_no_lock_above_half and coupling_energy_finite_iff.
  - **Request file:** `src/lang/requests/rh-locking.json`.

- **11:39 UTC. R3, R4 as a map** (`GRH/src/iterations/083-structure-map`, by a subagent; indexed in
  `GRH/src/README.md` with 081 and 082).
  - **The steps with no integer analogue.** Weil's surface C × C with the Hodge index theorem;
    Stepanov's f^q(P) = f(P) at every point; and their common root, a global Frobenius (one operator
    that is both the tick on points and the unit step of growing time).
  - **The F_q[t] twin balances exactly** (M(n) = 0 for n ≥ 2) because its ruler is ultrametric.
  - **The integers' extra is the archimedean ruler.** It gives the exact identity
    x·Σ_{d≤x} μ(d)/d = 1 + Σ_{d≤x} μ(d){x/d}, so RH ⇔ the clock-position sum is O(x^(½+ε)).
  - **The ranked targets:**
    1. positivity across one birth (semilocal Weil, induction on the reach L; L ≤ √2 is proven;
       each birth step is open; the sub-hole is counting home once);
    2. one operator for both drawings (Connes' positive version);
    3. the pair floor, Q(N) = N·m(U)² − Σ μ(a)μ(b){N/(ab)}: the twin's square minus the pairing of
       clock positions (an indefinite kernel, which is the parity barrier).
  - **R2 is open in N1.** The twin's proof needs counting (q^n per shell), which waits on N1's
    arithmetic.

- **11:42 UTC. Counting library and imports.**
  - **Counting** (`lib/nat.n`). Ticks are the numbers, and plus and times are defined by the tick.
    Induction along the ticks has tick(T) available in the step.
  - **The tactics** (`tactics/normalize.py`, `tactics/natgen.py`): an equational normalizer that
    rewrites innermost and uses conditional lemmas, plus a lemma generator.
  - **The laws** (`lib/nat_thm.n`): plus.assoc, plus.one.left, plus.next.left, plus.comm and
    times.one.left, each with base, step and main theorem: 15 theorems, all kernel-checked.
  - **More imports:** space, force and hierarchy, so every locked rule of space has an N1 module.
  - **Tests:** 18 pass.
  - **Running:** a subagent writing 084, an attempt at Target 1's first step (Weil positivity past the
    birth 2).

- **11:45 UTC. Inductive definitions and universal birth-rule theorems.**
  - **New in the kernel and language:** contexts with several holes (P[a, b], curried, the last
    argument is _0), and `inductive p by R1, ...` generating `p.induct`. The world checks the closed
    world: every rule concluding p is listed, p occurs only positively, and no later axiom concludes p.
  - **`time.n` declares `inductive st by S1.start, S1.home, S2.birth`.**
  - **The theorems:**
    - `birthrule.never.empty`: every reachable state is at the first tick or draws a flower that is
      not the lone center;
    - `universe.drawn.balance`: every reachable state is at the first tick or draws a flower whose
      divisor arrows balance.
    Both hold for all ticks, resting on S1, S2 and S3.
  - **Tests:** 21 pass.

- **11:46 UTC. The whole universe, natively.** `universe.whole.universe: acc(T, A) |- balanced((A* neg))`.
  - **What it says.** Merge the divisor arrows of every flower the birth rule draws from tick 1 to
    any tick T: exactly one pos is left over, home. Classically, Σ_d μ(d)·⌊N/d⌋ = 1 for every N.
  - **How.** Three generated inductions: `st` (the birth rule's states), `balanced` (with bal.union:
    merging balanced placements stays balanced) and `acc` (the accumulation along reachable states).
    It rests on S1, S2, S3, placement (now with splice.id), logic and library.
  - **What it leaves for RH.** This is the arrows weighted by homecomings (each center d counted
    ⌊N/d⌋ times), balanced exactly. RH asks the flowers' own arrows, each tick counted once
    (`rh.arrowsto`), to balance within √N. The difference is exactly the clock positions {N/d} (083).

- **11:47 UTC. Soundness audit, two fixes.**
  1. **`rh.n` declared ∃ (`ex`) as a mark while defining it by an equation.** With `distinct`,
     that would have been a contradiction. `ex` is now a function, and the world refuses any equation
     axiom between two different constructor terms.
  2. **Marks were leaves that were not placements.** So petal induction (which covers placements) did
     not cover them, while `distinct` compared syntax. Marks now unfold one-to-one to pure placements
     (src/docs/N.md: a mark is 𝒩 placed), every term stands for a placement, and `distinct` compares
     unfoldings.

  All modules still check. 23 tests pass.

- **11:52 UTC. R2 done in N1: `twin.exact`.**
  - **The statement.** The birth rule over F_q[t] balances exactly at every shell past the first
    (M_q(N) = 0 for N ≥ 2).
  - **What it is derived from:**
    - the twin's one extra law, `twin.count`: dv((N)) = q copies of dv(N), merged with sh((N)). That
      is "the multiples of d in shell N are exactly q^(N − deg d)" (an ultrametric ruler);
    - per-position balance, from `tick.balance` by petal induction over the shell's positions;
    - multiset lemmas proved here by induction on `balanced`: `bal.drop` (removing a pos–neg pair) and
      `bal.cancel` (removing a balanced part);
    - copies of a balanced placement stay balanced, by tick induction.
  - **New sound rules:** `ded` (deduction as a theorem-premise), `lem`, `petal.cancel` and
    `in.more`.
  - **What the integers lack.** `twin.count`: their count is ⌊N/d⌋, and the floor's gap is the
    clock positions {N/d}, which is RH's content (083).
  - **Totals:** 51 theorems in the twin's closure; 26 tests pass.

- **12:15 UTC. A correction to this log.** Earlier entries were stamped with estimated times that ran
  ahead of the clock (up to "15:30" for work committed at 11:52). They now carry their commits' real
  times (git log). The loop continues until 17:00 UTC.

- **12:19 UTC. 086 and the twisted balance.**
  - **The note** (`GRH/src/iterations/086-twisted-clocks`). GRH is read as clock readings, from the twisted
    whole-universe identity Σ_{d≤N} μ(d)χ(d)·S_χ(⌊N/d⌋) = 1. The weight is the level-q clock's
    reading of clock d's homecoming count.
  - **In the twin,** counting gives ζ exactly, but a character's L-function only becomes a
    polynomial. Its zeros need Weil's positivity.
  - **The reading:** the integers' ζ behaves like a twisted L-function of the twin; space acts like a
    character. That points at positivity (083 Target 1), with the twin's characters as the model to
    write in N1.
  - **N1** (`lib/twisted.n`): turned arrows, rotation, `tbalanced` declared inductive, and
    `tick.twisted.balance`, derived from tick.balance by induction on `balanced`.
  - **Running:** subagents writing the Swift kernel and 084.

- **12:23 UTC. `n1 prove`** (`tactics/prove.py`). Search, then normalization (definitional equations
  and conditional lemmas), then induction on each variable (tick or petal), with base and step proved
  recursively. It prints kernel-checked `.n` theorems. Unaided, it finds the induction proof of
  2·Z = Z + Z. A subagent is writing an independent kernel in Swift (`src/lang/swift`) that re-checks
  the export of every theorem; 084 is still running.

- **12:24 UTC. RH as a native N1 target.**
  - **Counting gained** order (`le`, inductive), powers and sizes.
  - **The language gained `target`:** a statement whose syntax, marks, functions and holes are
    checked, never added as a rule.
  - **`rh.littlewood`.** For every k there is C such that at every tick N the arrows up to N split into
    a balanced part and a remainder R with size(R)^(2k) ≤ C·N^(k+1). It uses only N1's own vocabulary;
    the earlier imported arithmetic is gone.
  - **Its equivalence with Mathlib's RiemannHypothesis** (`lib/import_zeta.n`) is Littlewood's
    theorem, which is not formalized.

- **12:32 UTC. 084, the first birth (Target 1, first step).** Written by a subagent; not proved.
  - **The step:** Weil positivity for support √2 < L ≤ √3, where only the birth 2 enters, at depth
    1. Written exactly, and in N1's reading (S4 energy at reach L²; the birth seen once; S6 home and
    mirror once).
  - **Where it stops:** space alone is positive only up to L² ≈ 2.27. Past that, the birth must
    help through its sign, on rhythms t ∈ (2.3, 6.8). The step is tight (smallest eigenvalue about
    6·10⁻⁸ against terms of size 1), so a proof needs an exact identity or a certified
    computation.
  - **"Count home once" made precise:** the squarefree birth 1 + 2⁻ˢ has no pole. This leaves one
    exact target (Target M, in 084).
  - **Correction:** the L ≤ √2 range is Yoshida's (1992), not Connes–Consani's. 083 is fixed, and
    the index has an 084 row.
  - **Reported by the agent, not checked:** a 2026 preprint (Zhu) claims a computer proof covering
    this step.

- **12:49 UTC. K6: set.mm in N1 (087).**
  - **The kernel gained disjoint-variable conditions** (`disjoint X Y`, Metamath's `$d`) and
    reads each shared subtree of a proof once, so big proofs check in linear time.
  - **`tactics/import_mm.py`** (`n1 metamath SET.MM`) does the translation:
    - expressions become trees through set.mm's own syntax axioms;
    - `|- e` becomes the line e, and `wff e` becomes `wff(e)`;
    - `$a` becomes a rule (layer metamath), and `$p` becomes a theorem proved step for step;
    - `$d` becomes `disjoint`, and dummy variables are fresh.
  - **Result.** N1's kernel checked all 31,212 theorems of set.mm's main part from its 1,865 axioms,
    definitions and syntax axioms: 2,311,191 steps in about 90 s, with 0 failures. That includes
    `musum` (Σ_{d|n} μ(d) = [n = 1]), `mudivsum`, `dchrmusum`, `selberg`, `pnt`, `dirith`,
    `basel` and `fta`.
  - **The checks hold up.** Mutations of musum's proof were rejected 21 of 21 times. Removing
    musum's disjoint pairs fails at the first step that needs them.
  - **The parser is cross-checked:** every statement has exactly one parse, and every parsed
    statement equals the line its proof derives.
  - **Text.** `lib/mm_logic.n` holds 1,949 theorems as N1 text with full proofs; `n1 check
    mm_logic` re-checks them from the text in about 2 s.
  - **Targets.** `lib/mm_rh.n` states RH (ζ form and Mertens form) and GRH (twisted Mertens) in
    set.mm's vocabulary.
  - **Checks:** 28 tests pass. The receipt is `mm/receipt.json`, at set.mm commit bb40d1b.
  - **Status:** infrastructure plus statements.

- **13:05 UTC. R5: search over the library, and the ladder in one vocabulary.**
  - **Lemmas out of proofs** (`extract`). A line inside a checked proof becomes a theorem of its own:
    the steps it rests on, the hypotheses it cites, and syntax hypotheses for its variables. The kernel
    checks it standalone. Three such theorems:
    - `mm.whole.universe` (Σ_{n≤x} ⌊x/n⌋μ(n) = 1) and `mm.clock.positions` (x·Σ μ(n)/n = Σ {x/n}μ(n)
      + 1), both from `mudivsum`'s proof;
    - `mm.twisted.whole.universe`, from `dchrmusum2`'s proof: it holds for every Dirichlet
      character, using 6 of the source's 12 hypotheses.
  - **The ladder** is now in one vocabulary, for the clock-position sum C(x):
    - `mudivsum` (checked) gives C(x) = O(x);
    - the prime number theorem is equivalent to C(x) = o(x);
    - RH is equivalent to C(x) = O(x^(½+ε)), the new target `mm.rh.clock`.
  - **Search** (`tactics/mm_search.py`): backward chaining by matching, with closed theorems lifted
    into a context by syl, syl2anc, syl3anc or a1i. The kernel checks every proof it finds. Re-proving
    sampled theorems from their hypotheses with only earlier assertions (depth 3, 1 s each), it got
    158 of 200 propositional theorems and 58 of 400 across the whole library.
  - **`--prove`**: type a Metamath statement and get back a kernel-checked N1 proof.
  - **Status:** R5 ticked as far as it goes. The attack on Target 1 itself is R6, which is open.

- **13:15 UTC. A second kernel, the gaps it found, and mining.**
  - **The Swift kernel** (`src/lang/swift`, by a subagent) shares no code with kernel.py. It re-checks
    the export: 2,044 of 2,044 theorems pass with the same verdicts, and its 28 negative tests
    behave as expected. On 59,000 mutated theorems the two kernels agreed except where Swift was
    stricter; Swift never accepted what Python rejected.
  - **It found real gaps in kernel.py,** now closed with regression tests (34 pass):
    - **The serious one:** a rule-premise discharged by a theorem did not carry the theorem's
      disjoint pairs, so `ded` with `mm.ax_5` could prove x = y → ∀x x = y. This came from mixing
      N1's `ded` with set.mm rules in one module, which only became possible tonight.
    - A term variable could take a merge, spread or role mark as its value. That was reachable
      through tactics, though not through .n text.
    - Smaller: a name used as two kinds, context arity depending on order, `distinct` given a list.
  - **Mining** (`tactics/mm_mine.py`): 51 lemmas taken out of the proofs of 32 theorems around
    PNT and Dirichlet, each one stated by no theorem of the library and each checked standalone.
    Among them:
    - `mm.clock.bound`, the ladder's first rung C(x) = O(x);
    - Chebyshev's identity log ⌊x⌋! = Σ Λ(n)⌊x/n⌋, which is the whole universe for Λ;
    - L(1,χ) ≠ 0 for every nonprincipal character, stated as a set being empty.
  - **Status:** infrastructure and mined lemmas.

- **13:24 UTC. Positivity at the edge; the middle rung as a target; stronger search.**
  - **087, positivity at the edge.** Dirichlet's L(1,χ) ≠ 0 uses exactly one positivity:
    [n is a square] ≤ (1∗χ)(n) for real χ (`mm.dchrisum0flb`), checked here from ZFC. In N1 terms the
    divisors pair under the mirror d ↔ n/d, and a square's fixed point is the +1. That is 083's
    Target 1 at s = 1, where it is proved.
  - **GRH ladder:** `mm.dchrmusum` (Σ χμ/n = O(1)) is its first rung.
  - **Target `mm.pnt.clock`:** C(x) = o(x). It is provable, being equivalent to the prime number
    theorem, but not yet derived in N1.
  - **Search** gained inference-form lifting (ax-mp, mp2an, mp3an) and iterative deepening: 64 of
    400 across the whole library (was 58), and 155 of 200 propositional (was 158, within noise).
  - **Running:** a subagent is making the Swift kernel re-check set.mm through a shared-node
    export.

- **13:29 UTC. All of set.mm.** N1's kernel checked the whole database, the users' mathboxes included:
  48,188 theorems and 3,916,454 steps from 3,086 rules, in 168 s, with 0 failures. Every statement
  had exactly one parse. The receipt (`mm/receipt.json`, list in `mm/checked.txt`) now covers
  the whole database; the main part's numbers are kept inside it.

- **13:49 UTC. The births' clock positions, and play.**
  - **From the proof of Mertens' theorem (`vmadivsum`)**, two new kernel-checked theorems:
    `mm.lambda.clock.positions` (x·Σ Λ(n)/n − log ⌊x⌋! = Σ Λ(n){x/n}) and `mm.lambda.clock.bound` (that sum
    is at most ψ(x)).
  - **New target `mm.rh.clock.lambda`:** RH is equivalent to Σ_{n≤x} Λ(n){x/n} = (1 − γ)x + O(x^(½+ε)).
    This is classical, through Σ Λ(n)/n = log x − γ + error and Stirling. Six targets in all.
  - **Play:**
    - `PLAY.md` is one page of things to try;
    - `n1 mm-lines` and `n1 mm-extract` show the lines inside any set.mm proof, and take one out as
      a checked theorem;
    - `mm-prove` keeps a statement cache next to set.mm, so it starts in about 4 s.
  - **Importer tests** on Metamath's demo database (37 tests pass). A fresh clone passes every test
    and module check.
  - **Mirroring:** set.mm proves musum the way N1 proves tick.balance, through N's births with parity
    signs (line s534 of musum's proof).

- **13:59 UTC. Two kernels on all of set.mm; sharper search.**
  - **The Swift kernel** (subagent) re-checks set.mm's translation through a shared-node stream
    (`tactics/export_mm.py`, `n1-export-v2`). It got 31,212 of 31,212 in the main part (13 s) and
    48,188 of 48,188 in the whole database (22 s), with the same verdicts as kernel.py in the same
    order. 17 of 17 tampered streams were rejected.
  - **kernel.py now refuses a context used both bare and with several arguments,** as Swift does.
    Its gap list is now empty.
  - **Axiom count:** set.mm itself has 1,861 `$a` statements in the main part (3,082 in all). The
    earlier figures (1,865 and 3,086) included N1's four helper rules.
  - **Search** now tries the most specific conclusions first, and among general ones the
    foundational theorems first. That reaches 167 of 200 propositional (was 155) and 69 of 400
    across the library (was 64).
    - It now finds the clean form of the births' clock identity, Σ Λ(n){x/n} = x·Σ Λ(n)/n −
      log ⌊x⌋!, from the two extracted lines, in 0.1 s with eqtr4d and sumeq2dv.

- **14:01 UTC. Correction to 087's positivity reading.** Earlier I wrote that the +1 at squares comes
  from the mirror's fixed point. That is wrong: for n = p² with χ(p) = −1 the fixed point p
  contributes −1. The margin comes from multiplicativity, since each birth's factor 1 + χ(p) + … +
  χ(p)^k is ≥ 0, and ≥ 1 when k is even. The mirror's own role is exact cancellation where
  χ(n) = −1. 087 and the summary are fixed. Also added the target `mm.zeta.line1` (ζ(1 + it) ≠ 0:
  provable, not in set.mm).

- **14:25 UTC. Search experiments; readable mined lemmas.**
  - **More time does not help much:** depth 4 at 3 s per theorem gives 71 of 400 across the library,
    against 69 at depth 3 and 1 s. The limit is structural: the search cannot invent an intermediate
    formula that no known line supplies.
  - **Unification for open variables** binds an open hypothesis by unifying it with a library
    conclusion. It is implemented, but it cost more than it found under the 1 s budget (161 vs 167
    propositional, 63 vs 69 library), so it is off by default.
  - **`mm/mined.md`:** the 51 mined lemmas, readable, grouped by source proof.
  - **087** gained the identity behind the clock positions, Φ_f(x) = x·Σ f(n)/n − Σ_{m≤x} (f∗1)(m),
    and RH read as the births' clock positions following every tick's within the equal split.

- **14:31 UTC. R6, the edge in N1's own rules** (`lib/edge.n`; 82 theorems with what it uses, all
  kernel-checked).
  - **`dom.mul`:** composing turned arrows by S3 keeps a majority of pos. This is (a − b)(c − d) ≥ 0
    on placements, proved by the generated induction for `dom` and with `bal.flip`.
  - **`dom.ups` and `dom.flips`:** an unturned birth's powers, and a flipped birth's alternating
    powers, have a majority of pos. The flipped case goes through `alt01` (at most one pos
    unmatched) and `bal.fl` (the flip of a balanced placement is balanced).
  - **`edge.two` and `edge.three`:** composites of births. With `signs.mul`, any number follows.
  - **This is the positivity behind L(1,χ) ≠ 0,** in the native vocabulary. Multiplicativity is
    taken as the definition: the composite's arrows are S3's composition. Turnings of all flowers
    as one native object are not done.
  - **38 tests pass.** The strip is still open.

- **14:33 UTC. R6 edge: the square margin, natively.**
  - **`edge.square`:** at a square, a flipped birth with an even exponent composed with an unturned
    birth has at least one more pos than neg.
  - **How it is built:**
    - `bal1` means exactly one pos unmatched, and `even.flips` shows a flipped birth at an even
      exponent is `bal1`;
    - `sdom` means at least one more pos than neg, and `sdom.mul` keeps it under composition. Its
      case on the second factor goes through `ded`, so that signs(Y) can be carried through the
      inversion.
  - **Coverage:** edge.n is 100 theorems with what it uses. Both kernels agree (Swift re-checks all
    text modules), and 38 tests pass.
  - **Status:** the native counterpart of set.mm's [n square] ≤ (1∗χ)(n), for products of births.

- **15:36 UTC. R6 edge, for every flower.**
  - **The setup:** a flower is written by its births as `pw(C, T)`, with turn C ∈ {up, down, off}
    and exponent T (`fac`). `TD` is the S3 composite of the births' own arrows.
  - **`edge.flower`** (`fac(Z) |- dom(TD(Z))`): Σ_{d|n} χ(d) ≥ 0 for every n and every real χ.
  - **`edge.square.flower`** (`sqf(Z) |- sdom(TD(Z))`): Σ_{d|n} χ(d) ≥ 1 when every flipped birth
    has an even exponent.
  - **Checks:** 131 theorems with what they use, kernel-checked; the Swift kernel re-checks 2,139 of
    2,139; 38 tests pass.
  - **Status:** the edge of Target 1 is proved in N1's own rules, including the margin. The only
    modelling choices are multiplicativity, taken as the definition, and flowers written by their
    births. The strip remains open.

- **16:06 UTC. (Pedro awake.) The movie: proving as pressing play** (`lib/play.n`, `tactics/play.py`,
  `n1 play N`).
  - **A frame** is the whole universe at a tick: its flower, clocks and births (S1, S2) and the pull
    of everything within reach (S4). `play` (one tick) is the only rule that moves it.
  - **Pressing play for 30 ticks** gives 644 kernel-checked steps. Read off the frames:
    - **counting:** every tick draws its own numeral;
    - **multiplication:** the flower drawn at m·n is the merge of those drawn at m and n, for all
      28 pairs, each checked by eq.refl.
  - **`pull.home`:** in every frame the pull is exactly home, proved by the movie's own induction.
  - **Not yet:**
    - the arrows roll at a rhythm and push one another (S4 as a mover);
    - S5 and S6;
    - logic as frames.
  - **Checks:** both kernels agree (Swift 2,175 of 2,175), and 39 tests pass.

- **16:16 UTC. Rolling arrows** (`lib/roll.n`, `n1 play N --roll`).
  - **What the frames carry:**
    - the ticks' own arrows' pull, `tmert` (Σ μ(n));
    - the arrows rolled by the 4-clock, `reel` (the birth 2 at depth two; its reading turns each
      tick's arrow, which is χ₄), with pull Σ χ₄(n)μ(n).
  - **`tpull.home`:** in every frame the rolled divisor arrows of everything within reach cancel to
    home, by the movie's induction.
  - **Targets `rh.movie` and `grh4.movie`:** in every frame the pull cancels down to the equal split.
  - **500 ticks** take 82,151 kernel-checked steps. The pulls carried are M(500) = −6 and
    X(500) = +6, against √500 ≈ 22. This is read off the checked frames as an illustration, not a
    proof.
  - **Checks:** both kernels agree (Swift 2,191 of 2,191), and 40 tests pass.
  - **Not yet:**
    - growing-time rhythms (n^(−iτ)) and sphere weights;
    - arrows pushing one another (S5 locking, S6 mirror);
    - logic as frames.

- **16:23 UTC. The first square law of the movie** (`lib/energy.n`).
  - **Squares:** a square is `mul(X, X)`, S3's composite of a pull with itself.
  - **`energy.parseval`:** on the 4-clock, the energies of the plain and rolled rhythms add up to
    twice the energies of the two readings, plus pairs that cancel: (a + b)² + (a − b)² = 2a² + 2b².
  - **`energy.frame`:** this holds in every frame. The frames carry the readings' pulls (`cls`).
  - **Algebra proved along the way:**
    - flips distribute over merges, and flipping twice is nothing;
    - composition is linear on both sides and commutes with flips;
    - every tick's own arrow is all arrows.
  - **`n1 play N --roll`** prints the energies. At tick 200 they are 226 against N = 200.
  - **Checks:** both kernels agree, and 41 tests pass.
  - **Status:** exact, but it does not bound anything. It only moves energy between rhythms and
    readings. The square laws that bound are the large sieve (many clocks at once) and Weil's
    positivity (all rhythms).

- **16:26 UTC. Squares are never negative; the first bounding square law** (`lib/square.n`).
  - **`tri`:** every placement of arrows has a majority of pos, or its flip does. It is proved by
    the induction of `sg`, an inductive copy of signs, so that each step sees the smaller
    placement.
  - **`sq.dom`:** every energy, `mul(X, X)`, is ≥ 0.
  - **`energy.bound`:** (a + b)² ≤ 2a² + 2b², because the rolled energy is ≥ 0. With
    `energy.bound.frame` it holds in every frame.
  - **Checks:** 249 theorems with what they use; both kernels agree; 42 tests pass.
  - **Status:** the bound is weak, a single clock only. The large sieve needs many clocks at once
    (the Q² spacing of the fractions a/q). That is the next step, and it needs a native notion of
    clocks of every size.

- **16:31 UTC. Arrows with three directions** (`lib/clock3.n`).
  - **Turned pulls:** the birth-3 center rolls a third of a circle per tick. A turned pull is three
    real pulls (`tri3`).
  - **Operations:** composition adds turns (`comp3`, a convolution of the directions); the mirror
    reverses them (`mir3`, S6); energy is a pull composed with its mirror.
  - **One new law, `circ3`:** three equal arrows a third of a circle apart cancel.
  - **`parseval3`:** the energies of the 3-clock's three rhythms add up to three times its readings'
    energies. The unfolding proof (45 steps) was produced by a script and checked by the kernel.
  - **`parseval3.frame`:** this holds in every frame. The movie carries the 3-clock's readings.
  - **`n1 play N --roll`** shows the energies of the three rhythms. At tick 200 they are 64, 103 and
    103, which sum to 3 × (16 + 25 + 49).
  - **Checks:** both kernels agree, and 43 tests pass.
  - **Next:** clocks of every size, then the spacing between their readings, then the large sieve.

- **16:38 UTC. Clocks of every size up to 8** (`tactics/clocks.py` → `lib/clocks.n`).
  - **Generated for each q:** arrows with q directions, composition, the mirror and energy, plus the
    law of turning for that clock. The law: equal arrows spaced evenly round any sub-circle cancel
    (`nl_q.c_g` for each g dividing q).
  - **`clock_q.parseval`:** the energies of the q rhythms are q times the readings' energies, plus a
    null part. In that part each pair of readings lands gcd(c − c', q) times on a sub-circle.
  - **Checks:** every q from 2 to 8 is kernel-checked (12 s for q ≤ 8). The repo holds q ≤ 6
    (1.4 MB) and the generator. Both kernels agree, and 44 tests pass.
  - **Status:** these are per-clock statements. One theorem "for every q" needs arithmetic of turns
    (multiplication mod q) in N1, which is the next foundation, together with the spacing between
    clocks.

- **16:59 UTC. Arithmetic of turns and orthogonality, for every clock** (`lib/turns.n`; 61
  theorems with what they use, kernel-checked).
  - **The clock state:** a Q-clock is `ck(R, Q)`, with R clicks to the next homecoming. Every proof
    goes by induction along the ticks, for every Q:
    - clicks compose;
    - from any reachable state, Q clicks come back (`home.every`);
    - Q steps of D clicks return home (`walk.home`, QD ≡ 0 mod Q, via `times.comm`).
  - **`orth`:** for every Q and every D that is not a whole turn, a walk's Q stops cancel
    (Σ ω^(aD) = 0).
  - **The law of turning, `turn.cancel`,** is stated once for every clock: points unchanged under a
    turn that is not whole cancel. This replaces the per-clock axioms of `clocks.n`.
  - **Checks:** both kernels agree, and 45 tests pass.
  - **Next:** Parseval for every q. Each pair of readings' cross term over all rhythms is exactly
    one such walk.

- **17:06 UTC. Parseval for every clock, as one theorem** (`lib/parseval.n`; 101 theorems with what
  they use, kernel-checked).
  - **Walks with masses:** derived mechanically from turns.n's walk proofs, with the mass carried
    along and every step rechecked. `orthw` and `worb.whole` come from these.
  - **The exchange of the two sums:** rhythms then pairs equals pairs then rhythms, and each pair's
    stops form one walk.
  - **`parseval.every`:** for every Q, the energies of the Q rhythms are Q copies of the whole-turn
    pairs' masses (the readings' energies) plus null walks.
  - **What it rests on:** S1's homecoming (`click.home`) and one law of turning (`turn.cancelw`).
  - **Checks:** both kernels agree, and 46 tests pass.
  - **What remains classical:** this is the pair form. The step from a signal G_1..G_Q to its pairs
    (step k − k', mass G_k·G_k') is the expansion of a square. It needs distributivity of turns, which
    is next.

- **17:13 UTC. Parseval from the raw signal** (`lib/signal.n`; 25 theorems with what they use,
  kernel-checked).
  - **A signal** is its readings `rd(K, Kst, G)`: the reading K, its mirror Kst, and the pull G read
    there. Rhythm A's energy is the turned signal composed with its mirror, written out directly
    (`ens`). Each pair of readings lands at the turn A·K + A·K'st, with mass `mul(G, G')`.
  - **Turn arithmetic:** sums and products of ticks are ticks, and turns distribute (`dist`).
  - **The bridge:**
    - `row`: one reading against the whole signal is the rhythm of that reading's pairs. It rests on
      `dist` and `walk.clicks`.
    - `ens.pairs`: the energy is the rhythm of all the signal's pairs.
    - `esum.rsum`: the same, summed over rhythms.
  - **`signal.parseval`:** for every Q, the energies of a signal's Q rhythms are the home part of its
    pairs plus null walks.
  - **Checks:** both kernels agree (2,401 of 2,401 theorems), and 47 tests pass.
  - **What is still a hypothesis:** which pairs are whole turns (`hp`). Classically pair (k, k') is
    whole exactly when k = k', so the home part is Q times the readings' energies. Deriving that
    needs cancellation in clock arithmetic: K + K'st is a whole turn iff K = K'. `sig` does not yet
    require Kst to be K's mirror. That is next, then the spacing between clocks for the large sieve.

- **17:25 UTC. Which pairs come home, derived** (`lib/signal.n`, now 84 theorems, kernel-checked).
  - **A pair is a whole turn exactly when its two readings sit at one place** (`same.of.whole`,
    `apart`). Proof: K′ more clicks undoes the mirror. It uses only `it.add` and `plus.comm`, with no
    cancellation law.
  - **A proper signal** (`dsig`): each reading has its mirror, and sits apart from every earlier
    reading (`far`).
    - The off-diagonal pairs never come home (`col.apart`, `prow.apart`).
    - Pair lists merge (`hp.merge`), and the pairs grow by one reading at a time (`pcp.ext`).
    - So the home part is exactly the readings paired with themselves (`hp.diag`).
  - **`signal.parseval.home`:** for every Q, the energies of a proper signal's Q rhythms are Q times
    its readings' energies plus null walks. Nothing about its pairs is assumed. This is Parseval.
  - **Telling clock states apart:** one library definition, `rem.ck`, reads a state's count back.
    With it, states with different counts differ (`ck.apart`).
    - `signal.parseval.three` is a real 3-clock signal (readings 1, 2, 3, mirrors 2, 1, 3) with no
      hypotheses. So the theorem is not about an empty set of signals.
  - **Checks:** both kernels agree (2,460 of 2,460), and 48 tests pass.
  - **Next:** the spacing between clocks (turns a/q and a'/q' sit at least 1/(qq') apart), then the
    large-sieve inequality across clocks.

- **17:36 UTC. The spacing between clocks, and the large sieve on a common clock**
  (`lib/sieve.n`; 116 theorems with what they use, kernel-checked).
  - **Clocks inside clocks:** every state reached from a clock state is one (`nf`).
    - One click of the Q-clock is M clicks of the clock M times finer (`scale.click`). So N clicks are
      N·M fine clicks (`scale.walk`).
    - The same place stays the same (`scale.same`), and home stays home (`scale.home`).
  - **`spacing`:** turns a/q and a′/q′ both sit on the q·q′-clock, at clicks a·q′ and a′·q. Different
    turns are at least one click, 1/(qq′) of a turn, apart. On a finite clock that last step is
    automatic. The content is that the embedding is exact.
  - **`ens.scale`:** rhythm A's energy on the Q-clock is rhythm A·M's energy on the fine clock, place
    by place. It uses `times.assoc`, proved here.
  - **The large sieve on a common clock:**
    - `below(Z, Y)`: Y is Z plus a sum of squares plus null walks. A rhythm's energy is a square,
      \|S\|², by construction (`sq.ens`).
    - **`lsieve`:** any distinct rhythms of the L-clock have energies below L times the readings'
      energies. It comes from Parseval on the L-clock plus dropping squares.
    - **`lsieve.clocks`:** the same for any family of turns of many clocks that fit in the L-clock.
    - **`lsieve.six`:** turns 1/2, 1/3, 2/3 and a 6-reading signal, with no hypotheses.
  - **Checks:** both kernels agree (2,576 of 2,576), and 49 tests pass.
  - **Honest status:**
    - The constant is the size L of the common clock. For moduli up to Q, L is the lcm of 1..Q,
      which grows like e^Q. So this is not yet the classical large sieve (N + Q²).
    - Getting to N + Q² needs turns that vary continuously, a Sobolev or Gallagher step that uses
      the spacing 1/Q² quantitatively, or Selberg's majorant. That step is the next hole.
    - "Squares are at least zero" is read classically (\|z\|² ≥ 0). In N1, below means a
      sum-of-squares certificate.

- **17:44 UTC. Growing time, designed as rules** (`GRH/src/iterations/088-growing-time`; draft only, nothing
  proved).
  - **The finding:** composing arrows cannot measure. A clock's arrows cannot tell its first click
    from its k-th, so no square argument shows one click is a short chord. Sizes must come from S1's
    order.
  - **The draft:** one new rule of space, `chord.grow` (chords grow with the turn up to half a
    turn), plus library: composing points for every clock, the order `nonneg`/`ge`, arcs, and
    `lg`/`gt` (log by counting, growing-time turns).
  - **Checks:** the draft loads against the library, as 21 rules with no theorems.
  - **Next, once Pedro approves the rule:**
    1. Lagrange's identity.
    2. The chord bound.
    3. The one-step inequality.
    4. Gallagher on a fine clock.
    5. The large sieve with N + Q².

