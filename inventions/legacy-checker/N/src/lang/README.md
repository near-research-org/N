# N1: the language and its kernel

To try it, start with [PLAY.md](PLAY.md).

N1 is its own language with its own kernel. Proofs are written in `.n` modules and checked here.
No other prover is called. Lean and Mathlib enter as separately checked full packages. Declarations from a package that passed
Lean's full check become named facts in the `import` layer, usable as premises; every proof that uses
one records it in what it rests on.

## Distribution and modules

From the repository root:

```sh
python3 src/lang/build.py src/.build/n1.pyz
python3 src/.build/n1.pyz version
python3 src/.build/n1.pyz check placement
N1_PATH=/path/to/modules python3 src/.build/n1.pyz check my_module
```

The compressed application includes the checker, tactics and current `lib/*.n` standard
library. It needs Python 3.12+, not Lean or third-party Python packages. `version` reports the
standard library's content hash separately from external modules. `N1_PATH` names additional
module directories, separated by the platform path separator (`:` on macOS/Linux); duplicate
names are rejected, including attempts to override a standard module. Imported Lean views stay
targets. Bundling does not prove them or make a local build an AWS-published release.

The bundle is read-only. `play N --no-write` checks the movie without saving it; use the writable
checkout for the existing `lib/movie.n` generation. The archive is reproducible for the same
source bytes; its hash records content, not publisher authenticity.

To include a sealed source-only package, first run `n sources check DIRECTORY`, then pass
`--source-package DIRECTORY` to `build.py` (repeatable). Its targets and exact `source.json`
travel together. `n1.pyz sources [PACKAGE_OR_TARGET]` prints the citations, source status and
meaning dictionary; `show TARGET` also includes them. These statements remain unproved targets,
even when a paper reports a theorem. Source metadata changes also change the bundle's library
version. Neither the package's mathematical meaning nor its proof is certified by this step.

## What it is

- **Objects** ([src/docs/N.md](../docs/N.md)). Everything is 𝒩 placed. A placement is a center with
  what sits around it, unordered, with multiplicity: a finite rooted unordered tree. Labels are marked
  𝒩, which is notation. A labelled application f(a, b) is the placement (f (#1 a) (#2 b)), and the
  role marks keep the encoding one-to-one.
- **Inference.** The only inference is substitution, as in Metamath: 𝒩 isomorphs.
  - **A rule** is a list of hypotheses and a conclusion, written as patterns.
  - **A proof step** names a rule, gives every one of the rule's variables a value, and cites the
    earlier lines that equal its hypotheses under that substitution.
  - **Lines are equal** when their canonical placements are equal. Reordering petals therefore
    needs no rule.
- **Variables:**
  - term variables `X` (one placement);
  - spread variables `Xs...` (several petals);
  - context variables `P[t]` (a placement with holes `_`, filled with t).
- **The binder.** `all(...)` binds hole `_0` of its body (de Bruijn indices).
- **Fresh variables.** A rule may require some variables to be fresh (eigenvariables): a variable of
  the proof that occurs nowhere in the theorem's statement or in the rule's other values. That is
  what makes generalization and induction sound.
- **Layers.** Every rule is tagged as placement, logic, time, space, force or mirror (the rules of
  space, S1–S6 of [082](https://github.com/near-research-org/GRH/blob/main/src/iterations/082-spin-force-rules/README.md)), library (definitions)
  or import. Every theorem reports which rules it rests on.
- **Built in.** `distinct`: two ground placements are not equal when their unfoldings differ
  (equality of finite placements is decidable). A mark is 𝒩 placed: it unfolds one-to-one to a pure
  placement built from its name, so every term stands for a placement.
- **Equations between constructors are refused.** An equation axiom must have a defined function
  (or a merge of an opaque term) on a side, or both sides must be the same placement. Otherwise it
  would contradict `distinct`.
- **Inductive definitions.** `inductive p by R1, R2, ...` declares that p holds exactly when its listed
  rules derive it. The kernel checks three things: every rule concluding p is listed, p occurs only
  positively in their premises, and no later axiom concludes p. It then generates `p.induct`: a
  property Ind[...] that every listed rule preserves (each case is a checked theorem) holds for every
  derived p(...).
- **Disjoint variables.** A rule may require pairs of its variables to be disjoint
  (`disjoint X Y, X Z`): in a step, every variable of X's value and every variable of Y's value must
  differ, and each such pair must be declared disjoint by the theorem being proved. This is
  Metamath's `$d`, the one side condition on substitution it has.
- **Contexts with several holes.** P[a, b] binds _1 := a and _0 := b.
- **Targets.** `target NAME: |- S` states S with its syntax, marks, functions and holes checked. It
  is never added as a rule; `n1 show NAME` prints it as "stated, not proved".
- **The deduction rule** `ded: [A |- B] |- imp(A, B)` takes a checked theorem, with lines of the
  current proof as extra hypotheses. Together with `lem` (excluded middle) this gives classical
  reasoning without a deduction theorem in the kernel.

## Files

| file | role | trusted |
| --- | --- | --- |
| `kernel.py` | placements, substitution, holes and binders, fresh and disjoint conditions, the rule checker | yes (≈550 lines) |
| `syntax.py` | the `.n` text language: patterns, rules, theorems, proofs | yes: it turns text into statements |
| `serial.py` | serializations: labels, pure brackets, numerals (flowers read through the birth rule) | no |
| `n1.py` | the command line | no |
| `lib/*.n` | modules | the rules are axioms; the theorems are checked |
| `tactics/import_mm.py` | Metamath databases into N1: parser, translation of proofs, `extract` | no: the kernel checks the result |
| `tactics/mm_search.py`, `tactics/mm_mine.py` | search over set.mm; lemmas mined from checked proofs | no |
| `swift/` | a second, independent kernel in Swift that re-checks the export | yes, independently |
| `test_kernel.py` | the kernel accepts the library and rejects broken proofs | — |

```sh
python3 -B n1.py run 60                    # run the birth rule to tick 60 as a kernel-checked derivation
python3 -B n1.py search placement 'eq(C, A)' --hyp 'eq(A, B)' --hyp 'eq(B, C)'
python3 -B n1.py check logic placement     # check modules
python3 -B n1.py show eq.trans             # a theorem and what it rests on
python3 -B n1.py print 12 --as brackets    # the flower of tick 12
python3 -B test_kernel.py
```

## Writing N1

```
module mine
uses logic placement arrows          -- modules it builds on (lib/*.n)
mark pos neg                         -- marks: free constructors (their placement is their identity)
function dsg                         -- functions: defined symbols, fixed only by their equations

rule dsg.one (space): |- eq(dsg(()), (pos))                       -- a rule of space (S1–S6 layers)
rule bal.pair (library): balanced((Ss...)) |- balanced((Ss... pos neg))
rule petal.induct (placement): P[()], [P[Y], P[(Xs...)] |- P[(Xs... Y)]] |- P[Z] fresh Y Xs

theorem name: H1, H2 |- C
proof
  1: rule {X := pattern; Xs := {a b...}; P := pattern-with-_} (h1, 2)  -- cite lines; h1, h2 are hypotheses
  2: induction-rule {...} (1, step.theorem, case.theorem[h2])          -- [..|-..] premises cite theorems
qed
```

**Patterns.**

| written | meaning |
| --- | --- |
| `(a b)` | a placement (unordered) |
| `f(a, b)` | a labelled application, a mark or a function |
| `X` | a variable |
| `Xs...` | a spread: several petals |
| `P[t]` | a context filled with t |
| `T*` | the petals of T merged in |
| `_`, `_1` | holes |
| `12` | the numeral, the flower drawn at tick 12 |
| `all(body)` | the binder |

**Proof search.** `python3 -B tactics/search.py MODULE 'goal' --hyp 'H'` searches backward over the
rules. Anything it finds is re-checked by the kernel.

**Automatic proving.** `python3 -B n1.py prove MODULE NAME 'goal' --hyp 'H'` tries three things:
- search;
- for an equation, normalizing with the definitional equations and conditional lemmas;
- induction on each variable: tick induction when a hypothesis says tick(v), otherwise petal
  induction, with base and step proved recursively as their own theorems.

It prints the checked `.n` theorems, ready to paste. For example, it finds by itself the induction
proof that times((()), Z) = plus(Z, Z), i.e. 2·Z = Z + Z.

**Importing Lean material.**
- Build, import and check a package with Codex's `n` pipeline (`n build`, `n import lean`,
  `n check`).
- Then run `python3 -B tactics/import_lean.py PACKAGE_DIR MODULE` for an optional readable projection.
  When the package's receipt reports a passed full check, it writes named facts (`rule … (import)`),
  usable as premises; otherwise it writes targets. The rendering can lose universe levels and name
  distinctions, and the header keeps the package digest and receipt so every fact traces to its source.

**Tour.** `lib/tutorial.n`.

## What is checked (by N1's kernel)

| module | highlights |
| --- | --- |
| `logic` | id, syllogism, ∀ intro and elim (eigenvariables), cases (or.elim with theorem premises) |
| `placement` | eq symmetry and transitivity, Leibniz substitution, petal induction |
| `time` | S1 (clocks as odometers; homecomings with depth), S2 (births at gaps). `ticks` checks the birth rule's flowers at ticks 2, 3, 4, 12 and 30 |
| `arrows` | `tick.balance`: every tick but home has balanced arrows over its divisors (Σ_{d\|n} μ(d) = [n = 1]), for every placement, by petal induction |
| `nat`, `nat_thm` | counting along the ticks: plus and times defined by the tick. Laws by tick induction (associativity and commutativity of plus, identities), generated by `tactics/normalize.py` and `tactics/natgen.py` |
| `birthrule` | universal facts about every state the birth rule reaches, by `st.induct` (generated from `inductive st by S1.start, S1.home, S2.birth`). `never.empty`: after the first tick the drawn flower is never the lone center |
| `universe` | `drawn.balance`: in every state the birth rule reaches, the tick is the first or the drawn flower's divisor arrows balance. `whole.universe`: up to every tick, the divisor arrows of all drawn flowers leave exactly one pos, home (classically Σ_d μ(d)·⌊N/d⌋ = 1 for every N), by three generated inductions (st, balanced, acc) |
| `twin` | the birth rule over F_q[t]. `twin.exact`: every shell past the first balances exactly (M_q(N) = 0 for N ≥ 2). It is derived from the twin's one extra law (`twin.count`: the multiples of d in shell N are exactly q^(N − deg d), an ultrametric ruler) plus `tick.balance` per position and the multiset lemmas `bal.drop` and `bal.cancel`. The integers lack that law: their count has a floor |
| `twisted` | turned arrows and rotation. `tick.twisted.balance`: every tick but home has balanced twisted divisor arrows (Σ_{d\|n} μ(d)χ(d)χ(n/d) = [n = 1]) |
| `edge` | Target 1 at its edge (s = 1) in N1's own rules. `dom.mul`: composing turned arrows by S3 keeps a majority of pos (if a ≥ b and c ≥ d then (a − b)(c − d) ≥ 0). `dom.ups`, `dom.flips`: an unturned birth's powers, and a flipped birth's alternating powers, have a majority of pos. `edge.two`, `edge.three`: composites of births do too. `edge.square`: at a square (a flipped birth with an even exponent) at least one more pos than neg. **`edge.flower`**: every flower written by its births (`fac`), under any real turning, has a majority of pos in its turned divisor arrows; **`edge.square.flower`**: if every flipped birth has an even exponent (every square does), at least one more pos than neg. That is the positivity behind L(1,χ) ≠ 0, [n square] ≤ Σ_{d\|n} χ(d) for all n, with a flower's turned divisor arrows the S3 composite of its births' own (multiplicativity) |
| `play`, `movie` | **The movie** (Pedro's intent: a static statement is a universe, a proof is pressing play). A frame is the whole universe at a tick: its flower, clocks and births (S1, S2) and the pull of everything within reach (S4: the arrows of every flower drawn so far). `play` (one tick: every clock clicks, what comes home is drawn or a center is born, its arrows join the pull) is the only rule that moves it. `pull.home`: in every frame the pull is exactly home, by the movie's own induction (`frame.induct`). `n1 play N` (`tactics/play.py`) presses play: at N = 30 the 644 steps are kernel-checked, the flower drawn at each tick is that tick's numeral (counting), and merging the flowers drawn at m and n gives the flower drawn at m·n for all 28 pairs (multiplication), each by `eq.refl`. `lib/movie.n` holds the run as text |
| `roll` | **Rolling arrows: the pull at a rhythm, carried by the movie.** `tmert`: the ticks' own arrows' pull (classically Σ_{n≤N} μ(n)). `reel`: the 4-clock (the birth 2 at depth two) rolls one click per tick and its reading turns each tick's arrow, which is χ₄; its pull is Σ χ₄(n)μ(n). `tpull.home`: in every frame the rolled divisor arrows of everything within reach cancel to home (Σ_{n≤N} Σ_{d\|n} μ(d)χ(d)χ(n/d) = 1), by the movie's induction. Targets `rh.movie` and `grh4.movie`: in every frame the pull cancels down to the equal split (RH; GRH for χ₄). `n1 play N --roll` carries both pulls: at N = 500, 82,151 kernel-checked steps |
| `energy` | **The first square law of the movie** (Parseval on the 4-clock). A square is a pull composed with itself, `mul(X, X)`: its surplus of pos is the square of X's. `energy.parseval`: the energies of the 4-clock's two rhythms, the plain (G1* G3*) and the rolled (G1* fl(G3)*), add up to twice the energies of its two readings, plus pairs that cancel (`energy.cross`): (a + b)² + (a − b)² = 2a² + 2b². `energy.frame`: it holds in every frame (`cls`: the frames carry the readings' pulls G1, G3). Along the way: flipping distributes over merging and flipping twice is nothing (`fl.merge`, `fl.fl`); composing is linear on both sides and commutes with flips (`mul.left`, `mul.right`, `mul.flr`, `mul.fll`); every tick's own arrow is all arrows (`signs.mu`) |
| `square` | **Squares are never negative, and the first square law that bounds.** `tri`: every placement of arrows has a majority of pos, or its flip does. `sq.dom`: a pull composed with itself has a majority of pos, so every energy is ≥ 0. `energy.bound`: the plain rhythm's energy is at most twice the readings' energies, plus cancelling pairs ((a + b)² ≤ 2a² + 2b², because the rolled energy (a − b)² ≥ 0). `energy.bound.frame`: in every frame |
| `clock3` | **Arrows with three directions**, from the 3-clock (the birth 3 rolls a third of a circle per tick). A turned pull is three real pulls, `tri3(A0, A1, A2)`. Composing adds turns (`comp3`: a convolution), the mirror reverses them (`mir3`, S6), and energy is a pull composed with its mirror (`energy3`, \|z\|² = z·z̄). The one new law of turning (`circ3`): three equal arrows a third of a circle apart cancel (1 + ω + ω² = 0). `parseval3`: the energies of the 3-clock's three rhythms add up to three times its readings' energies. `parseval3.frame`: in every frame (`cls3`: the frames carry the readings' pulls) |
| `clocks` | **Clocks of every size** (generated by `tactics/clocks.py`, every proof kernel-checked): for each q = 2..6 (8 also checks), arrows with q directions (`tp_q`), composing (`cmp_q`), the mirror (`mrr_q`), energy, and the law of turning written for that clock: equal arrows spaced evenly round a circle cancel (`nl_q.c_g`, for every g dividing q; on 4 directions g = 2 is the flip). `clock_q.parseval`: the energies of the q-clock's q rhythms are q times its readings' energies plus evenly spaced arrows; `clock_q.parseval.null`: that part is null (each pair of readings c ≠ c' lands gcd(c − c', q) times on the circle of step gcd) |
| `turns` | **Arithmetic of turns, for every clock** (S1). A Q-clock is in state `ck(R, Q)` (R clicks to the next homecoming); `click`, `it(N, S)` (N clicks), `walk(D, N, S)` (N steps of D clicks). Proved for every Q and D, by induction along the ticks: clicks compose (`it.add`), from any reachable state Q clicks come back (`home.every`), a walk of Q steps of D clicks is home again (`walk.home`: QD ≡ 0 mod Q, with `times.comm`). **Orthogonality for every clock** (`orth`): the Q stops of a walk of D clicks, D not a whole turn, cancel (Σ_{a=1}^{Q} ω^{aD} = 0); the walk's stops are unchanged when all are turned by D (`orb.invariant`), and the one law of turning, stated once for every clock (`turn.cancel`), says such points cancel |
| `parseval` | **Parseval for every clock, one theorem.** Walks with masses (`worb`, `at(S, M)`), the law of turning with masses (`turn.cancelw`, once for every clock), `orthw`: a pair's walk cancels when its step is not a whole turn; `worb.whole`: a whole-turn pair lands at home on every rhythm. Pairs of readings `pr(D, M)` (step D, mass M), rhythm energies in pair form (`rhy`, `rsum`), and `exchange`: summing over rhythms then pairs is summing over pairs then rhythms, each pair's stops one walk. **`parseval.every`**: for every Q, the energies of the Q rhythms are the home part (Q copies of each whole-turn pair's mass, the readings' energies) plus null walks |
| `signal` | **Parseval from the raw signal.** A signal is its readings `rd(K, Kst, G)` (reading K, its mirror Kst, the pull G read there; `sig`). Rhythm A's energy is the turned signal composed with its mirror, written out (`ens`): every pair of readings lands at turn A·K + A·K'st with mass `mul(G, G')`. Turn arithmetic: sums and products of ticks are ticks (`plus.tick`, `times.tick`), and turns distribute (`dist`: (x + y)·a = x·a + y·a). `row`, `ens.pairs`: the energy is the rhythm of the signal's pairs `pcp` (step K + K'st, mass G·G'); `esum.rsum`: summed over rhythms. **`signal.parseval`**: for every Q, the energies of a signal's Q rhythms are the home part of its pairs plus null walks. **Which pairs come home, derived** (`hp.diag`): a proper signal (`dsig`: each reading has its mirror, and sits apart from every earlier reading on the clock, `far`) has exactly its readings paired with themselves at home. A pair is a whole turn exactly when its two readings sit at one place (`same.of.whole`, `apart`: K′ more clicks undoes the mirror; only `it.add` and `plus.comm`). **`signal.parseval.home`**: for every Q, the energies of a proper signal's Q rhythms are Q times its readings' energies (`en`) plus null walks. `rem.ck` reads a clock state's count back, so states with different counts differ (`ck.apart`); with it, `signal.parseval.three` is a real 3-clock signal (readings 1, 2, 3), with no hypotheses |
| `sieve` | **Many clocks inside one: spacing and the large sieve.** Every state reached from a clock state is one (`nf.it`). `sc(M, S)` reads a Q-clock state on the clock M times finer; one click of the Q-clock is M fine clicks (`scale.click`), so walks scale (`scale.walk`: N clicks are N·M fine clicks from home), the same place stays the same place (`scale.same`), and home stays home (`scale.home`). **`spacing`**: turns a/q and a′/q′ both sit on the q·q′-clock, as clicks a·q′ and a′·q, so different turns are at least one click, 1/(qq′) of a turn, apart. `ens.scale`: rhythm A's energy on the Q-clock is rhythm A·M's energy on the fine clock, place by place (with `times.assoc`). The large sieve on a common clock: `below(Z, Y)` says Y is Z plus a sum of squares plus null walks, and a rhythm's energy is a square, \|S\|² (`sq.ens`). **`lsieve`**: any distinct rhythms of the L-clock have energies below L times the readings' energies. **`lsieve.clocks`**: the same for a family of turns of many clocks read on their common clock. `lsieve.six`: turns 1/2, 1/3, 2/3 and a 6-reading signal, no hypotheses. The constant is the common clock's size L, not the classical N + Q² |
| `rh` | RH as a native N1 **target** (`target rh.littlewood`: parsed and well-formed, not a rule, never proved). Littlewood's form in N1's own vocabulary (births, arrows, ticks, ≤, powers, sizes): for every k there is C with arrowsto(N) = balanced ⊎ R and size(R)^(2k) ≤ C·N^(k+1) |
| `runs` | **Finite paths of any tagged transition relation.** `runs` is generated by `runs.refl` and `runs.cons`. `runs.compose` joins paths. `runs.simulation`: a map that carries each step of R to a step of S carries R's paths to S's. `runs.no_acceptance`: if the simulated system never reaches a terminal state, neither does the original. No rule says that any path terminates |
| `collatz` | **Ordinary Collatz on positive tick counts, stopping at one.** `cstep` is generated by `collatz.even` (2K → K) and `collatz.odd` (2K + 1 → 3(2K + 1) + 1), so `collatz.one.stops`: one has no step. The steps 3 → 10 → 5 → 16 → 8 → 4 → 2 → 1 are checked one by one, and `collatz.three.reaches.one` joins them into one path. `collatz.acceleration.arithmetic` (3(2K + 1) + 1 = 2(3K + 2)) is a target only. That every orbit reaches one is not stated as a rule and not proved |
| `import_zeta`, `import_halting` (the physics imports `import_time`, `import_space`, `import_force`, `import_hierarchy` are in the [ToE](https://github.com/near-research-org/ToE) module) | The cited Lean declarations as named facts (layer `import`), trusted on their full packages' Lean check and usable as premises. Headers keep the package digests and receipt status |

## Mathematics from Metamath (set.mm), checked by N1's kernel

Metamath's only inference is substitution, as in N1, so a Metamath proof is an N1 proof once its
expressions are placements. `tactics/import_mm.py` (`n1 metamath SET.MM`) translates set.mm and has
N1's kernel check every proof step by step:

- **Expressions** are parsed into trees with set.mm's own syntax axioms. A syntax axiom's label is a
  mark, and its arguments come in the order of its floating hypotheses: `( ph -> ps )` becomes
  `wi(Ph, Ps)`, and `A. x ph` becomes `wal(Ph, Sx)`.
- **Lines.** `|- e` becomes the line e. A syntax judgement `wff e` becomes the line `wff(e)`, and
  likewise `class(e)` and `setvar(e)`; the kernel checks these as lines too.
- **Rules and theorems.** Each `$a` (an axiom, definition or syntax axiom) becomes a rule in layer
  `metamath`. Each `$p` becomes a theorem whose N1 proof is the Metamath proof step for step.
- **Side conditions.** `$d` becomes `disjoint`. A dummy variable's syntax line comes from
  `mm.dummy.<type>: |- type(X) fresh X`. A proof that ends on an earlier line restates it.

**Result.** N1's kernel checked **all 48,188 theorems of set.mm** against its **3,082 axioms,
definitions and syntax axioms**, plus N1's four helper rules (the three dummy rules and `restate`):
3,916,454 steps in about 170 seconds, with 0 failures. That count includes the main part (31,212
theorems from 1,861 `$a` statements, about 90 seconds) and the users' mathboxes. The run used
set.mm commit `bb40d1b` (sha256 `7d332a1e…`), and [mm/receipt.json](mm/receipt.json) records it.

**A second kernel agrees on all of it.** The Swift kernel re-checks the same translation through a
shared-node stream (`tactics/export_mm.py`, format `n1-export-v2`):
- 31,212 of 31,212 theorems of the main part, in 13 s;
- 48,188 of 48,188 theorems of the whole database, in 22 s;
- the same verdicts as kernel.py, in the same order.

See [swift/README.md](swift/README.md).

It covers logic and ZFC; the construction of ℝ and ℂ; analysis; the fundamental theorem of algebra;
quadratic reciprocity; Bertrand's postulate; Basel (ζ(2) = π²/6); and the convergence of ζ. Near RH:

- **Σ_{d|n} μ(d) = [n = 1]** (`mm.musum`), the classical statement of N1's `tick.balance`;
- **Σ_{n≤x} μ(n)/n = O(1)** (`mm.mudivsum`), and its twisted version for nonprincipal Dirichlet
  characters (`mm.dchrmusum`);
- **Selberg's formula** (`mm.selberg`);
- **the prime number theorem** (`mm.pnt`);
- **Dirichlet's theorem** (`mm.dirith`).

**What the kernel enforces.** It checks every substitution, every cited premise, every disjoint
pair and every fresh dummy. Mutating a step of `mm.musum` (swapping values, swapping cited lines,
naming another rule, dropping a step) is rejected 21 times out of 21. Dropping the theorem's own
disjoint pairs makes it fail at the first step that needs them.

**What is trusted.** Only the kernel. Reading the database and the parser are not trusted, but they
are checked twice:

- every statement must have exactly one parse in set.mm's grammar;
- every theorem's parsed statement must equal the line its proof derives, which held for all 48,188.

**Lemmas taken out of proofs.** A line inside a checked proof can be made a theorem of its own:
keep the steps it rests on, give its variables syntax hypotheses, and let the kernel check it
(`extract` in `import_mm.py`). Two lines of set.mm's proof of `mudivsum` become N1 theorems this way:

- `mm.whole.universe`: Σ_{n≤x} ⌊x/n⌋·μ(n) = 1, the classical form of the native `whole.universe`;
- `mm.clock.positions`: x·Σ_{n≤x} μ(n)/n = Σ_{n≤x} {x/n}·μ(n) + 1;
- `mm.twisted.whole.universe` (from `dchrmusum2`): for every Dirichlet character χ,
  Σ_{d≤x} (χ(d)μ(d)/d)·Σ_{m≤x/d} χ(m)/m = χ(1). The slice needs only 6 of the source's 12
  hypotheses (the definitions, and χ a character): the identity holds for every character,
  principal included, with no convergence assumption.

**Mining.** `tactics/mm_mine.py` scans the proofs of the theorems around the prime number theorem and
Dirichlet's theorem. It keeps every line about μ, Λ, ψ, θ, π or characters that no theorem of the
library states, takes it out with `extract`, and has the kernel check it standalone. That gives 51
lemmas ([mm/mined.json](mm/mined.json)), among them:

- `mm.clock.bound`: the clock-position sum is O(x);
- Chebyshev's identity log ⌊x⌋! = Σ Λ(n)⌊x/n⌋;
- L(1,χ) ≠ 0 for every nonprincipal character, stated as a set being empty.

**Search.** `tactics/mm_search.py` searches for proofs over the library. It chains backward from the
goal and tries the assertions whose conclusion matches it. Variables left open are bound from known
lines, syntax lines are built from the terms, and there is a depth bound. The kernel checks what it
finds. As a benchmark it re-proves sampled theorems from their hypotheses, using only the assertions
that come before each one. At depth 3 and 1 s per theorem, every proof it found was accepted by the
kernel:

- **167 of 200** sampled propositional theorems;
- **69 of 400** sampled across the whole main part, where most theorems carry a context hypothesis
  and need longer chains.

The search uses iterative deepening, tries the most specific conclusions first (then, among
general ones, the foundational theorems first), and lifts closed theorems into a context (syl,
syl2anc, syl3anc, a1i) and into inference form (ax-mp, mp2an, mp3an).

**Play.** To prove a statement from the library, type it in Metamath's notation. The search uses
iterative deepening, and the kernel checks the proof it finds. The first run takes about 45 s,
because it builds a cache of the statements next to the database (keyed by the database's sha256);
later runs start in about 4 s.

```sh
python3 -B n1.py mm-prove set.mm '|- ( ph -> ( ( A + B ) + C ) = ( A + ( C + B ) ) )' \
    --hyp '|- ( ph -> A e. CC )' --hyp '|- ( ph -> B e. CC )' --hyp '|- ( ph -> C e. CC )'
# proof found in 0.1s and checked by N1's kernel: 13 steps; it cites mm.add32r, mm.eqcomd, mm.syl3anc
```

The search can also re-find mined lemmas from the library before their source theorem. It found 9
of the 51 (depth 4, 5 s each), among them Chebyshev's identity log ⌊x⌋! = Σ Λ(n)⌊x/n⌋ in 31 steps.

**Text.**

- [lib/mm_logic.n](lib/mm_logic.n) holds the first 1,949 theorems (propositional calculus and the
  first predicate calculus, with `disjoint`) as N1 text with full proofs. `n1 check mm_logic`
  re-checks them from the text in about 2 seconds.
- [lib/mm_rh.n](lib/mm_rh.n) states seven targets in set.mm's vocabulary, parsed with its grammar:
  - RH (ζ as set.mm's `df-zeta`);
  - RH in Mertens' form (Σ_{n≤x} μ(n) = O(x^(½+ε)));
  - RH in clock form (Σ_{n≤x} {x/n}·μ(n) = O(x^(½+ε)));
  - the middle rung, Σ_{n≤x} {x/n}·μ(n) = o(x), which is provable because it is equivalent to the
    prime number theorem;
  - RH in the births' clock form (Σ_{n≤x} Λ(n)·{x/n} = (1 − γ)x + O(x^(½+ε)));
  - ζ(1 + it) ≠ 0, which is provable (Hadamard and de la Vallée Poussin, 1896) but not in set.mm;
  - GRH for Dirichlet L-functions in twisted Mertens form.

  The equivalences between these forms are classical; they are not in set.mm.

```sh
curl -LO https://raw.githubusercontent.com/metamath/set.mm/bb40d1b2c3884d73ff5e430da613fd8cd2bec584/set.mm
python3 -B n1.py metamath set.mm                   # all of set.mm: 48,188 theorems (about 3 minutes)
python3 -B n1.py metamath set.mm --upto cdj3i      # the main part only: 31,212 theorems
```

## Status

- **The kernel and language:** working and tested (81 tests). The native modules check (`n1 check
  ...` for each), and so does all of set.mm (48,188 theorems) through `n1 metamath`.
- **A second kernel** ([swift/](swift/README.md)) is written from scratch in Swift and shares no code
  with this one. It re-checks every theorem with the same verdicts:
  - 2,688 of 2,688 in the text modules, with its 28 negative tests behaving as expected;
  - all 48,188 of set.mm, with 17 of 17 tampered streams rejected. Writing it found gaps in this kernel, all
  now closed with regression tests:
  - a rule-premise discharged by a theorem did not carry that theorem's disjoint pairs;
  - a term variable could be given a spread, a merge or a role mark as its value;
  - a role mark could be planted among a spread's petals;
  - a name used as two kinds within one pattern was not caught;
  - context arity depended on the order the patterns were read (now a context used bare may take
    only one argument);
  - `distinct` given a list crashed instead of rejecting.
  
  On 59,000 mutated theorems the two kernels agreed except where Swift was stricter. Swift never
  accepted what Python rejected.
- **Distribution and imports:** `build.py` makes a local, read-only bundle with a versioned standard
  library; `N1_PATH` adds third-party modules. The `import_*` modules are Lean facts as named `import` rules,
  trusted on Lean's check, not N1 proofs of them. Local bundles are staging, not published releases.
- **Collatz:** only the transition system and finite facts are checked. Collatz itself is open and
  is not proved here.
- **The rules of space S1–S6:** being added as modules. See [NIGHT.md](NIGHT.md) for the plan and
  the log.
