# Claim ledger (seed), 2026-10-21

Each status reflects what the evidence supports as of today, not what the agents originally claimed. Source keys resolve through the Sources table in `../CONTEXT.md` §0.

**Statuses:**
- **USER-AXIOM**: a premise Pedro holds. It is not to be proved, and he may revise it.
- **USER-DECISION**: a product or process choice Pedro made.
- **DEFINITION**: a term as Pedro defines it.
- **PROVED-FORMAL**: machine-checked (Lean or the N kernel). The scope is stated.
- **PROVED-INFORMAL**: a paper proof by an agent, not machine-checked.
- **LITERATURE**: an established external result.
- **NUMERICAL**: computed or simulated evidence.
- **CONJECTURE**: an open claim someone asserts.
- **HEURISTIC**: an analogy or guide, not a claim to prove.
- **REFUTED**: shown false, as stated.
- **OBSTRUCTION**: a proven or strong barrier to one route; the claim itself may survive.

Tags: **[P]** means Pedro's own words. **[AG]** means agent-originated.

## Economics core

| ID | Statement | Status | Evidence |
|---|---|---|---|
| ECON-01 | [P] Energy over time is THE (prime) scarce resource. Everything else is created or destroyed from it. | USER-AXIOM | B 2026-10-17T17:34:08Z |
| ECON-02 | [P] Energy cannot be created or destroyed (it is conserved). Knowledge and the wealth built from it can be. | USER-AXIOM | B 17:34:08Z |
| ECON-03 | [P] The energy that matters is Pedro's own energy over time, not machine joules. Machine and AI usage is translated back into it. | USER-AXIOM | B 04:52:56Z |
| ECON-04 | [P] Wealth = knowledge that economizes energy: "if I … can get more done with less energy, that's the definition of wealth". | DEFINITION | B 17:34:08Z |
| ECON-05 | [P] Candidate wealth measure: "useful knowledge, per energy per unit of time". Pedro: "That might be it … but I don't know". | CONJECTURE | B 17:34:08Z |
| ECON-06 | [P] FTE: "given the physical universe, wealth creation is inevitable … it's all about energy". | CONJECTURE (central) | D2 2026-10-19T13:45:38Z |
| ECON-07 | [P] As intelligence grows more sophisticated, the energy over time a task needs gets smaller. | CONJECTURE | D2 14:21:40Z |
| ECON-08 | [P] Energy is conserved, yet a bounded region grows in wealth, and "something about energy being minimized" is related (a Lagrangian). | CONJECTURE (open, self-flagged "tricky") | D2 13:52:08Z, 13:26:54Z |
| ECON-09 | [AG] A conserved total quantity cannot rank cheaper against costlier ways of doing a job, so a contextual expenditure measure is needed. | PROVED-INFORMAL → OBSTRUCTION to using total physical energy as the cost ranking | C1 2026-10-18T11:19:14Z |
| ECON-10 | [AG] In a closed, reversible, finite-state system no quantity can increase monotonically forever. | PROVED-INFORMAL (standard recurrence reasoning) → OBSTRUCTION to an unconditional ECON-06. A disequilibrium source or growing access is needed. | D2 13:51:12Z, 15:23:25Z |
| ECON-11 | [AG] Exact periodic orbit of a candidate spin/force law: every time-invariant, nondecreasing state function W is constant along it. | PROVED-INFORMAL → OBSTRUCTION to ECON-06 for that model only | W18H research/unification/v2-periodic-wealth-boundary.md |
| ECON-12 | [P] Consumers define the desired result. Knowledge is the ability of a computer to do that with less energy. Money is a side effect. | USER-AXIOM | B 17:39:50Z |
| ECON-13 | [P] Consumption is wealth destruction and production is wealth creation. | CONJECTURE. Agent counterexamples (E4): unwanted production; eating consumes yet restores capacity. | B 17:39:50Z; W18P economics-energy.local-results.v1.md |
| ECON-14 | [AG] E4: knowledge plus capacity alone do not determine feasibility, because material availability matters (water counterexample). | PROVED-INFORMAL → REFUTES the unrestricted reduction of feasibility to knowledge plus energy | W18P economics-energy.local-results.v1.md |
| ECON-15 | [AG] E4: no preference-free real-valued wealth score reproduces inclusion of capability sets. | PROVED-INFORMAL (incomparable sets) | same |
| ECON-16 | [AG] E2 garbling: when information is free, a more informative observation cannot raise the minimum expected expenditure for a fixed consumer result. In the example, information pays only if its cost q < 4. | PROVED-INFORMAL | same |
| ECON-17 | [AG] E3: a retained construction pays off iff Σ(b_i − r_i) ≥ A + M_H (acquisition plus maintenance). | PROVED-INFORMAL (elementary) | same |
| ECON-18 | [AG] Cardinal route contrasts identify additive personal expenditure up to a potential and a positive scale. Ordinal choices alone do not. | PROVED-INFORMAL | W18H research/unification/expenditure-identification.md |
| ECON-19 | [AG] A positive conditional mean capability gain at every level does not ensure permanent growth (birth–death ladder). | PROVED-INFORMAL | W18H research/unification/v8-endogenous-growth.md |
| ECON-20 | [P] An economy of scarce resources with uncertain exchange rates is "effectively a stock market … A stock market is meant to economize on knowledge". | HEURISTIC | R15296 2026-10-19T15:45:36Z; B 17:34:08Z |
| ECON-21 | [P] Decisions reveal the hidden energy distribution ("If I wake up groggy and I don't want to take a shower … that's evidence"). DPO analogy. | HEURISTIC | R15296 15:40:29Z |
| ECON-22 | [P] Real-time knowledge of available resources is what makes economizing possible ("the recursive nature of this"). | USER-AXIOM | R15296 15:35:12Z |
| ECON-23 | [P] Knowledge is the only capital; political capital is knowledge in people's heads. | USER-AXIOM | CL995 2026-10-20T18:03:59Z |
| ECON-24 | [P] Time and money are "translatable. But it seem illiquid. Or undeterminiatic in the translation". | CONJECTURE | A2 2026-10-15T23:04:43 |
| ECON-25 | [P] "N is the fundamental theorem of economics". Relation to the current D3 ("not clear if N will split out"): open. | CONJECTURE (framing) | R140a3 2026-10-15T23:36:28Z; S0 D3 |
| ECON-26 | [P] The FTE is the theory of everything ("both at once"). Later: "physics has now merged into economics". Earlier the same day: "one on top of physics". | CONJECTURE (Pedro has stated both) | B 21:23:49Z; D2 13:45:38Z, 14:15:33Z |
| ECON-27 | [P] Mathematics is constructed, not discovered: "There's only compute … That's the merge. That is the fundamental theorem of economics". | USER-AXIOM (supersedes "discovered", D2 13:45:38Z) | D2 14:23:03Z |
| ECON-28 | [P] Intelligence is a recursive or networked calling between computations: persistent patterns of high- and low-entropy valleys over a changing region. | DEFINITION (tentative) | D2 14:28:07Z–14:29:32Z |
| ECON-29 | [P] Compression means spending energy to prove things that reduce the energy of useful computations, the searcher's included. | DEFINITION (supersedes "shortness not speed", Oct 16) | B 02:24:03Z |
| ECON-30 | [P] The FTE will "fall from" the pragmatic resource app. | USER-DECISION (research direction) | S0 D2 |
| ECON-31 | [AG] Sowell and Friedman primary passages were located. Neither endorses Pedro's thesis. | LITERATURE | W18H research/unification/economics-primary-influences.md |
| ECON-32 | [P] Energy minimization implies memory shrinks ("Moving more matter around costs more energy"). | CONJECTURE, contested by LITERATURE: GPU study where more local memory lowered total energy (Gebhart et al. MICRO 2012) | B 02:28:25Z; B 02:10:36Z |
| ECON-33 | [P] Every N program minimizes its energy cost; for now that cost is total Mac mini CPU+GPU core-time, to be converted to Pedro's energy later. | USER-DECISION (interim measure) | C2 2026-10-18T20:17:21Z, 20:35:03Z |

## Resources and app semantics

| ID | Statement | Status | Evidence |
|---|---|---|---|
| RES-01 | [P] The personal app's resources are time (energy over time), money, compute and mobile data. | USER-DECISION | S0 D1; W20R N.n; E1 2026-10-20T19:21:41Z |
| RES-02 | [P] "The app about time is actually about energy." Duration is an axis. | USER-DECISION | B 04:52:56Z |
| RES-03 | [P] The app's purpose is to "Decide what to spend next". | USER-DECISION | C1 14:26:37Z |
| RES-04 | [P] Pedro decides. The app only gives visibility. | USER-DECISION | B 03:56:37Z |
| RES-05 | [P] N proposes energy costs. Pedro never self-reports his energy (hidden state). | USER-DECISION | B 04:55:56Z |
| RES-06 | [P] No effect runs without a known or approximated energy cost; "unknown" is not acceptable. | USER-AXIOM (design rule) | B 04:13:42Z |
| RES-07 | [P] Normalize as much as possible: energy produces money, and money buys allowances (Claude, Codex, Telcel). | USER-DECISION | C1 14:35:29Z |
| RES-08 | [P] Mobile data should be metered as cost over time in money, not in raw data units. | USER-DECISION | B 17:34:08Z |
| RES-09 | [P] Usage-based charges are IOUs and need a real-time view. | USER-DECISION | B 17:34:08Z |
| RES-10 | [P] Compute: choose what Claude/Codex capacity goes to; the threshold only warns; Pedro chooses compression; each goal is a compute allocation. | USER-DECISION | B 03:34:45Z–03:40:54Z |
| RES-11 | [P] Money (Veronica) is real-time inventory: collecting raises Money and lowers Receivables; paying lowers Money and Payables. Not profit. | USER-DECISION | A 2026-10-21T19:40:14Z |
| RES-12 | [P] A trip is closed only when every settlement is complete. | DEFINITION | A 18:07:36Z, 18:08:38Z |
| RES-13 | [AG inference] Personal Money also behaves as live inventory. | CONJECTURE (unconfirmed for the personal app) | from RES-11 + ECON-22 |
| RES-14 | [P] Interaction is talk-to-model with simple operations, with no manual date/time forms, inside a GUI. | USER-DECISION | C2 23:30:00Z; E1 18:10:21Z |
| RES-15 | [P] Display: at most 3 significant digits (K/M), green when positive, red with a minus when negative. Push-aside drawer, colored emojis, N logo only on the drawer control. | USER-DECISION (accepted for Veronica; open for personal) | A 18:58:14Z, 19:19:38Z, 19:21:48Z |
| RES-16 | [P] Vanilla Expo/TS, no EAS. Claude authors the UI. No phone install, launch or TestFlight without a green light. | USER-DECISION | A 05:32:07Z, 17:08:12Z, 17:10:40Z |
| RES-17 | [AG] Personal finance snapshot: income MX$364,000/yr; outflow 131.70% of income; compute 64.24%; recurring after cancellations 119.53%; OpenAI is the largest item at 30.48%. | NUMERICAL (agent-computed from 2026-09 saved estimates; not reconciled) | A2 05:55:10–07:46:11; RR/annualized-summary.json |
| RES-18 | [AG] Codex weekly resets as of 2026-10-15: 3 in 7 days, 5 in 14 days (about one per 2.8 days), 6 plus 3 banked in 30 days. Not guaranteed. | LITERATURE / NUMERICAL (web; time-sensitive) | B2 14:56Z |

## Mathematics / N serialization

| ID | Statement | Status | Evidence |
|---|---|---|---|
| MATH-01 | [P] 1 is the single inference rule (the arrow). It is given and is not prime: a "rule axiom. Different levels". | USER-AXIOM | E1 21:11:48Z; E2 00:49:47Z |
| MATH-02 | [P] Every prime is a symbol and every composite is a theorem: "the fundamental serialization". | USER-AXIOM | A 2026-10-21T03:38:12Z |
| MATH-03 | [P] Literal integers serialize categories: arrow = 1, prime tokens = primes, categories = composites. | USER-DECISION (N design; deferred) | E1 21:16:35Z |
| MATH-04 | [P] Prime status comes from construction, not from casing or UI choice. | USER-AXIOM | A 2026-10-20T23:04:13Z |
| MATH-05 | [P] Primes plus 1 form the one and only axiom set for all of mathematics (all truths). | CONJECTURE. Pedro calls it proven, but no formal artifact covers this scope. | A 03:38:12Z; E2 15:34:31Z, 18:45:09Z |
| MATH-06 | PrimeGrid.lean: with `Derives.one : a,b ↦ a*b`, the primes are the unique complete irredundant generating set of ℕ≥2 ({2,3,4,…} is redundant). | PROVED-FORMAL (scope: the fundamental theorem of arithmetic restated; it does not establish MATH-05) | W20R research/rh-foundations/PrimeGrid.lean (definitions read 2026-10-21); E2 03:08:15Z |
| MATH-07 | [AG] Under conjunction-style composition, uniqueness of a prime inventory fails ({A1∧A2, A3, …}), and Gödel–Rosser splits any arithmetic axiom into two weaker statements. | PROVED-INFORMAL / LITERATURE → OBSTRUCTION to MATH-05 under that reading (Pedro disputes the reading) | CL995 2026-10-21T01:24–01:39Z |
| MATH-08 | [AG] A compound formula can be renamed atomic with the same meaning, so syntactic atoms cannot identify semantic primes. | PROVED-FORMAL (agent Lean, not re-run) → OBSTRUCTION | E2 01:08:48Z; AtomicPresentation.lean |
| MATH-09 | [AG] Naming the sole rule "1" does not force {2,3,…} to be non-independent (a repeat-premise rule is a counterexample). | PROVED-FORMAL (agent Lean, not re-run) → OBSTRUCTION | E2 02:49:39Z; PrimeAxiomIndependenceAudit.lean |
| MATH-10 | [P] Only finite axiom inventories are incomplete, and only the full infinite prime inventory is complete. | REFUTED as a pair: removing one prime leaves an infinite but incomplete inventory (FixedOnePrimeBasis.lean, agent Lean) | E1 2026-10-21T00:37:30Z |
| MATH-11 | [P] Prime categories have exactly the distribution of the primes (the "fundamental theorem of mathematics"). | CONJECTURE | E1 2026-10-20T21:14:21Z |
| MATH-12 | [P] When two differently wired graphs serialize to the same number, that marks where compression happens. | HEURISTIC | E1 21:18:57Z |
| MATH-13 | [P] A proof is a halting computation; a runtime mismatch means the model missed something. | USER-AXIOM. [AG] objection: a halting program can print 2+2=5, so a correctness rule is needed. Pedro: usefulness is set by the FTE. | C2 18:01:51Z, 20:02:52Z; D2 ~14:20Z |
| MATH-14 | [P] There are only axioms and theorems; definitions are not a third kind. Axioms ≠ theorems. | USER-AXIOM | E1 00:04:17Z; E2 02:31:20Z |
| MATH-15 | [P] Rule 1 is fundamentally addition, or perhaps also multiplication. | CONJECTURE (open; conflicts with "1 is the multiplication", E2 15:34:31Z) | E2 19:40:53Z |
| MATH-16 | [P] Analytic continuation means needing more axioms. | CONJECTURE | E2 03:10:32Z |
| MATH-17 | [P] Trivial zeta zeros map to the primes. | CONJECTURE | E1 23:28:38Z; E2 03:07:33Z |
| MATH-18 | [P] The halting problem lives with the primes and incompleteness with the composites. | SUPERSEDED by Pedro: "It actually doesn't have anything to do with the halting problem" | E1 21:52:07Z; 00:23:43Z |
| MATH-19 | For a sound, effectively checkable T: T proves φ iff proof search halts, and some truths are describable but unprovable within T. | LITERATURE | D2 14:03:38Z–14:09:50Z |
| MATH-20 | Ticket sieve that reuses theorems as premises misclassifies nothing up to 10,000. Pairwise primes only first misclassifies 8. | NUMERICAL (plus an informal general argument) | E2 15:53:36Z |
| MATH-21 | [AG] Composition is symmetric under swapping primes, so composition alone cannot fix the ticket-queue order. | PROVED-INFORMAL → OBSTRUCTION | E2 15:36:25Z |
| MATH-22 | The rotation-clock sorter is correct up to 10,000 only with an imposed ¼-unit phase offset. | NUMERICAL → OBSTRUCTION to "rotation naturally sorts" | E2 16:08:29Z |
| MATH-23 | [P] The theorem-to-axiom ratio grows exponentially. | REFUTED (it grows about like ln x, per the PNT) | E2 16:00:39Z |
| MATH-24 | [P] All transcendental numbers come from π and e. | REFUTED (uncountably many transcendentals, countably many finite formulas) | E2 16:14:33Z |
| MATH-25 | [P] LLM scaling laws are ∝ 1/ln x. | REFUTED (x^−α eventually decays faster than 1/ln x) | E1 21:26:19Z |
| MATH-26 | Weil-form sum of squares as an RH proof. | OBSTRUCTION (an explicit negative remainder is left) | E2 04:13:34Z |
| MATH-27 | Quasi-RH result: no zeros with Re(s) > 7/8 (Lean-formalized, OpenAI). | LITERATURE (agent-reported; not independently verified here) | E1 23:31:23Z |
| MATH-28 | 1+1=2 ARM64 witness (MOVZ X0,#1; ADD X0,X0,#1) reaches X0=2, PC=8 in N's machine model. | PROVED-FORMAL (source-level; the checker is not proved; not run on hardware) | C2 19:44:24Z; NREPO experiments/symbolic-machine-witness-v1/ |
| MATH-29 | The endpoint pair (a,b) represents {x : a ≤ x < b}, and intersection is (max starts, min ends). | PROVED-FORMAL (N kernel, over ℕ; any total order should suffice per the agent) | C1 16:31:35Z; NREPO lib/math/endpoint-interval.n |
| MATH-30 | K4,4 (16 modifier-to-object arrows) cannot be drawn crossing-free. | LITERATURE | E1 20:50:42Z |

## Physics seeds (inputs to the FTE)

| ID | Statement | Status | Evidence |
|---|---|---|---|
| PHYS-01 | [P] One particle kind (the up quark); no mass and no charge; electrons and light are force. | USER-AXIOM (revisable: "test everything") | D1 00:07–02:01Z; D1 02:28:44Z |
| PHYS-02 | [P] Force is instantaneous and depends on distance and spin. Momentum is spin (Beyblade). | USER-AXIOM | D1 04:21:19Z; D2 13:45:38Z, 15:06:12Z |
| PHYS-03 | [P] Particles move at exactly c. | SUPERSEDED ("I don't see why there should be a speed limit") | D1 00:14:16Z; D2 13:45:38Z |
| PHYS-04 | [P] An infinite universe with infinitely many particles is preferred, with no large-scale thinning. | USER-AXIOM | C1 05:29:05Z, 05:42:38Z |
| PHYS-05 | A naive inverse-square sum over a uniform infinite universe has no unique total. | LITERATURE (Seeliger 1895) → OBSTRUCTION, given PHYS-04 | C1 05:37:29Z |
| PHYS-06 | Speed-preserving composition dv/dt = A − ((A·v)/(v·v))v keeps \|v\| constant. | PROVED-INFORMAL | D1 02:18:45Z |
| PHYS-07 | Three equal points on a ring at fixed c have an exact orbit, but it is unstable. Binary up-pair variations (2,592): no stable candidate. | NUMERICAL / PROVED-INFORMAL → REFUTED as proton models | D1 01:52:37Z, 02:02–02:04Z |
| PHYS-08 | A simple spin term vs NGC 3198 gives 81 vs 149 km/s. | NUMERICAL → REFUTED for that term | D1 04:10:47Z |
| PHYS-09 | No candidate law has matched any observation (gravity, EM, proton, galaxies). | OBSTRUCTION (current state) | D1 02:57:27Z; D2 13:23:26Z |
| PHYS-10 | [P] Neutrinos are free quarks. | CONJECTURE | D2 15:23:46Z |
| PHYS-11 | [P] Matter is a constructed pattern, which is intelligence ("game of life"); the universe is a computer. | USER-AXIOM | D2 14:18:12Z, 14:25:12Z |

## Process and meta

| ID | Statement | Status | Evidence |
|---|---|---|---|
| META-01 | [P] Elicitation happens inside delivery, and only Pedro declares elicitation done. | USER-DECISION | A 15:34:55Z; W18P n-composition-compression.answers.v6.md |
| META-02 | [P] Order of work: the pragmatic app first, with the conjecture alongside. | USER-DECISION (supersedes "Theory first", B 17:50:59Z) | S0 D1–D2 |
| META-03 | [P] Whether N splits out of the app/theorem or becomes its fundamental interface. | CONJECTURE (open: "We will see!") | S0 D3 |
| META-04 | [P] Prefer /loop over Workflow; subagents allowed. | USER-DECISION (latest of several reversals) | CLe09 2026-10-21T20:05:58Z |
| META-05 | [P] Report work only as "running effects or constructing proofs". | USER-DECISION | C1 16:01:44Z |
