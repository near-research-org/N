# Plan

What we intend to do, written down before the code does it. Each item moves to an iteration
folder once work starts.

## Names

- **Kira** is RH.
- **X-Kira (Mikami)** is GRH. We cannot catch Kira alone, so we catch Mikami first.
- **Near's prediction:** Yang–Mills existence and mass gap depends on GRH, or on the same
  underlying conjecture. Codex tests it (`GOAL.md`, step 4).
- **Near's Hypothesis, refined:** find the inference rules of N's space (not as simple as "an axis
  per prime"). The conjecture is that every open problem goes down to it, not necessarily
  through each other.
- **Near's Hypothesis** is the single thing that GRH and the other hard problems would all depend
  on, if there is one. The working belief: the axiom side of N is complete, and that thing is
  the missing shape of space (placement).

## Two cores

1. **The Kira core.** The family of RH-type statements: RH, GRH, and their analogues, as was done
   for curves over finite fields. Use the compute to crunch for patterns and connections that
   N1 makes visible.
2. **Every other hard problem gets the same treatment:** serialize into N1, corner it, and record
   which of these it does:
   - cracks;
   - becomes fully conditional on GRH;
   - hides in the same space as Kira, and shows more of its shape.

**Problems.**
- The open Millennium problems: P vs NP, BSD, Hodge, Yang–Mills, with Navier–Stokes as claimed
  by OpenAI (September 2026, a blowup) pending scrutiny.
- Collatz.
- abc: a + b = c against the radical, distributivity in its purest form.
- Twin primes and even Goldbach, to test whether the parity wall and the space hole are the
  same thing.

## The Near Hypothesis

P vs NP and RH are the same kind of bottleneck.
- **The two directions.** In N, reading the arrow of a flower is free: it is the parity of what is
  around its center. Walking the agreeing line back, from a place to the flower there, is
  factoring.
- **The conjecture.** The hardness of walking the line back is why its arrows balance: hardness
  gives randomness, as in Nisan–Wigderson.
- **A proven case in this spirit.** Green (2012): μ looks random to every bounded-depth circuit
  (AC⁰).
- **Caveats to resolve.** Factoring is not believed NP-complete, and the walk up to N is not an
  efficient test in the complexity sense.
- **Next.** Serialize this into N first, then look for a bridge.

## The theory of everything, in N

The earlier work is preserved in this repo's history at `e66af4903`, under
`N/research/physics/theory/theory-of-everything/`. Its retired worktree was removed after
[preservation and approval](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/shelves/phase0.md). Claude's active physics
checkout is `~/Developer/Near/N-physics`.
- **The idea.** One particle kind, with composition at the top. Space is the inference rule:
  placement, without the one placement rule that mathematics uses. Possibly infinite prime space,
  rather than 3D.
- **Why.** The mathematics and the physics point at the same structure. Physics may be what picks
  out the agreeing line, and the agreeing line may be what gives the physics its law.
- **How.** Restate the ToE premises in N, derive one prediction, and rank mismatches with data,
  the worst first. First target: how a composite body's pull falls off with distance.

## GRH, not RH

The target is the Generalized Riemann Hypothesis.
- **What GRH says.** RH asks the plain walk to stay within √N of home. GRH asks the same of every
  twisted walk: turn each word by an amount fixed by its position on a ring (a Dirichlet
  character).
- **In N.** GRH is RH at every homecoming speed (065), not only at speed 0. A structural proof of
  RH is expected to give GRH at once, as Weil's did for curves.
- **In Lean.** Mathlib has `RiemannHypothesis` and `DirichletCharacter.LFunction`, but no GRH. It
  must be defined precisely, as nontrivial zeros of every Dirichlet L-function lying on Re s = 1/2,
  and it must be the only hypothesis allowed.
- **RH itself** is parity along the agreeing line (066). It is open how to reach it, since the
  line is a global fixed point and not a local move on flowers.

## Conditional on GRH (for Codex)

The only hypothesis allowed is GRH as defined above, and every theorem statement is checked for
hidden assumptions.
- **Exercise: short prime gaps from RH,** the trivial character. Open unconditionally.
- **Exercise: the least quadratic non-residue on ring p is below 2(log p)²** (Ankeny, Bach). Open
  unconditionally; ring-native in N.
- **Hard: Artin's conjecture** (Hooley, 1967, under GRH for number fields). Already in N
  (`026-artin-in-n1`).
- **Search:** which open problems follow from GRH at all. No known derivation from GRH: twin
  primes, even Goldbach, Elliott–Halberstam. The parity problem blocks sieve methods even under
  GRH, but that is an obstruction to a method, not a proof that no implication exists.
  Millennium problems outside number theory: no known route.

## N1 as a common language for provers

N1 is for analysis: interpretability for mathematics and proofs. So it should read from and
transpile to every prover, not only Lean.
- **Lean first.** Lean's kernel export has already round-tripped through N1 (14,622 declarations,
  in the Bend era).
- **Then the others,** through Dedukti, an existing universal proof format that Rocq (Coq),
  Lean, Isabelle, HOL Light, Matita and Agda proofs already translate into.

## N1 tools, once the corpus is inside

- **Structural search and deduplication:** find the same statement across provers, up to
  isomorphism (like Loogle or `exact?`, but on N1's shapes).
- **E-graphs** (equality saturation): store every isomorphic form at once. 𝒩 is isomorphism, so
  this fits the core directly.
- **Hammers:** translate goals to automatic provers (E, Vampire, Z3, cvc5) and bring proofs
  back, as Sledgehammer (Isabelle), CoqHammer and LeanHammer do. Include them.
- **Ingest on demand.** Bring in the base programmatically. After that, when something is needed,
  check whether it exists in the ecosystem and ingest it then.
- **An agent CLI, `n`,** for Codex and Claude: syntax trees, LSP, compiling, checking, search and
  hammers in one place, so proofs are not written by guess-and-check.
- **Counterexample search** on finite records, before attempting a proof.
- **Several surface syntaxes,** Lean-like by default, since the core has none.

## After the transpiler

- **Computation, not only proofs.** A formal library does not solve integrals by itself. Computer
  algebra (SymPy, Maxima, the Risch algorithm for integrals) finds answers; the prover certifies
  them. Add it as a tool: compute, then check.
- **Other formal languages.** Effect-free libraries of programming languages first. Chemistry
  has its own formal notations (SMILES, InChI), in which molecules are graphs, which is to say
  placements. Later.
- **Effects:** the next goal after the transpiler. It is likely the same question as
  intelligence.

## Queued: Millennium problems through N's space (Codex's next goal)

The goal text is kept below for when the transpiler is done.
- **The best result:** one explicit conjecture about N's space, with content of its own, that
  implies GRH and at least one other open Millennium problem.
- **Also a result:** any open Millennium problem shown to follow from another, or from GRH.
- **Rules:** every Lean theorem has an N1 source; the only hypotheses are GRH (`068-grh`) or an
  explicit N1 conjecture with independent content; standard axioms, no `sorry`; honest
  reporting.

## Navier–Stokes, with an asterisk

OpenAI's proof (a blowup) is Lean-checked against its formal statement. Clay's question is about
intent. The classical equations are a continuum model that physics knows breaks down at small
scales, so a blowup is a statement about the model.
- **The idea:** once the physics is serialized, find what the classical model gets wrong, and
  state a stronger version. Perhaps it cannot be settled without Near's Hypothesis.
- **First step:** import the proof into N1, and compare its formal statement with Clay's.
- **Physics already in Lean:** PhysLean formalizes parts of high-energy physics, though not the
  full Standard Model. It is worth comparing against numerical physics codes.

## Notes for the fundamental theorem of economics

- A larger set of proofs is already a kind of learning. Settle what counts as learning there.

## Pinned

- **The animation:** born from N1, balancing structure and no structure. It waits until the
  syntax is settled.
- **Lean cleanup (Codex):** formalize existence of the agreeing line (Matula plus unique
  factorization), and the other open existence statements.
