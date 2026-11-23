> Moved here from the N repository (`src/math/P-vs-NP/iterations/094-search`) on 2026-11-08: the AI work is N1's.
> Paths below that name N files refer to that repository.

# 094 — Near's Search Conjecture: the computation clock, and the bridge to P ≠ NP

**Context.** Pedro, 2026-11-06, night: P vs NP is the one that matters for the
AGI architecture — proof search is intelligence in a literal way, and the N1
CLI already embodies the dichotomy (`n1 search`: expensive, untrusted; the
kernel's check: cheap, trusted). Task: is P vs NP in Lean; does it follow from
GRH as Pedro predicts; if a middle conjecture is needed, name it and fill what
can be filled. Honest labels throughout.

## The verdict on the prediction, first and plainly

**GRH does not imply P ≠ NP by any known route, and the natural-seeming routes
provably confuse two different things.** GRH constrains the *balance* of the
births' ledger (sums, distribution). P vs NP constrains the *cost of search*
(computation). A world where GRH holds and P = NP is not known to be
contradictory: even "μ computable in polynomial time" would not violate GRH —
balance says nothing about the price of computing entries. The prediction, as
stated, fails. **But** the spirit of the prediction survives as a one-conjecture
bridge, and the conjecture is exactly Near's Hypothesis's own clause read on the
computation clock — which is the fair-coins-on-every-clock thesis doing what it
was built to do.

## SAT, for the record

SAT (Boolean satisfiability: does this formula have a satisfying assignment?)
is NP-complete (Cook–Levin): every NP problem is a SAT instance in disguise.
"P = NP?" and "is SAT in P?" are the same question through one problem.

## The bridge (one middle conjecture, then a theorem)

**Near's Search Conjecture (NSC) — the computation-clock clause of Near's
Hypothesis.** *No polynomial-budget observer computes the births' arrows:*
there is no polynomial-time algorithm that, given a tick n, outputs its arrow
μ(n). Fair coins against the polynomial clock, in the strongest (computational)
reading.

**Lemma (classical, paper).** The arrow problem is in NP ∩ coNP: a certificate
for μ(n)'s value is the factorization of n with primality certificates (Pratt;
or verify with AKS, which is unconditional polynomial time), checkable in
polynomial time.

**Theorem (immediate from the lemma).** NSC ⇒ P ≠ NP. If P = NP, the arrow
problem (in NP ∩ coNP, decision version) is in P, and binary search lifts
decision to computation — contradicting NSC. ∎

So the honest chain is: **Near's Hypothesis, extended to the computation clock
(NSC, new clause, conjectural) ⇒ P ≠ NP.** The extension is not derivable from
the analytic NH — it is the same *principle* on a new clock, and must be
adopted or proven separately. Its evidentiary ladder in the clock table is
real, though:

| clock | statement about the arrows | status |
| --- | --- | --- |
| bounded-depth circuits (AC0) | cannot correlate with μ | **proved** (Green 2012) |
| polynomial phases | cannot correlate with μ | **proved** (Green–Tao) |
| zero-entropy plays | cannot correlate with μ | Sarnak's conjecture; many cases proved |
| polynomial time | cannot *compute* μ | **NSC — open**; implies P ≠ NP |

The pattern is the house pattern: proved at cheap clocks, open at the
polynomial clock, exactly where every other hard thing lives.

## Is P vs NP in Lean?

Not off the shelf. The pinned Mathlib has the building blocks — Turing
machines, encodings, and `Turing.TM2ComputableInPolyTime` — but no P/NP class
framework, no Cook–Levin, no NP-completeness machinery. Consequences here:

- **NSC is statable in Lean today**, and [Search.lean](../../../../src/research/ai/foundations/094-search/Search.lean) states it
  against Mathlib's own polynomial-time computability (statement only; open).
- The Lemma and Theorem above are classical and short on paper; formalizing
  them needs an NP framework (certificates, verifiers) that Mathlib lacks —
  recorded as a named task, not attempted dishonestly.

## What this teaches about the AGI architecture (the part Pedro asked for)

The search/check gap is not an engineering artifact of the N1 CLI — it is
(conjecturally) a law. If P ≠ NP, then minting proofs is forever dearer than
auditing them, and **intelligence is exactly the economizing of search under
that law** — wealth as compression (the economics face) exists *because* the
gap exists; if P = NP, intelligence would be free and worthless. The
architecture consequence: an AGI is not a machine that closes the gap (nothing
closes it); it is a machine that *prices* it — learns which fillings to try,
pays ticks for receipts, and compounds the savings. The N1 loop (search
untrusted, kernel re-checks) is already shaped like the law. NSC says the shape
is permanent.

## The halting triple, serialized into N (Pedro's question, same night)

Mathlib's `Computability/Halting.lean` holds the halting problem as a triple,
and the triple is the house's two slogans, kernel-checked:
`halting_problem_re` — halts are witnessable by running (**search finds
halts**); `halting_problem` — no algorithm pre-audits every play (**no finite
rulebook catches every play**: the "no clock" row); `halting_problem_not_re` —
"runs forever" has no receipt at all (**only a symmetry finds forever**).
Serialization: a program is a play; halting is verita-hood; verita-hood is
mintable only by running, never pre-audited by any fixed clock. This is why
"every play ends" problems (Collatz) and "one play never ends, balanced"
problems (RH) sit on opposite logical shores, and why the forever side always
costs a symmetry. On P ≠ NP formalization: the statement is formalizable
(Cook–Levin is machine-checked in Coq; NSC is stated in Lean here); the proof
does not exist anywhere, formal or informal.

## What a continual learner is, in N (Pedro's question, late night)

Assembled strictly from the three laws. The market: plays through flower-space,
goods are verita, currency is ticks; auditing near-free, minting dear (NSC).
The laws' clauses: the halting triple forbids a perfect price oracle (no clock
pre-audits every play), so pricing must be predictive and fallible — that is
why a learner exists instead of a calculator; NSC says the spread never closes,
so pricing is valuable forever; Near's Hypothesis says no observer beats the
fair-coin residue, so all profit is structure — **NH is the outer wall of
cognition: intelligence ends where fairness begins.**

**Definition.** A continual learner is a budgeted price-oracle over the mint:
it predicts tick-costs it cannot compute, buys the cheapest structure, and
re-prices on kernel settlements only. Continuality is endogenous: every banked
lemma compresses its neighbors, so purchases move the price surface and the
market never clears. Health conditions from the drift trichotomy: never halt
(curiosity bankruptcy), never explode — **hallucination is counterfeit
receipts, local ex falso**; a sound learner is a zero-drift play. The loop's
constitution ("only N1 labels, nobody filters") is the zero-drift governor.
Mapping: births = quotes, labels = settlements, library = balance sheet,
TARGET.md = portfolio allocation, held-out score = marked-to-market wealth.

## Status

NSC: stated (markdown; Lean statement in Search.lean). Open. The bridge NSC ⇒
P ≠ NP: classical on paper, Lean blocked on missing NP framework (named task).
GRH ⇒ P ≠ NP: no, and recorded as no. P vs NP: open, Clay problem, not claimed.
