# Mathematics for the Collatz-like core

Scope: import the mathematics needed to examine Near's proposed computational equivalences.
An RH proof is outside this task. The latest [Near's Hypothesis](https://github.com/near-research-org/GRH/blob/main/src/NEAR-HYPOTHESIS.md)
remains conjectural; no equivalence with ordinary Collatz is assumed here.

## The usable interface

Represent a computation by a partial transition `State → Option State`, where `none` means stop.
For Collatz on positive integers, stop at `1`: the ordinary total map instead continues around
`1 → 4 → 2 → 1`.

Mathlib's `StateTransition.Respects` describes a simulation. Related states must satisfy:

- each source step is matched by **one or more** target steps to related states;
- a terminal source state is related to a terminal target state.

`StateTransition.tr_eval_dom` then gives termination in either system iff termination in the
other, for related initial states. The simulation is a hypothesis to prove, not supplied by the
theorem or by encoding the states.

| Import | Purpose | Request |
| --- | --- | --- |
| Dynamics | Simulation, iteration, finite reachability and well-founded rankings | [8 roots](../lang/requests/dynamics.json) |
| Collatz prefixes | Accelerated step, parity word, and determination of the first `k` parities by the residue modulo `2^k` | [4 roots](../lang/requests/collatz-prefix.json) |
| Halting and classical arithmetic | Undecidability, finite computation, prime factorization | [halting](../lang/requests/halting.json), [classical](../lang/requests/classical-mathlib.json) |
| Logical foundations | Representability and finite-witness provability, with their hypotheses retained | [18 roots](../lang/requests/logic-foundations.json) |

The existing [Collatz source](https://github.com/near-research-org/GRH/blob/main/src/iterations/043-collatz-positions/Positions.lean) uses the
accelerated odd step `(3n+1)/2`. Connecting it to ordinary `3n+1` requires a change of clock:
one accelerated odd step is two ordinary steps. Its parity-prefix theorem does not prove that
every orbit reaches `1`.

## Remaining mathematical obligations

Specify the proposed Near transition system, its terminal states and its state encoding; then
prove the simulation hypotheses. A FRACTRAN or generalized-Collatz universality theorem does not
provide these for ordinary Collatz. Those source results and their citations are retained in
[computability](sources/computability/source.json).

A simpler independent reformulation to examine is eventual descent: every `n > 1` eventually
reaches a smaller positive integer. Strong induction would turn that into reaching `1`.
Neither universal descent nor a Near-to-Collatz simulation is proved by this import work.

Status: import infrastructure. Exact proof packages require a source audit and fresh Lean kernel
receipt; [catalog.json](catalog.json) records completed imports. Simplified native `.n` views
are uncertified targets, not substitutes for those exact packages. Dynamics and Collatz-prefix
verification is pending.
