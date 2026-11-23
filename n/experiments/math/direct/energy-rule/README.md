# Proposal: Isomorphism with an energy ledger and a conservation law

A candidate change to the rule, written at Pedro's request on 2026-11-10. It is
a proposal: `FTN.lean` and `N.Isomorphism` are unchanged, and nothing here is
adopted. No RH proof is claimed.

## The proposed rule (`N.IsomorphismE` in `EnergyRule.lean`)

Each tick appends the same time, spin, force and phase as `N.Isomorphism`, plus
an energy ledger:

- count: grows by the spin with itself;
- pairs: grows by the spin against the force so far.

The tick is allowed only if the pairs stay within a budget. That premise is the
conservation law.

## Lean-checked (standard axioms only)

- `reachable_eq`: every list the rule reaches is the arithmetic history, ledger
  included.
- `energy_ledger`: force² = count + 2·pairs.
- `conserved`: the law holds at every tick of every reachable list.
- `live_iff`: the rule reaches every length exactly when the arithmetic pairs
  obey the budget.
- `RH_of_live`: if for every ε > 0 there is a C such that the rule with budget
  C·t^(1+2ε) reaches every length, the Riemann Hypothesis follows.

`RHEnergyRule.lean` is the RH target through this rule. The case ε ≥ 1/2 is
proved. It is expected to fail with exactly one goal, for 0 < ε < 1/2:

    ∃ C, ∀ n, ∃ h, N.IsomorphismE 1 (fun t => C * t ^ (1 + 2 * ε)) h ∧ h.length = n

By `live_iff` this is equivalent to the existing open goal. Putting the law in
the rule moves the gap from "the force is bounded" to "the rule never gets
stuck"; it does not make it smaller.

## Numerics

`energy.py` → `energy-results.txt`: up to time 10⁷ the pairs per unit time stay
between −0.31 and −0.15, and the births (each −1) offset the composites' total
to within the force.

Build order: after `n/experiments/math/direct/staircase` (`WalkLawBridge`, `Alignment`)
and `src/math/GRH/Statements`, compile `EnergyRule.lean`, then `RHEnergyRule.lean`.
