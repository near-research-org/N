# Gödel (`ToN/math/Godel.lean`)

> **Core claim:** Gödel incompleteness is not a mysterious defect of truth — it is the exact price of restricting inference to **finitary** rules over an infinite domain ($\mathbb{N}$). Allowing the infinitary $\omega$-rule inside `Kernel.Rules.RuleSystem` makes arithmetic sound, consistent, and **100% complete**.

---

## The Problem It Dissolves
In classical foundations, Gödel's First Incompleteness Theorem says no consistent, effectively enumerable (finitary) axiom system can decide every true statement of arithmetic. That makes truth look permanently fractured from provability.

---

## What `ToN/math/Godel.lean` Proves

Built directly on `import Kernel.Rules` (`namespace ToN.Math.Godel`, zero proof placeholders, zero external libraries):

1. **Full First-Order Arithmetic as a Pure Rule System (`paOmega`):**
   * Formalizes first-order arithmetic (`0, S, +, ×, =, ¬, ∧, ∀` with de Bruijn indices) as an 8-rule `Kernel.Rules.RuleSystem`: 7 finitary rules plus 1 infinitary $\omega$-rule (`∀ n : Nat, φ(n) ⊢ ∀ x, φ(x)`).
2. **Soundness & Consistency:**
   * `paOmega_sound`: every derivable sentence is true in $\mathbb{N}$.
   * `paOmega_consistent` & `paOmega_no_contradiction`: never derives `⊥` or both `φ` and `¬φ`.
3. **Exact Completeness (The Gödel Antidote):**
   * `paOmega_complete`, `paOmega_iff_trueInNat`, `paOmega_negation_complete`: a sentence is derivable in `paOmega` **if and only if** it is true in $\mathbb{N}$; every sentence is decided (`φ` or `¬φ`).
4. **Honest Boundary — The Exact Price Paid:**
   * `paOmega_nonOmega_isFinitary` & `paOmega_omega_not_finitary`: the other 7 rules are finitary, while `.omega` is genuinely infinitary.
   * `paOmega_omega_independent`: proves `Kernel.Rules.Independent paOmega .omega` — removing the infinitary $\omega$-rule strictly breaks completeness.
   * **Takeaway:** You don't cheat Gödel for free; you expose the exact trade-off. Finitary rules are computable but incomplete; infinitary rules are complete (exact match with truth) but non-computable.
