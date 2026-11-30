# Rules (`kernel/Rules.lean`)

> **Core claim:** Axioms are not a separate ontological species from inference rules — every axiom (and axiom schema) is just a **0-premise inference rule**. The converse is strictly false.

---

## The Problem It Dissolves
Classical logic splits foundations into two primitives: a bag of static **axioms** ("things assumed true") and a separate bag of **inference rules** ("ways to step from truths to truths"). That split hides what actually drives derivation.

---

## What `kernel/Rules.lean` Proves

All theorems are proved in pure Lean 4.34.1 core (`namespace Kernel.Rules`, zero `sorry`, zero custom axioms):

1. **One Unified Object (`Rule` & `RuleSystem`):**
   * A general inference rule has type `Rule α := PremiseSet α → α → Prop` (where `PremiseSet α := α → Prop`).
   * This single definition covers 0-premise axioms (`axiomRule`, `axiomSchemaRule`), finite-premise rules (`IsFinitary`, e.g. `modusPonens`), countably infinite rules (`omegaRule`), and continuous/order-indexed rules (`archimedeanRule`).
2. **Exact Dissolution of Axioms into Rules:**
   * `toHilbert_toPure` / `toPure_toHilbert`: exact 1-to-1 bijection between Hilbert-style proof trees (axioms + rules) and pure-rule proof trees (0 axioms, rules only).
   * `hilbertDerives_iff_derives` & `hilbertDerives_iff_schemaDerives`: exact derivability equivalence (with either one rule per axiom or a single collapsed schema rule).
3. **Strict Asymmetry (Lewis Carroll's Tortoise vs. Achilles):**
   * `derives_iff_of_all_zeroPremise`: if every rule is 0-premise, nothing beyond the listed conclusions can ever be derived.
   * `tortoise_cannot_derive` vs. `achilles_derives`: encoding Modus Ponens as a static axiom `P → (P → Q) → Q` never derives `Q` without a genuine multi-premise rule — axioms dissolve into rules, but proper rules **cannot** dissolve into axioms.
4. **Honest Boundary — Seed Necessity:**
   * `no_proof_of_all_proper` / `not_derives_of_all_proper`: if *every* rule requires at least one premise, the derivable set is empty. Dissolution removes the *primitive* category "axiom", not the structural need for at least one 0-premise entry rule.
5. **Hypothetical Cut & Rule Independence:**
   * `derivesFrom_trans`: compositional cut elimination for hypothetical derivations.
   * `Redundant`, `Independent`, `DerivableRule`, `redundant_of_derivableRule`: exact toolkit used in `tests/faq/math/Godel.lean`, `tests/faq/math/Halting.lean`, and `tests/faq/math/E.lean` to prove which rules are genuinely necessary.
