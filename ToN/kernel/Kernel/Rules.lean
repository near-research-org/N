/-
  ToN/kernel/Kernel/Rules.lean — Core Kernel Module 1: Universal Inference Rules (`RuleSystem`)
                                 (General Version: Finitary, Infinitary, and Continuous Rules)

  Zero proof placeholders, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Intent & Scope (honest accounting):
    This module formalizes the one-sorted foundation `(α, RuleSystem α)` over an
    arbitrary statement/object type `α : Type u`, where an inference rule takes an
    ARBITRARY premise set `P : α → Prop` — unifying:
      • 0-premise rules (axioms & axiom schemas: `P = ∅`)
      • Finitary rules (e.g. Modus Ponens: `P = {X, X → Y}`)
      • Countably infinitary rules (e.g. the ω-rule: `P = {φ(n) | n : Nat}`)
      • Continuously / order-indexed limit rules (e.g. Archimedean rule: `P = {φ ≥ r | r < t}`)

    Main Results:
    1. Pure `RuleSystem`, `Proof`, and `Derives` over arbitrary premise sets `P : α → Prop`.
    2. Zero-Premise & Seed Necessity (`derives_iff_of_all_zeroPremise`,
       `no_proof_of_all_proper`, `not_derives_of_all_proper`):
       - A system with only 0-premise rules derives nothing outside its listed 0-premise conclusions.
       - A well-founded rule system with NO 0-premise rules derives nothing at all.
    3. Infinitary & Continuous Rules Live Natively Inside `Rule α`:
       - `omegaRule` (countably infinite premises) and `archimedeanRule`
         (continuously / order-indexed limit premises) are defined directly as
         ordinary values of type `Rule α`.
    4. Rule Redundancy & Rule Independence (`RuleSystem.without`, `Redundant`, `Independent`).
-/

import Lean.LabelAttribute

set_option autoImplicit false

/-- Certified rules available to the `law` compiler for rewriting and inference. -/
register_label_attr ton_law

/-- Oriented identities that fold a structured expression into its scalar components. -/
register_label_attr ton_fold

namespace Kernel.Rules

universe u v w

-- =====================================================================
-- 1. GENERAL INFERENCE RULES (FINITARY, INFINITARY, CONTINUOUS)
-- =====================================================================

/-- An arbitrary (finite, countably infinite, or uncountable/continuous) set of premises. -/
abbrev PremiseSet (α : Type u) : Type u := α → Prop

/-- The canonical empty premise set `∅`. -/
def EmptyPremises {α : Type u} : PremiseSet α := fun _ => False

/-- A premise set is empty if it contains no premises. -/
def IsEmptyPremises {α : Type u} (P : PremiseSet α) : Prop :=
  ∀ p, ¬ P p

/-- A premise set is nonempty if it requires at least one premise. -/
def IsNonemptyPremises {α : Type u} (P : PremiseSet α) : Prop :=
  ∃ p, P p

/-- A premise set is finite if its elements are listed by some finite `List α`. -/
def IsFinitePremises {α : Type u} (P : PremiseSet α) : Prop :=
  ∃ ps : List α, ∀ p, P p ↔ p ∈ ps

/-- A general inference rule (schema) over `α`:
    `r P c` means that in one step, rule `r` derives conclusion `c` from
    the premise set `P` (which may be empty, finite, countably infinite, or continuous). -/
abbrev Rule (α : Type u) : Type u := PremiseSet α → α → Prop

/-- A rule is 0-premise (axiomatic) if every application has empty premises. -/
def IsZeroPremise {α : Type u} (r : Rule α) : Prop :=
  ∀ P c, r P c → IsEmptyPremises P

/-- A rule is proper if every application requires at least one premise. -/
def IsProperRule {α : Type u} (r : Rule α) : Prop :=
  ∀ P c, r P c → IsNonemptyPremises P

/-- A rule is finitary if every application takes only finitely many premises. -/
def IsFinitary {α : Type u} (r : Rule α) : Prop :=
  ∀ P c, r P c → IsFinitePremises P

/-- A single axiom `a : α` serialized as a 0-premise inference rule `∅ ⊢ a`. -/
def axiomRule {α : Type u} (a : α) : Rule α :=
  fun P c => P = EmptyPremises ∧ c = a

/-- An entire axiom schema `A : α → Prop` serialized as ONE 0-premise inference rule. -/
def axiomSchemaRule {α : Type u} (A : α → Prop) : Rule α :=
  fun P c => P = EmptyPremises ∧ A c

theorem axiomRule_isZeroPremise {α : Type u} (a : α) :
    IsZeroPremise (axiomRule a) := by
  intro P c h p hp
  rw [h.1] at hp
  exact hp

theorem axiomSchemaRule_isZeroPremise {α : Type u} (A : α → Prop) :
    IsZeroPremise (axiomSchemaRule A) := by
  intro P c h p hp
  rw [h.1] at hp
  exact hp

theorem axiomRule_isFinitary {α : Type u} (a : α) :
    IsFinitary (axiomRule a) := by
  intro P c h
  refine ⟨[], fun p => ?_⟩
  rw [h.1]
  exact ⟨False.elim, fun hp => nomatch hp⟩

theorem axiomSchemaRule_isFinitary {α : Type u} (A : α → Prop) :
    IsFinitary (axiomSchemaRule A) := by
  intro P c h
  refine ⟨[], fun p => ?_⟩
  rw [h.1]
  exact ⟨False.elim, fun hp => nomatch hp⟩

theorem axiomRule_eq_schema {α : Type u} (a : α) :
    axiomRule a = axiomSchemaRule (fun c => c = a) :=
  rfl

/-- A pure inference-rule system over `α`: an indexed collection of general rules
    (finitary or infinitary), with NO separate syntactic category for axioms. -/
structure RuleSystem (α : Type u) where
  Id : Type v
  step : Id → Rule α

-- =====================================================================
-- 2. WELL-FOUNDED PROOF TREES & DERIVABILITY (ARBITRARY BRANCHING)
-- =====================================================================

/-- An explicit well-founded derivation tree in a pure `RuleSystem`.
    Branching over `P : α → Prop` may be empty, finite, countably infinite,
    or uncountable/continuous — with no universe bump. -/
inductive Proof {α : Type u} (S : RuleSystem.{u, v} α) : α → Type (max u v) where
  | step (i : S.Id) {P : PremiseSet α} {c : α}
      (h : S.step i P c)
      (sub : ∀ p, P p → Proof S p) : Proof S c

/-- `Prop`-level well-founded derivability in a pure `RuleSystem`.
    Defined inductively in `Prop` so it works cleanly for arbitrary infinite
    premise sets without requiring the Axiom of Choice. -/
inductive Derives {α : Type u} (S : RuleSystem.{u, v} α) : α → Prop where
  | step (i : S.Id) {P : PremiseSet α} {c : α}
      (h : S.step i P c)
      (sub : ∀ p, P p → Derives S p) : Derives S c

/-- Every explicit proof tree witnesses `Prop`-level derivability (constructive, zero axioms). -/
theorem derives_of_proof {α : Type u} {S : RuleSystem.{u, v} α} :
    ∀ {c : α}, Proof S c → Derives S c
  | _, .step i h sub => .step i h (fun p hp => derives_of_proof (sub p hp))

/-- Conversely, `Derives S c` yields an explicit proof tree (uses `Classical.choice`
    to simultaneously select one proof tree for every premise in an infinite premise set). -/
theorem nonempty_proof_of_derives {α : Type u} {S : RuleSystem.{u, v} α} {c : α}
    (hd : Derives S c) : Nonempty (Proof S c) := by
  induction hd with
  | step i h _ ih =>
      exact ⟨.step i h (fun p hp => Classical.choice (ih p hp))⟩

theorem derives_iff_nonempty_proof {α : Type u} (S : RuleSystem.{u, v} α) (c : α) :
    Derives S c ↔ Nonempty (Proof S c) :=
  ⟨nonempty_proof_of_derives, fun ⟨π⟩ => derives_of_proof π⟩

-- =====================================================================
-- 3. ZERO-PREMISE & SEED NECESSITY (GENERAL)
-- =====================================================================

/-- If every rule in `S` is 0-premise, then `Derives S c` holds iff some
    0-premise rule in `S` directly licenses `c` from an empty premise set. -/
theorem derives_iff_of_all_zeroPremise {α : Type u} (S : RuleSystem.{u, v} α)
    (hzero : ∀ i : S.Id, IsZeroPremise (S.step i)) (c : α) :
    Derives S c ↔ ∃ i : S.Id, ∃ P : PremiseSet α, IsEmptyPremises P ∧ S.step i P c := by
  constructor
  · intro hd
    cases hd with
    | step i h _ => exact ⟨i, _, hzero i _ _ h, h⟩
  · rintro ⟨i, P, hempty, h⟩
    exact Derives.step i h (fun p hp => False.elim (hempty p hp))

/-- Even allowing arbitrary infinitary/continuous rules, a well-founded rule system
    with NO 0-premise rules has no proof tree for any formula. -/
theorem no_proof_of_all_proper {α : Type u} (S : RuleSystem.{u, v} α)
    (hprop : ∀ i : S.Id, IsProperRule (S.step i)) :
    ∀ {c : α}, Proof S c → False
  | _, .step i h sub =>
      let ⟨p, hp⟩ := hprop i _ _ h
      no_proof_of_all_proper S hprop (sub p hp)

/-- A well-founded rule system with NO 0-premise rules derives nothing at all. -/
theorem not_derives_of_all_proper {α : Type u} (S : RuleSystem.{u, v} α)
    (hprop : ∀ i : S.Id, IsProperRule (S.step i)) (c : α) :
    ¬ Derives S c := by
  intro hd
  induction hd with
  | step i h _ ih =>
      rcases hprop i _ _ h with ⟨p, hp⟩
      exact ih p hp

-- =====================================================================
-- 4. INFINITARY & CONTINUOUS RULES LIVE NATIVELY IN `Rule α`
-- =====================================================================

/-- Countably infinitary ω-rule: from `{inst n | n : Nat}`, derive `univ`. -/
def omegaRule {α : Type u} (inst : Nat → α) (univ : α) : Rule α :=
  fun P c => P = (fun p => ∃ n : Nat, p = inst n) ∧ c = univ

theorem omegaRule_isProper {α : Type u} (inst : Nat → α) (univ : α) :
    IsProperRule (omegaRule inst univ) := by
  rintro P c ⟨rfl, _⟩
  exact ⟨inst 0, 0, rfl⟩

/-- Order-indexed / continuous Archimedean (limit) rule over any truth-value type `T`
    with strict order `lt` (e.g., `T = ℝ` or `[0, 1]`):
    from `{atLeast φ r | lt r t}`, derive `atLeast φ t`. -/
def archimedeanRule {Φ : Type u} {T : Type w}
    (lt : T → T → Prop) (atLeast : Φ → T → Φ) : Rule Φ :=
  fun P c => ∃ (φ : Φ) (t : T),
    P = (fun p => ∃ r : T, lt r t ∧ p = atLeast φ r) ∧ c = atLeast φ t

theorem archimedeanRule_isProper_of_no_min {Φ : Type u} {T : Type w}
    {lt : T → T → Prop} (hnoMin : ∀ t : T, ∃ r : T, lt r t)
    (atLeast : Φ → T → Φ) :
    IsProperRule (archimedeanRule lt atLeast) := by
  rintro P c ⟨φ, t, rfl, _⟩
  rcases hnoMin t with ⟨r, hrt⟩
  exact ⟨atLeast φ r, r, hrt, rfl⟩

-- =====================================================================
-- 5. RULE REDUNDANCY & INDEPENDENCE
-- =====================================================================

/-- Remove rule `i` from a rule system `S`. -/
def RuleSystem.without {α : Type u} (S : RuleSystem.{u, v} α) (i : S.Id) :
    RuleSystem.{u, v} α where
  Id := { j : S.Id // j ≠ i }
  step j := S.step j.val

/-- Monotonicity: removing a rule can never add new derivable conclusions. -/
theorem derives_of_without {α : Type u} {S : RuleSystem.{u, v} α} {i : S.Id} {c : α}
    (h : Derives (S.without i) c) : Derives S c := by
  induction h with
  | step j hstep _ ih => exact .step j.val hstep ih

/-- Rule `i` is redundant (admissible / eliminable) in `S` if removing `i`
    preserves every derivable conclusion of `S`. -/
def Redundant {α : Type u} (S : RuleSystem.{u, v} α) (i : S.Id) : Prop :=
  ∀ c, Derives S c → Derives (S.without i) c

/-- Rule `i` is independent (irreducible) in `S` if some conclusion derivable
    in `S` is no longer derivable once `i` is removed. -/
def Independent {α : Type u} (S : RuleSystem.{u, v} α) (i : S.Id) : Prop :=
  ∃ c, Derives S c ∧ ¬ Derives (S.without i) c

theorem not_redundant_of_independent {α : Type u} {S : RuleSystem.{u, v} α} {i : S.Id}
    (h : Independent S i) : ¬ Redundant S i := by
  rcases h with ⟨c, hc, hnot⟩
  intro hred
  exact hnot (hred c hc)

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms axiomRule_isZeroPremise
#print axioms axiomSchemaRule_isZeroPremise
#print axioms axiomRule_isFinitary
#print axioms axiomSchemaRule_isFinitary
#print axioms axiomRule_eq_schema
#print axioms derives_of_proof
#print axioms nonempty_proof_of_derives
#print axioms derives_iff_nonempty_proof
#print axioms derives_iff_of_all_zeroPremise
#print axioms no_proof_of_all_proper
#print axioms not_derives_of_all_proper
#print axioms omegaRule_isProper
#print axioms archimedeanRule_isProper_of_no_min
#print axioms derives_of_without
#print axioms not_redundant_of_independent

end Kernel.Rules
