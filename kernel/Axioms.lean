/-
  kernel/Axioms.lean — Step 1 of the Foundation: Axioms as 0-Premise Inference Rules
                     (General Version: Finitary, Infinitary, and Continuous Rules)

  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Intent & Scope (honest accounting):
    This module formalizes the one-sorted foundation `(α, RuleSystem α)` over an
    arbitrary statement/object type `α : Type u`, where an inference rule takes an
    ARBITRARY premise set `P : α → Prop` — unifying:
      • 0-premise rules (axioms & axiom schemas: `P = ∅`)
      • Finitary rules (e.g. Modus Ponens: `P = {X, X → Y}`)
      • Countably infinitary rules (e.g. the ω-rule: `P = {φ(n) | n : Nat}`)
      • Continuously / order-indexed limit rules (e.g. Archimedean rule: `P = {φ ≥ r | r < t}`)

    Main Results:
    1. Axiom Serialization (Exact Proof-Tree Bijection + Prop Equivalence):
       - Every axiom `a : α` is a 0-premise rule (`axiomRule a`), and every axiom
         schema `A : α → Prop` is a single 0-premise rule (`axiomSchemaRule A`).
       - `toHilbert_toPure` and `toPure_toHilbert` prove a bijection between
         explicit Hilbert proof trees and serialized pure rule proof trees —
         holding uniformly for finitary AND infinitary rule systems.
       - `hilbertDerives_iff_derives` and `hilbertDerives_iff_schemaDerives`
         give exact derivability equivalence with zero axioms.

    2. Strict Asymmetry (Lewis Carroll's Tortoise vs. Achilles):
       - General (`derives_iff_of_all_zeroPremise`): a system with only 0-premise
         rules derives nothing outside its listed 0-premise conclusions.
       - Concrete (`tortoise_cannot_derive` vs. `achilles_derives`): even with `P`
         and EVERY implication `X → Y` in the entire language as axioms, no `Q`
         is derivable without a ≥1-premise rule; adding `modusPonens` derives `Q`.

    3. Base-Case / Seed Necessity (`no_proof_of_all_proper`, `not_derives_of_all_proper`):
       - Even allowing arbitrary infinitary/continuous rules, any well-founded
         rule system with NO 0-premise rules derives nothing at all.

    4. Infinitary & Continuous Rules Live Natively Inside `Rule α`:
       - `omegaRule` (countably infinite premises) and `archimedeanRule`
         (continuously / order-indexed limit premises) are defined directly as
         ordinary values of type `Rule α`, with `IsProperRule` proved for `omegaRule`
         (and for `archimedeanRule` whenever `t` is approached from below).

    5. Hypothetical Derivations, Cut, Rule Redundancy & Rule Independence:
       - `DerivesFrom`, `derivesFrom_trans`, `Redundant`, `Independent`,
         `DerivableRule`, and `redundant_of_derivableRule` — all for arbitrary
         (finitary or infinitary) rule systems.

  Explicit Remaining Boundaries (transparent, zero hidden assumptions):
    1. Well-founded derivations: `Proof` and `Derives` are inductive (no circular
       non-well-founded proofs `A ← A ← A ← …`).
    2. Set-valued premises: `P : α → Prop` abstracts away premise order and
       multiplicity. Substructural / linear / hypothesis-discharging systems fit
       by instantiating `α` as sequents (`Γ ⊢ φ`).
    3. Choice for infinitary proof-tree extraction: `Proof S c → Derives S c` is
       constructive (zero axioms), while the converse `Derives S c → Nonempty (Proof S c)`
       for arbitrary infinite premise sets uses `Classical.choice` to simultaneously
       pick one proof tree per premise.
-/

set_option autoImplicit false

namespace Kernel.Axioms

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
-- 3. HILBERT SYSTEMS & EXACT AXIOM SERIALIZATION (GENERAL)
-- =====================================================================

/-- A traditional Hilbert-style system with SEPARATE axioms and (general) inference rules. -/
structure HilbertSystem (α : Type u) where
  AxId : Type v
  ax : AxId → α
  RuleId : Type v
  step : RuleId → Rule α

/-- An explicit well-founded derivation tree in a Hilbert system. -/
inductive HilbertProof {α : Type u} (H : HilbertSystem.{u, v} α) : α → Type (max u v) where
  | ax (a : H.AxId) : HilbertProof H (H.ax a)
  | rule (r : H.RuleId) {P : PremiseSet α} {c : α}
      (h : H.step r P c)
      (sub : ∀ p, P p → HilbertProof H p) : HilbertProof H c

/-- `Prop`-level derivability in a Hilbert system. -/
inductive HilbertDerives {α : Type u} (H : HilbertSystem.{u, v} α) : α → Prop where
  | ax (a : H.AxId) : HilbertDerives H (H.ax a)
  | rule (r : H.RuleId) {P : PremiseSet α} {c : α}
      (h : H.step r P c)
      (sub : ∀ p, P p → HilbertDerives H p) : HilbertDerives H c

/-- Serialize every axiom of `H` into a 0-premise inference rule (`Sum.inl`),
    keeping every (finitary or infinitary) inference rule intact (`Sum.inr`). -/
def HilbertSystem.toRuleSystem {α : Type u} (H : HilbertSystem.{u, v} α) :
    RuleSystem.{u, v} α where
  Id := Sum H.AxId H.RuleId
  step
    | Sum.inl a => axiomRule (H.ax a)
    | Sum.inr r => H.step r

/-- Forward map: translate any Hilbert proof tree into a pure rule proof tree. -/
def HilbertProof.toPure {α : Type u} {H : HilbertSystem.{u, v} α} :
    ∀ {c : α}, HilbertProof H c → Proof H.toRuleSystem c
  | _, .ax a =>
      Proof.step (S := H.toRuleSystem) (Sum.inl a) ⟨rfl, rfl⟩ (fun _ hp => False.elim hp)
  | _, .rule r h sub =>
      Proof.step (S := H.toRuleSystem) (Sum.inr r) h (fun p hp => (sub p hp).toPure)

/-- Inverse map: recover the exact Hilbert proof tree from a serialized pure proof tree. -/
def Proof.toHilbert {α : Type u} {H : HilbertSystem.{u, v} α} :
    ∀ {c : α}, Proof H.toRuleSystem c → HilbertProof H c
  | _, .step i h sub =>
      match i, h, sub with
      | Sum.inl a, h', _ => h'.2 ▸ HilbertProof.ax a
      | Sum.inr r, h', sub' => .rule r h' (fun p hp => (sub' p hp).toHilbert)

/-- **Theorem 1a (Left Inverse — Proof-Tree Bijection):**
    `toHilbert ∘ toPure = id` on all (finitary or infinitary) proof trees. -/
theorem toHilbert_toPure {α : Type u} {H : HilbertSystem.{u, v} α} :
    ∀ {c : α} (π : HilbertProof H c), π.toPure.toHilbert = π
  | _, .ax _ => rfl
  | _, .rule r h sub => by
      change HilbertProof.rule r h (fun p hp => (sub p hp).toPure.toHilbert) =
        HilbertProof.rule r h sub
      exact congrArg (HilbertProof.rule r h) (funext fun p => funext fun hp => toHilbert_toPure (sub p hp))

/-- **Theorem 1b (Right Inverse — Proof-Tree Bijection):**
    `toPure ∘ toHilbert = id` on all (finitary or infinitary) proof trees. -/
theorem toPure_toHilbert {α : Type u} {H : HilbertSystem.{u, v} α} :
    ∀ {c : α} (π : Proof H.toRuleSystem c), π.toHilbert.toPure = π
  | _, .step i h sub =>
      match i, h, sub with
      | Sum.inl a, h', sub' => by
          rcases h' with ⟨rfl, rfl⟩
          change Proof.step (S := H.toRuleSystem) (Sum.inl a) ⟨rfl, rfl⟩ (fun _ hp => False.elim hp) =
            Proof.step (S := H.toRuleSystem) (Sum.inl a) ⟨rfl, rfl⟩ sub'
          exact congrArg (Proof.step (S := H.toRuleSystem) (Sum.inl a) ⟨rfl, rfl⟩)
            (funext fun _ => funext fun hp => False.elim hp)
      | Sum.inr r, h', sub' => by
          change Proof.step (S := H.toRuleSystem) (Sum.inr r) h' (fun p hp => (sub' p hp).toHilbert.toPure) =
            Proof.step (S := H.toRuleSystem) (Sum.inr r) h' sub'
          exact congrArg (Proof.step (S := H.toRuleSystem) (Sum.inr r) h')
            (funext fun p => funext fun hp => toPure_toHilbert (sub' p hp))

/-- **Theorem 1c (Exact Derivability Equivalence — Zero Axioms):**
    A Hilbert system and its serialized pure `RuleSystem` derive the exact same
    conclusions, for arbitrary finitary or infinitary rules. -/
theorem hilbertDerives_iff_derives {α : Type u} (H : HilbertSystem.{u, v} α) (c : α) :
    HilbertDerives H c ↔ Derives H.toRuleSystem c := by
  constructor
  · intro hd
    induction hd with
    | ax a =>
        exact Derives.step (S := H.toRuleSystem) (Sum.inl a) ⟨rfl, rfl⟩
          (fun _ hp => False.elim hp)
    | rule r h _ ih =>
        exact Derives.step (S := H.toRuleSystem) (Sum.inr r) h ih
  · intro hd
    induction hd with
    | step i h _ ih =>
        cases i with
        | inl a =>
            rcases h with ⟨_, rfl⟩
            exact .ax a
        | inr r =>
            exact .rule r h ih

/-- **Theorem 1d (Schema Collapse — Zero Axioms):**
    All axioms of any Hilbert system collapse into a SINGLE 0-premise rule schema
    (`Option.none`), matching how an axiom schema (such as Peano induction) is one
    inference rule rather than infinitely many independent axioms. -/
def HilbertSystem.toSchemaRuleSystem {α : Type u} (H : HilbertSystem.{u, v} α) :
    RuleSystem.{u, v} α where
  Id := Option H.RuleId
  step
    | Option.none => axiomSchemaRule (fun c => ∃ a : H.AxId, c = H.ax a)
    | Option.some r => H.step r

theorem hilbertDerives_iff_schemaDerives {α : Type u} (H : HilbertSystem.{u, v} α) (c : α) :
    HilbertDerives H c ↔ Derives H.toSchemaRuleSystem c := by
  constructor
  · intro hd
    induction hd with
    | ax a =>
        exact Derives.step (S := H.toSchemaRuleSystem) Option.none ⟨rfl, ⟨a, rfl⟩⟩
          (fun _ hp => False.elim hp)
    | rule r h _ ih =>
        exact Derives.step (S := H.toSchemaRuleSystem) (Option.some r) h ih
  · intro hd
    induction hd with
    | step i h _ ih =>
        cases i with
        | none =>
            rcases h with ⟨_, ⟨a, rfl⟩⟩
            exact .ax a
        | some r =>
            exact .rule r h ih

-- =====================================================================
-- 4. STRICT ASYMMETRY (LEWIS CARROLL) & SEED NECESSITY (GENERAL)
-- =====================================================================

/-- **Theorem 2a (Axioms Alone Derive Nothing New):**
    If every rule in `S` is 0-premise, then `Derives S c` holds iff some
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

/-- Minimal implicational formula language for a concrete Lewis Carroll witness. -/
inductive ImplFormula where
  | atom : Nat → ImplFormula
  | imp : ImplFormula → ImplFormula → ImplFormula
  deriving DecidableEq, Repr

/-- Standard 2-premise Modus Ponens as a general `Rule`: `{X, X → Y} ⊢ Y`. -/
def modusPonens : Rule ImplFormula :=
  fun P c => ∃ X, P = (fun y => y = X ∨ y = ImplFormula.imp X c)

theorem modusPonens_isFinitary : IsFinitary modusPonens := by
  rintro P c ⟨X, rfl⟩
  refine ⟨[X, ImplFormula.imp X c], fun p => ?_⟩
  constructor
  · rintro (rfl | rfl)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro hp
    cases hp with
    | head => exact Or.inl rfl
    | tail _ hp' =>
        cases hp' with
        | head => exact Or.inr rfl
        | tail _ hp'' => nomatch hp''

/-- The Tortoise's system: has `P := atom 0` AND EVERY implication formula `X → Y`
    in the entire language as axioms (all levels of Lewis Carroll's regress at once),
    and ZERO proper inference rules. -/
def tortoiseSystem : HilbertSystem.{0, 0} ImplFormula where
  AxId := Option (ImplFormula × ImplFormula)
  ax
    | none => .atom 0
    | some (X, Y) => .imp X Y
  RuleId := PEmpty
  step i := nomatch i

/-- **Theorem 2b (Lewis Carroll's Tortoise):**
    Even with `P` and EVERY implication `X → Y` as axioms, a system with only
    0-premise rules can NEVER derive `Q := atom 1`. -/
theorem tortoise_cannot_derive :
    ¬ Derives tortoiseSystem.toRuleSystem (.atom 1) := by
  intro hd
  have hzero : ∀ i : tortoiseSystem.toRuleSystem.Id,
      IsZeroPremise (tortoiseSystem.toRuleSystem.step i) := by
    intro i
    cases i with
    | inl a => exact axiomRule_isZeroPremise _
    | inr r => exact nomatch r
  rcases (derives_iff_of_all_zeroPremise _ hzero (.atom 1)).mp hd with ⟨i, _, _, hi⟩
  cases i with
  | inl a =>
      cases a with
      | none =>
          have heq : ImplFormula.atom 1 = ImplFormula.atom 0 := hi.2
          exact absurd heq (by decide)
      | some p =>
          have heq : ImplFormula.atom 1 = ImplFormula.imp p.1 p.2 := hi.2
          cases heq
  | inr r => exact nomatch r

/-- Achilles' system: the exact same axioms, plus the single 2-premise rule `modusPonens`. -/
def achillesSystem : HilbertSystem.{0, 0} ImplFormula where
  AxId := tortoiseSystem.AxId
  ax := tortoiseSystem.ax
  RuleId := Unit
  step _ := modusPonens

/-- **Theorem 2c (Achilles):**
    Adding the single 2-premise rule `modusPonens` derives `Q := atom 1` immediately. -/
theorem achilles_derives :
    Derives achillesSystem.toRuleSystem (.atom 1) := by
  have hP : Derives achillesSystem.toRuleSystem (.atom 0) :=
    Derives.step (S := achillesSystem.toRuleSystem) (Sum.inl none) ⟨rfl, rfl⟩
      (fun _ hp => False.elim hp)
  have hPQ : Derives achillesSystem.toRuleSystem (.imp (.atom 0) (.atom 1)) :=
    Derives.step (S := achillesSystem.toRuleSystem) (Sum.inl (some (.atom 0, .atom 1)))
      ⟨rfl, rfl⟩ (fun _ hp => False.elim hp)
  refine Derives.step (S := achillesSystem.toRuleSystem) (Sum.inr ()) ⟨.atom 0, rfl⟩ ?_
  rintro p (rfl | rfl)
  · exact hP
  · exact hPQ

/-- **Theorem 3a (Base-Case / Seed Necessity on Proof Trees):**
    Even allowing arbitrary infinitary/continuous rules, a well-founded rule system
    with NO 0-premise rules has no proof tree for any formula. -/
theorem no_proof_of_all_proper {α : Type u} (S : RuleSystem.{u, v} α)
    (hprop : ∀ i : S.Id, IsProperRule (S.step i)) :
    ∀ {c : α}, Proof S c → False
  | _, .step i h sub =>
      let ⟨p, hp⟩ := hprop i _ _ h
      no_proof_of_all_proper S hprop (sub p hp)

/-- **Theorem 3b (Base-Case / Seed Necessity on `Derives`):**
    A well-founded rule system with NO 0-premise rules derives nothing at all. -/
theorem not_derives_of_all_proper {α : Type u} (S : RuleSystem.{u, v} α)
    (hprop : ∀ i : S.Id, IsProperRule (S.step i)) (c : α) :
    ¬ Derives S c := by
  intro hd
  induction hd with
  | step i h _ ih =>
      rcases hprop i _ _ h with ⟨p, hp⟩
      exact ih p hp

-- =====================================================================
-- 5. INFINITARY & CONTINUOUS RULES LIVE NATIVELY IN `Rule α`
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
-- 6. HYPOTHETICAL DERIVATIONS, CUT, REDUNDANCY & INDEPENDENCE
-- =====================================================================

/-- Hypothetical derivability `Γ ⊢_S c` for arbitrary (finitary or infinitary) rules. -/
inductive DerivesFrom {α : Type u} (S : RuleSystem.{u, v} α) (Γ : α → Prop) : α → Prop where
  | hyp {c : α} : Γ c → DerivesFrom S Γ c
  | step (i : S.Id) {P : PremiseSet α} {c : α} :
      S.step i P c → (∀ p, P p → DerivesFrom S Γ p) → DerivesFrom S Γ c

/-- Cut / composition of hypothetical derivations: if `Γ ⊢_S c` and every `g ∈ Γ`
    satisfies `Δ ⊢_S g`, then `Δ ⊢_S c`. -/
theorem derivesFrom_trans {α : Type u} {S : RuleSystem.{u, v} α}
    {Γ Δ : α → Prop} (hΓΔ : ∀ g, Γ g → DerivesFrom S Δ g)
    {c : α} (hc : DerivesFrom S Γ c) : DerivesFrom S Δ c := by
  induction hc with
  | hyp hg => exact hΓΔ _ hg
  | step i h _ ih => exact .step i h ih

/-- Plain derivability coincides with hypothetical derivability from empty hypotheses. -/
theorem derives_iff_derivesFrom_empty {α : Type u} (S : RuleSystem.{u, v} α) (c : α) :
    Derives S c ↔ DerivesFrom S EmptyPremises c := by
  constructor
  · intro hd
    induction hd with
    | step i h _ ih => exact .step i h ih
  · intro hdf
    induction hdf with
    | hyp hf => exact False.elim hf
    | step i h _ ih => exact .step i h ih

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

/-- A rule `i` is derivable from the remaining rules if every single step `P ⊢ c`
    of `i` can be simulated as a hypothetical derivation `P ⊢_{S \ {i}} c`.
    (Strictly stronger than `Redundant` / admissibility in general.) -/
def DerivableRule {α : Type u} (S : RuleSystem.{u, v} α) (i : S.Id) : Prop :=
  ∀ P c, S.step i P c → DerivesFrom (S.without i) P c

/-- **Theorem 4 (Derivable Rules Are Redundant — Finitary or Infinitary):**
    If every transition of rule `i` can be simulated using the other rules of `S`,
    then rule `i` is completely redundant in `S`. -/
theorem redundant_of_derivableRule {α : Type u} {S : RuleSystem.{u, v} α} {i : S.Id}
    (hsim : DerivableRule S i) : Redundant S i := by
  intro c hc
  apply (derives_iff_derivesFrom_empty (S.without i) c).mpr
  induction hc with
  | step j hstep _ ih =>
      by_cases hji : j = i
      · subst hji
        exact derivesFrom_trans ih (hsim _ _ hstep)
      · exact .step (S := S.without i) ⟨j, hji⟩ hstep ih

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms derives_of_proof
#print axioms nonempty_proof_of_derives
#print axioms toHilbert_toPure
#print axioms toPure_toHilbert
#print axioms hilbertDerives_iff_derives
#print axioms hilbertDerives_iff_schemaDerives
#print axioms derives_iff_of_all_zeroPremise
#print axioms modusPonens_isFinitary
#print axioms tortoise_cannot_derive
#print axioms achilles_derives
#print axioms no_proof_of_all_proper
#print axioms not_derives_of_all_proper
#print axioms omegaRule_isProper
#print axioms archimedeanRule_isProper_of_no_min
#print axioms derivesFrom_trans
#print axioms derives_iff_derivesFrom_empty
#print axioms redundant_of_derivableRule

end Kernel.Axioms
