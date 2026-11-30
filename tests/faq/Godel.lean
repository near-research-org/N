/-
  tests/faq/Godel.lean — Step 1b: Soundness, Consistency & Completeness of
                                 First-Order Arithmetic with the ω-Rule (`PA_ω`)

  Builds directly on Step 1 (`Kernel.Axioms`).
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Intent & Scope (honest accounting):
    This module makes the Step 1 "antidote to the pop-math reading of Gödel"
    completely concrete and formally verified inside `Kernel.Axioms.RuleSystem`:

    We formalize full first-order arithmetic (`0`, `S`, `+`, `×`, `=`, `¬`, `∧`, `∀`,
    with `∨`, `→`, `∃` definable as standard abbreviations) and its standard truth
    semantics `TrueInNat : Formula → Prop`, and define the pure rule system `paOmega`
    consisting of:
      • 7 finitary rules (`eqTrue`, `eqFalse`, `doubleNeg`, `andIntro`,
        `notAndLeft`, `notAndRight`, `notAllIntro` — all proved `IsFinitary`), plus
      • 1 infinitary rule: the ω-rule (`{φ[n] | n : Nat} ⊢ ∀x, φ`, proved `¬ IsFinitary`).

    Main Theorems:
    1. Soundness (`paOmega_sound`):
       Every derivable formula is closed and true in `ℕ`.
    2. Consistency (`paOmega_consistent`, `paOmega_no_contradiction`):
       `0 = 1` is unprovable, and `paOmega` never derives both `φ` and `¬φ`.
    3. Completeness (`paOmega_complete`, `paOmega_iff_trueInNat`, `paOmega_negation_complete`):
       For EVERY closed first-order arithmetic sentence `φ`:
         `Derives paOmega φ ↔ TrueInNat φ`,
       and either `Derives paOmega φ` or `Derives paOmega (¬φ)` (never both).
    4. Exact Finitary vs. Infinitary Split (`paOmega_nonOmega_isFinitary`, `paOmega_omega_not_finitary`):
       All 7 non-ω rules are finitary; the ω-rule is provably NOT finitary.
    5. Independence of the ω-Rule (`paOmega_omega_independent`):
       Using Step 1's `Kernel.Axioms.Independent`, removing ONLY the ω-rule breaks
       completeness immediately (even `∀ x, x = x` becomes underivable).

  Honest Guardrail (why this does NOT contradict Gödel):
    Gödel's First Incompleteness Theorem applies to FINITARY, computably checkable
    systems. `paOmega` escapes incompleteness precisely because `paOmega.step .omega`
    is infinitary (`paOmega_omega_not_finitary`) — checking an arbitrary ω-proof
    requires checking infinitely many sub-proofs simultaneously.
-/

import Kernel.Axioms

set_option autoImplicit false

namespace FAQ.Godel

-- =====================================================================
-- 1. FULL FIRST-ORDER ARITHMETIC SYNTAX (DE BRUIJN INDICES)
-- =====================================================================

/-- First-order arithmetic terms over `(0, S, +, ×)` with de Bruijn variables. -/
inductive Term where
  | zero : Term
  | succ : Term → Term
  | var  : Nat → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving DecidableEq, Repr

/-- Canonical numeral term representing `n : Nat`. -/
def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- First-order arithmetic formulas over `(=, ¬, ∧, ∀)`.
    Standard connectives `∨`, `→`, `∃` are definable abbreviations below. -/
inductive Formula where
  | eq  : Term → Term → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | all : Formula → Formula
  deriving DecidableEq, Repr

def Formula.or (φ ψ : Formula) : Formula := .not (.and (.not φ) (.not ψ))
def Formula.imp (φ ψ : Formula) : Formula := .not (.and φ (.not ψ))
def Formula.ex (φ : Formula) : Formula := .not (.all (.not φ))

/-- Logical connective/quantifier depth (invariant under numeral substitution). -/
def Formula.depth : Formula → Nat
  | .eq _ _ => 0
  | .not φ => φ.depth + 1
  | .and φ ψ => Nat.max φ.depth ψ.depth + 1
  | .all φ => φ.depth + 1

-- =====================================================================
-- 2. CLOSEDNESS, SUBSTITUTION & STANDARD TRUTH IN `ℕ`
-- =====================================================================

/-- A term is closed at binder depth `k` if every variable index is `< k`. -/
def ClosedTermAt (k : Nat) : Term → Prop
  | .zero => True
  | .succ t => ClosedTermAt k t
  | .var i => i < k
  | .add s t => ClosedTermAt k s ∧ ClosedTermAt k t
  | .mul s t => ClosedTermAt k s ∧ ClosedTermAt k t

/-- A formula is closed at binder depth `k` if every free variable is `< k`. -/
def ClosedAt (k : Nat) : Formula → Prop
  | .eq s t => ClosedTermAt k s ∧ ClosedTermAt k t
  | .not φ => ClosedAt k φ
  | .and φ ψ => ClosedAt k φ ∧ ClosedAt k ψ
  | .all φ => ClosedAt (k + 1) φ

/-- A closed sentence (zero free variables). -/
def Closed (φ : Formula) : Prop := ClosedAt 0 φ

theorem closedTermAt_numeral (k n : Nat) : ClosedTermAt k (numeral n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

/-- Substitute `numeral n` for variable `k` and shift variables `> k` down by 1. -/
def substTerm (k n : Nat) : Term → Term
  | .zero => .zero
  | .succ t => .succ (substTerm k n t)
  | .var i =>
      if i = k then numeral n
      else if i < k then .var i
      else .var (i - 1)
  | .add s t => .add (substTerm k n s) (substTerm k n t)
  | .mul s t => .mul (substTerm k n s) (substTerm k n t)

/-- Substitute `numeral n` for de Bruijn variable `k` in a formula. -/
def substFormula (k n : Nat) : Formula → Formula
  | .eq s t => .eq (substTerm k n s) (substTerm k n t)
  | .not φ => .not (substFormula k n φ)
  | .and φ ψ => .and (substFormula k n φ) (substFormula k n ψ)
  | .all φ => .all (substFormula (k + 1) n φ)

/-- Instantiate the outermost bound variable (`var 0`) with `numeral n`. -/
def subst0 (n : Nat) (φ : Formula) : Formula := substFormula 0 n φ

theorem depth_substFormula (k n : Nat) (φ : Formula) :
    (substFormula k n φ).depth = φ.depth := by
  induction φ generalizing k with
  | eq _ _ => rfl
  | not φ ih => simp only [substFormula, Formula.depth, ih]
  | and φ ψ ih₁ ih₂ => simp only [substFormula, Formula.depth, ih₁, ih₂]
  | all φ ih => simp only [substFormula, Formula.depth, ih]

theorem closedTermAt_substTerm (k n : Nat) (t : Term) (ht : ClosedTermAt (k + 1) t) :
    ClosedTermAt k (substTerm k n t) := by
  induction t with
  | zero => trivial
  | succ t ih => exact ih ht
  | var i =>
      simp only [substTerm]
      by_cases heq : i = k
      · simp only [heq, ite_true]
        exact closedTermAt_numeral k n
      · by_cases hlt : i < k
        · simp only [heq, ite_false, hlt, ite_true]
          exact hlt
        · simp only [heq, ite_false, hlt]
          simp only [ClosedTermAt] at ht ⊢
          omega
  | add s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩
  | mul s t ihs iht => exact ⟨ihs ht.1, iht ht.2⟩

theorem closedAt_substFormula (k n : Nat) (φ : Formula) (hφ : ClosedAt (k + 1) φ) :
    ClosedAt k (substFormula k n φ) := by
  induction φ generalizing k with
  | eq s t => exact ⟨closedTermAt_substTerm k n s hφ.1, closedTermAt_substTerm k n t hφ.2⟩
  | not φ ih => exact ih k hφ
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ k hφ.1, ih₂ k hφ.2⟩
  | all φ ih => exact ih (k + 1) hφ

theorem closed_subst0 (n : Nat) (φ : Formula) (hφ : Closed (.all φ)) :
    Closed (subst0 n φ) :=
  closedAt_substFormula 0 n φ hφ

/-- Standard valuation of a term in `ℕ` under variable assignment `env`. -/
def evalTerm (env : Nat → Nat) : Term → Nat
  | .zero => 0
  | .succ t => evalTerm env t + 1
  | .var i => env i
  | .add s t => evalTerm env s + evalTerm env t
  | .mul s t => evalTerm env s * evalTerm env t

theorem evalTerm_numeral (env : Nat → Nat) (n : Nat) :
    evalTerm env (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, evalTerm, ih]

/-- Extend environment with `n` at de Bruijn index `0`. -/
def consEnv (n : Nat) (env : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => env i

/-- Insert `n` at de Bruijn index `k`, shifting indices `≥ k` up by 1. -/
def insertEnv (k n : Nat) (env : Nat → Nat) (i : Nat) : Nat :=
  if i = k then n
  else if i < k then env i
  else env (i - 1)

theorem insertEnv_zero (n : Nat) (env : Nat → Nat) (i : Nat) :
    insertEnv 0 n env i = consEnv n env i := by
  cases i with
  | zero => rfl
  | succ j => rfl

theorem consEnv_insertEnv (m k n : Nat) (env : Nat → Nat) (i : Nat) :
    consEnv m (insertEnv k n env) i = insertEnv (k + 1) n (consEnv m env) i := by
  cases i with
  | zero =>
      simp only [consEnv, insertEnv]
      have hlt : 0 < k + 1 := by omega
      simp [hlt]
  | succ j =>
      simp only [consEnv, insertEnv]
      by_cases heq : j = k
      · subst heq
        simp
      · by_cases hlt : j < k
        · have h2 : j + 1 < k + 1 := by omega
          simp [heq, hlt, h2]
        · have h2 : ¬ (j + 1 < k + 1) := by omega
          have hpos : j ≠ 0 := by omega
          cases j with
          | zero => exact absurd rfl hpos
          | succ j' => simp [heq, hlt, h2]

theorem evalTerm_env_congr {env₁ env₂ : Nat → Nat} (h : ∀ i, env₁ i = env₂ i) (t : Term) :
    evalTerm env₁ t = evalTerm env₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evalTerm, ih]
  | var i => exact h i
  | add s t ihs iht => simp only [evalTerm, ihs, iht]
  | mul s t ihs iht => simp only [evalTerm, ihs, iht]

theorem evalTerm_substTerm (k n : Nat) (env : Nat → Nat) (t : Term) :
    evalTerm env (substTerm k n t) = evalTerm (insertEnv k n env) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | var i =>
      simp only [substTerm, evalTerm, insertEnv]
      by_cases heq : i = k
      · simp only [heq, ite_true, evalTerm_numeral]
      · by_cases hlt : i < k
        · simp only [heq, ite_false, hlt, ite_true, evalTerm]
        · simp only [heq, ite_false, hlt, ite_false, evalTerm]
  | add s t ihs iht => simp only [substTerm, evalTerm, ihs, iht]
  | mul s t ihs iht => simp only [substTerm, evalTerm, ihs, iht]

/-- Standard Tarskian truth of a first-order arithmetic formula in `ℕ`. -/
def Holds (env : Nat → Nat) : Formula → Prop
  | .eq s t => evalTerm env s = evalTerm env t
  | .not φ => ¬ Holds env φ
  | .and φ ψ => Holds env φ ∧ Holds env ψ
  | .all φ => ∀ n : Nat, Holds (consEnv n env) φ

theorem holds_env_congr {env₁ env₂ : Nat → Nat} (h : ∀ i, env₁ i = env₂ i) (φ : Formula) :
    Holds env₁ φ ↔ Holds env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | eq s t =>
      simp only [Holds, evalTerm_env_congr h s, evalTerm_env_congr h t]
  | not φ ih =>
      simp only [Holds]
      exact not_congr (ih h)
  | and φ ψ ih₁ ih₂ =>
      simp only [Holds]
      exact and_congr (ih₁ h) (ih₂ h)
  | all φ ih =>
      simp only [Holds]
      constructor
      · intro hall n
        refine (ih (fun i => ?_)).mp (hall n)
        cases i <;> simp [consEnv, h]
      · intro hall n
        refine (ih (fun i => ?_)).mpr (hall n)
        cases i <;> simp [consEnv, h]

theorem holds_substFormula (k n : Nat) (env : Nat → Nat) (φ : Formula) :
    Holds env (substFormula k n φ) ↔ Holds (insertEnv k n env) φ := by
  induction φ generalizing k env with
  | eq s t =>
      simp only [substFormula, Holds, evalTerm_substTerm]
  | not φ ih =>
      simp only [substFormula, Holds]
      exact not_congr (ih k env)
  | and φ ψ ih₁ ih₂ =>
      simp only [substFormula, Holds]
      exact and_congr (ih₁ k env) (ih₂ k env)
  | all φ ih =>
      simp only [substFormula, Holds]
      constructor
      · intro hall m
        have hm := (ih (k + 1) (consEnv m env)).mp (hall m)
        exact (holds_env_congr (consEnv_insertEnv m k n env) φ).mpr hm
      · intro hall m
        have hm := (holds_env_congr (consEnv_insertEnv m k n env) φ).mp (hall m)
        exact (ih (k + 1) (consEnv m env)).mpr hm

theorem holds_subst0 (n : Nat) (env : Nat → Nat) (φ : Formula) :
    Holds env (subst0 n φ) ↔ Holds (consEnv n env) φ := by
  unfold subst0
  rw [holds_substFormula]
  exact holds_env_congr (insertEnv_zero n env) φ

/-- Closed term evaluation is independent of the environment. -/
theorem evalTerm_closed_irrel {k : Nat} {env₁ env₂ : Nat → Nat}
    (h : ∀ i, i < k → env₁ i = env₂ i) {t : Term} (ht : ClosedTermAt k t) :
    evalTerm env₁ t = evalTerm env₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [evalTerm, ih ht]
  | var i => exact h i ht
  | add s t ihs iht => simp only [evalTerm, ihs ht.1, iht ht.2]
  | mul s t ihs iht => simp only [evalTerm, ihs ht.1, iht ht.2]

theorem holds_closed_irrel {k : Nat} {env₁ env₂ : Nat → Nat}
    (h : ∀ i, i < k → env₁ i = env₂ i) {φ : Formula} (hφ : ClosedAt k φ) :
    Holds env₁ φ ↔ Holds env₂ φ := by
  induction φ generalizing k env₁ env₂ with
  | eq s t =>
      simp only [Holds, evalTerm_closed_irrel h hφ.1, evalTerm_closed_irrel h hφ.2]
  | not φ ih =>
      simp only [Holds]
      exact not_congr (ih h hφ)
  | and φ ψ ih₁ ih₂ =>
      simp only [Holds]
      exact and_congr (ih₁ h hφ.1) (ih₂ h hφ.2)
  | all φ ih =>
      simp only [Holds]
      constructor
      · intro hall n
        refine (ih (k := k + 1) (fun i hi => ?_) hφ).mp (hall n)
        cases i with
        | zero => rfl
        | succ j => exact h j (by omega)
      · intro hall n
        refine (ih (k := k + 1) (fun i hi => ?_) hφ).mpr (hall n)
        cases i with
        | zero => rfl
        | succ j => exact h j (by omega)

/-- Truth in the standard model `ℕ` (independent of environment for closed sentences). -/
def TrueInNat (φ : Formula) : Prop := Holds (fun _ => 0) φ

theorem trueInNat_all_iff (φ : Formula) :
    TrueInNat (.all φ) ↔ ∀ n : Nat, TrueInNat (subst0 n φ) := by
  constructor
  · intro hall n
    unfold TrueInNat
    exact (holds_subst0 n (fun _ => 0) φ).mpr (hall n)
  · intro hall n
    exact (holds_subst0 n (fun _ => 0) φ).mp (hall n)

-- =====================================================================
-- 3. `PA_ω` AS A STEP-1 PURE `Kernel.Axioms.RuleSystem` (7 FINITARY + 1 ω-RULE)
-- =====================================================================

/-- The 8 inference rules of `PA_ω`:
    7 finitary rules (elementary arithmetic + Boolean/witness rules) + the ω-rule. -/
inductive PAOmegaRuleId where
  | eqTrue      : PAOmegaRuleId
  | eqFalse     : PAOmegaRuleId
  | doubleNeg   : PAOmegaRuleId
  | andIntro    : PAOmegaRuleId
  | notAndLeft  : PAOmegaRuleId
  | notAndRight : PAOmegaRuleId
  | notAllIntro : PAOmegaRuleId
  | omega       : PAOmegaRuleId
  deriving DecidableEq, Repr

/-- Pure rule system `PA_ω` built directly on Step 1's `Kernel.Axioms.RuleSystem`.
    Notice: zero separate axioms — `eqTrue` and `eqFalse` are 0-premise rules,
    and `omega` is literally Step 1's infinitary ω-rule! -/
abbrev paOmega : Kernel.Axioms.RuleSystem.{0, 0} Formula where
  Id := PAOmegaRuleId
  step
    | .eqTrue =>
        Kernel.Axioms.axiomSchemaRule fun c =>
          ∃ s t, c = .eq s t ∧ Closed (.eq s t) ∧
            evalTerm (fun _ => 0) s = evalTerm (fun _ => 0) t
    | .eqFalse =>
        Kernel.Axioms.axiomSchemaRule fun c =>
          ∃ s t, c = .not (.eq s t) ∧ Closed (.eq s t) ∧
            evalTerm (fun _ => 0) s ≠ evalTerm (fun _ => 0) t
    | .doubleNeg => fun P c =>
        ∃ φ, P = (fun p => p = φ) ∧ c = .not (.not φ)
    | .andIntro => fun P c =>
        ∃ φ ψ, P = (fun p => p = φ ∨ p = ψ) ∧ c = .and φ ψ
    | .notAndLeft => fun P c =>
        ∃ φ ψ, Closed ψ ∧ P = (fun p => p = .not φ) ∧ c = .not (.and φ ψ)
    | .notAndRight => fun P c =>
        ∃ φ ψ, Closed φ ∧ P = (fun p => p = .not ψ) ∧ c = .not (.and φ ψ)
    | .notAllIntro => fun P c =>
        ∃ (φ : Formula) (n : Nat), Closed (.all φ) ∧
          P = (fun p => p = .not (subst0 n φ)) ∧ c = .not (.all φ)
    | .omega => fun P c =>
        ∃ φ, Closed (.all φ) ∧
          Kernel.Axioms.omegaRule (fun n => subst0 n φ) (.all φ) P c

-- =====================================================================
-- 4. SOUNDNESS & CONSISTENCY OF `PA_ω`
-- =====================================================================

/-- **Theorem 1 (Soundness of `PA_ω`):**
    Every formula derivable in `paOmega` is closed and true in the standard model `ℕ`. -/
theorem paOmega_sound {φ : Formula} (hd : Kernel.Axioms.Derives paOmega φ) :
    Closed φ ∧ TrueInNat φ := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | eqTrue =>
          rcases h with ⟨_, s, t, rfl, hcl, heq⟩
          exact ⟨hcl, heq⟩
      | eqFalse =>
          rcases h with ⟨_, s, t, rfl, hcl, hne⟩
          exact ⟨hcl, hne⟩
      | doubleNeg =>
          rcases h with ⟨ψ, rfl, rfl⟩
          have ⟨hcl, htr⟩ := ih ψ rfl
          exact ⟨hcl, fun hn => hn htr⟩
      | andIntro =>
          rcases h with ⟨ψ₁, ψ₂, rfl, rfl⟩
          have ⟨hcl₁, htr₁⟩ := ih ψ₁ (Or.inl rfl)
          have ⟨hcl₂, htr₂⟩ := ih ψ₂ (Or.inr rfl)
          exact ⟨⟨hcl₁, hcl₂⟩, ⟨htr₁, htr₂⟩⟩
      | notAndLeft =>
          rcases h with ⟨ψ₁, ψ₂, hcl₂, rfl, rfl⟩
          have ⟨hcl₁, htr₁⟩ := ih (.not ψ₁) rfl
          exact ⟨⟨hcl₁, hcl₂⟩, fun hand => htr₁ hand.1⟩
      | notAndRight =>
          rcases h with ⟨ψ₁, ψ₂, hcl₁, rfl, rfl⟩
          have ⟨hcl₂, htr₂⟩ := ih (.not ψ₂) rfl
          exact ⟨⟨hcl₁, hcl₂⟩, fun hand => htr₂ hand.2⟩
      | notAllIntro =>
          rcases h with ⟨ψ, n, hcl, rfl, rfl⟩
          have ⟨_, htr⟩ := ih (.not (subst0 n ψ)) rfl
          refine ⟨hcl, fun hall => htr ?_⟩
          exact (trueInNat_all_iff ψ).mp hall n
      | omega =>
          rcases h with ⟨ψ, hcl, rfl, rfl⟩
          refine ⟨hcl, (trueInNat_all_iff ψ).mpr (fun n => ?_)⟩
          exact (ih (subst0 n ψ) ⟨n, rfl⟩).2

/-- **Theorem 2a (Consistency — `0 = 1` Is Unprovable):** -/
theorem paOmega_consistent :
    ¬ Kernel.Axioms.Derives paOmega (.eq .zero (.succ .zero)) := by
  intro hd
  have htr : (0 : Nat) = 1 := (paOmega_sound hd).2
  exact absurd htr (by decide)

/-- **Theorem 2b (No Contradiction):**
    `paOmega` NEVER derives both `φ` and `¬φ`. -/
theorem paOmega_no_contradiction (φ : Formula) :
    ¬ (Kernel.Axioms.Derives paOmega φ ∧ Kernel.Axioms.Derives paOmega (.not φ)) := by
  rintro ⟨h1, h2⟩
  exact (paOmega_sound h2).2 (paOmega_sound h1).2

-- =====================================================================
-- 5. COMPLETENESS OF `PA_ω` (EVERY TRUE ARITHMETIC SENTENCE IS DERIVABLE!)
-- =====================================================================

private theorem paOmega_complete_aux :
    ∀ (d : Nat) (φ : Formula),
      φ.depth ≤ d → Closed φ →
      (TrueInNat φ → Kernel.Axioms.Derives paOmega φ) ∧
      (¬ TrueInNat φ → Kernel.Axioms.Derives paOmega (.not φ)) := by
  intro d
  induction d with
  | zero =>
      intro φ hd hcl
      cases φ with
      | eq s t =>
          constructor
          · intro htr
            exact Kernel.Axioms.Derives.step (S := paOmega) .eqTrue
              ⟨rfl, s, t, rfl, hcl, htr⟩ (fun _ hp => False.elim hp)
          · intro hnt
            exact Kernel.Axioms.Derives.step (S := paOmega) .eqFalse
              ⟨rfl, s, t, rfl, hcl, hnt⟩ (fun _ hp => False.elim hp)
      | not _ => simp [Formula.depth] at hd
      | and _ _ => simp [Formula.depth] at hd
      | all _ => simp [Formula.depth] at hd
  | succ d ih =>
      intro φ hd hcl
      cases φ with
      | eq s t =>
          exact ih (.eq s t) (by simp [Formula.depth]) hcl
      | not ψ =>
          have hψd : ψ.depth ≤ d := by simp [Formula.depth] at hd; omega
          have ⟨hpos, hneg⟩ := ih ψ hψd hcl
          constructor
          · intro hnotψ
            exact hneg hnotψ
          · intro hnnψ
            have hψ : TrueInNat ψ := Classical.byContradiction hnnψ
            refine Kernel.Axioms.Derives.step (S := paOmega) .doubleNeg ⟨ψ, rfl, rfl⟩ ?_
            rintro p rfl
            exact hpos hψ
      | and ψ₁ ψ₂ =>
          have h1d : ψ₁.depth ≤ d := by
            simp only [Formula.depth] at hd
            have : ψ₁.depth ≤ Nat.max ψ₁.depth ψ₂.depth := Nat.le_max_left _ _
            omega
          have h2d : ψ₂.depth ≤ d := by
            simp only [Formula.depth] at hd
            have : ψ₂.depth ≤ Nat.max ψ₁.depth ψ₂.depth := Nat.le_max_right _ _
            omega
          have ⟨h1p, h1n⟩ := ih ψ₁ h1d hcl.1
          have ⟨h2p, h2n⟩ := ih ψ₂ h2d hcl.2
          constructor
          · intro ⟨h1, h2⟩
            refine Kernel.Axioms.Derives.step (S := paOmega) .andIntro ⟨ψ₁, ψ₂, rfl, rfl⟩ ?_
            rintro p (rfl | rfl)
            · exact h1p h1
            · exact h2p h2
          · intro hnand
            by_cases h1 : TrueInNat ψ₁
            · have h2 : ¬ TrueInNat ψ₂ := fun h2 => hnand ⟨h1, h2⟩
              refine Kernel.Axioms.Derives.step (S := paOmega) .notAndRight
                ⟨ψ₁, ψ₂, hcl.1, rfl, rfl⟩ ?_
              rintro p rfl
              exact h2n h2
            · refine Kernel.Axioms.Derives.step (S := paOmega) .notAndLeft
                ⟨ψ₁, ψ₂, hcl.2, rfl, rfl⟩ ?_
              rintro p rfl
              exact h1n h1
      | all ψ =>
          have hψd : ψ.depth ≤ d := by simp [Formula.depth] at hd; omega
          constructor
          · intro hall
            refine Kernel.Axioms.Derives.step (S := paOmega) .omega ⟨ψ, hcl, rfl, rfl⟩ ?_
            rintro p ⟨n, rfl⟩
            have hnd : (subst0 n ψ).depth ≤ d := by
              rw [subst0, depth_substFormula]
              exact hψd
            have hncl : Closed (subst0 n ψ) := closed_subst0 n ψ hcl
            have hntr : TrueInNat (subst0 n ψ) := (trueInNat_all_iff ψ).mp hall n
            exact (ih (subst0 n ψ) hnd hncl).1 hntr
          · intro hnall
            have hex : ∃ n : Nat, ¬ TrueInNat (subst0 n ψ) := by
              refine Classical.byContradiction fun hnone => hnall ?_
              refine (trueInNat_all_iff ψ).mpr fun n => ?_
              exact Classical.byContradiction fun hnf => hnone ⟨n, hnf⟩
            rcases hex with ⟨n, hn⟩
            refine Kernel.Axioms.Derives.step (S := paOmega) .notAllIntro
              ⟨ψ, n, hcl, rfl, rfl⟩ ?_
            rintro p rfl
            have hnd : (subst0 n ψ).depth ≤ d := by
              rw [subst0, depth_substFormula]
              exact hψd
            have hncl : Closed (subst0 n ψ) := closed_subst0 n ψ hcl
            exact (ih (subst0 n ψ) hnd hncl).2 hn

/-- **Theorem 3a (Completeness of `PA_ω`):**
    EVERY closed first-order arithmetic sentence that is true in `ℕ` is derivable in `paOmega`! -/
theorem paOmega_complete {φ : Formula} (hcl : Closed φ) (htr : TrueInNat φ) :
    Kernel.Axioms.Derives paOmega φ :=
  (paOmega_complete_aux φ.depth φ (Nat.le_refl _) hcl).1 htr

/-- **Theorem 3b (Exact Soundness + Completeness Equivalence):**
    For every closed sentence `φ`, `Derives paOmega φ ↔ TrueInNat φ`. -/
theorem paOmega_iff_trueInNat {φ : Formula} (hcl : Closed φ) :
    Kernel.Axioms.Derives paOmega φ ↔ TrueInNat φ :=
  ⟨fun hd => (paOmega_sound hd).2, paOmega_complete hcl⟩

/-- **Theorem 3c (Negation Completeness — Zero Undecidable Arithmetic Sentences!):**
    For EVERY closed first-order arithmetic sentence `φ`, either `φ` or `¬φ`
    is derivable in `paOmega` (and by `paOmega_no_contradiction`, never both). -/
theorem paOmega_negation_complete {φ : Formula} (hcl : Closed φ) :
    Kernel.Axioms.Derives paOmega φ ∨ Kernel.Axioms.Derives paOmega (.not φ) := by
  by_cases htr : TrueInNat φ
  · exact Or.inl (paOmega_complete hcl htr)
  · exact Or.inr ((paOmega_complete_aux φ.depth φ (Nat.le_refl _) hcl).2 htr)

-- =====================================================================
-- 6. EXACT FINITARY VS. INFINITARY SPLIT & INDEPENDENCE OF THE ω-RULE
-- =====================================================================

/-- **Theorem 4a (All 7 Non-ω Rules Are Finitary):** -/
theorem paOmega_nonOmega_isFinitary (i : PAOmegaRuleId) (hne : i ≠ .omega) :
    Kernel.Axioms.IsFinitary (paOmega.step i) := by
  cases i with
  | eqTrue => exact Kernel.Axioms.axiomSchemaRule_isFinitary _
  | eqFalse => exact Kernel.Axioms.axiomSchemaRule_isFinitary _
  | doubleNeg =>
      rintro P c ⟨φ, rfl, rfl⟩
      refine ⟨[φ], fun p => ?_⟩
      simp
  | andIntro =>
      rintro P c ⟨φ, ψ, rfl, rfl⟩
      refine ⟨[φ, ψ], fun p => ?_⟩
      simp
  | notAndLeft =>
      rintro P c ⟨φ, ψ, _, rfl, rfl⟩
      refine ⟨[.not φ], fun p => ?_⟩
      simp
  | notAndRight =>
      rintro P c ⟨φ, ψ, _, rfl, rfl⟩
      refine ⟨[.not ψ], fun p => ?_⟩
      simp
  | notAllIntro =>
      rintro P c ⟨φ, n, _, rfl, rfl⟩
      refine ⟨[.not (subst0 n φ)], fun p => ?_⟩
      simp
  | omega => exact absurd rfl hne

private def termSize : Term → Nat
  | .zero => 0
  | .succ t => termSize t + 1
  | .var _ => 0
  | .add s t => termSize s + termSize t + 1
  | .mul s t => termSize s + termSize t + 1

private theorem termSize_numeral (n : Nat) : termSize (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [numeral, termSize, ih]

private def formulaMaxTermSize : Formula → Nat
  | .eq s t => Nat.max (termSize s) (termSize t)
  | .not φ => formulaMaxTermSize φ
  | .and φ ψ => Nat.max (formulaMaxTermSize φ) (formulaMaxTermSize ψ)
  | .all φ => formulaMaxTermSize φ

private def listMaxTermSize : List Formula → Nat
  | [] => 0
  | φ :: ps => Nat.max (formulaMaxTermSize φ) (listMaxTermSize ps)

private theorem le_listMaxTermSize {φ : Formula} {ps : List Formula} (h : φ ∈ ps) :
    formulaMaxTermSize φ ≤ listMaxTermSize ps := by
  induction ps with
  | nil => nomatch h
  | cons x xs ih =>
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- **Theorem 4b (The ω-Rule Is Provably NOT Finitary):**
    Applying `omega` to `∀ x, x = x` requires the infinite premise set
    `{ 0 = 0, 1 = 1, 2 = 2, … }`, which no finite `List Formula` can contain. -/
theorem paOmega_omega_not_finitary :
    ¬ Kernel.Axioms.IsFinitary (paOmega.step .omega) := by
  intro hfin
  let reflBody : Formula := .eq (.var 0) (.var 0)
  have hcl : Closed (.all reflBody) := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  let P : Kernel.Axioms.PremiseSet Formula := fun p => ∃ n : Nat, p = subst0 n reflBody
  have hstep : paOmega.step .omega P (.all reflBody) := ⟨reflBody, hcl, rfl, rfl⟩
  rcases hfin P (.all reflBody) hstep with ⟨ps, hps⟩
  let N := listMaxTermSize ps + 1
  have hmem : subst0 N reflBody ∈ ps := (hps (subst0 N reflBody)).mp ⟨N, rfl⟩
  have hle : formulaMaxTermSize (subst0 N reflBody) ≤ listMaxTermSize ps :=
    le_listMaxTermSize hmem
  have heq : formulaMaxTermSize (subst0 N reflBody) = N := by
    simp only [subst0, reflBody, substFormula, substTerm, ite_true, formulaMaxTermSize,
      termSize_numeral, Nat.max_self]
  omega

/-- **Theorem 5 (Independence of the ω-Rule — Using Step 1's `Kernel.Axioms.Independent`):**
    Removing ONLY the single infinitary `omega` rule breaks completeness immediately:
    `∀ x, x = x` is derivable in `paOmega` and NOT derivable in `paOmega.without .omega`. -/
theorem paOmega_omega_independent :
    Kernel.Axioms.Independent paOmega .omega := by
  let reflAll : Formula := .all (.eq (.var 0) (.var 0))
  have hcl : Closed reflAll := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have htr : TrueInNat reflAll := fun _ => rfl
  refine ⟨reflAll, paOmega_complete hcl htr, ?_⟩
  intro hd
  cases hd with
  | step j hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without, reflAll] at hstep
      cases hj : j.val with
      | eqTrue =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, heq, _, _⟩
          cases heq
      | eqFalse =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, heq, _, _⟩
          cases heq
      | doubleNeg =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, heq⟩
          cases heq
      | andIntro =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, heq⟩
          cases heq
      | notAndLeft =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq⟩
          cases heq
      | notAndRight =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq⟩
          cases heq
      | notAllIntro =>
          rw [hj] at hstep
          rcases hstep with ⟨_, _, _, _, heq⟩
          cases heq
      | omega =>
          exact j.property hj

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms paOmega_sound
#print axioms paOmega_consistent
#print axioms paOmega_no_contradiction
#print axioms paOmega_complete
#print axioms paOmega_iff_trueInNat
#print axioms paOmega_negation_complete
#print axioms paOmega_nonOmega_isFinitary
#print axioms paOmega_omega_not_finitary
#print axioms paOmega_omega_independent

end FAQ.Godel
