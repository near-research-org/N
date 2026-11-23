import ComplexityReductionPrimitives

/-! A concrete recursive Boolean compiler for the actual TM2 macrostatement
syntax. Intermediate register/stack values occupy separate configuration
slots; branches receive disjoint scratch intervals. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- Number of intermediate configuration slots reserved by a statement.
Both branch arms are allocated, although only one is selected at runtime. -/
def statementSlots {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | .push _ _ next => 1 + statementSlots next
  | .peek _ _ next => 1 + statementSlots next
  | .pop _ _ next => 1 + statementSlots next
  | .load _ next => 1 + statementSlots next
  | .branch _ yes no => statementSlots yes + statementSlots no
  | .goto _ => 0
  | .halt => 0

/-- Actual Formula syntax for a complete TM2 statement. `base` is the first
scratch slot; its successors supply intermediate configurations. -/
def statementFormula {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) : Stmt tm.Γ tm.Λ tm.σ → ℕ → ℕ → ℕ → Formula
  | .push k f next, old, out, base =>
      .conj (pushPrimitive v (vars old) (vars base) k f)
        (statementFormula v vars next base out (base + 1))
  | .peek k f next, old, out, base =>
      .conj (peekPrimitive v (vars old) (vars base) k f)
        (statementFormula v vars next base out (base + 1))
  | .pop k f next, old, out, base =>
      .conj (popPrimitive v (vars old) (vars base) k f)
        (statementFormula v vars next base out (base + 1))
  | .load f next, old, out, base =>
      .conj (loadPrimitive v (vars old) (vars base) f)
        (statementFormula v vars next base out (base + 1))
  | .branch test yes no, old, out, base =>
      .disj (.conj (branchPrimitive v (vars old) test)
        (statementFormula v vars yes old out base))
        (.conj (.neg (branchPrimitive v (vars old) test))
          (statementFormula v vars no old out (base + statementSlots yes)))
  | .goto target, old, out, _ =>
      terminalPrimitive v (vars old) (vars out) (fun state => some (target state))
  | .halt, old, out, _ => terminalPrimitive v (vars old) (vars out) (fun _ => none)

private theorem cfg_eq_of_fields {tm : Turing.FinTM2} (c d : tm.Cfg)
    (hl : c.l = d.l) (hv : c.var = d.var) (hs : c.stk = d.stk) : c = d := by
  cases c
  cases d
  cases hl
  cases hv
  cases hs
  rfl

/-- Soundness of every compiled constructor, proved by recursion over the
actual original TM2 program. Encodings and bounds concern concrete stack
lists; no assumed statement/compiler relation is used. -/
theorem statementFormula_sound {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (q : Stmt tm.Γ tm.Λ tm.σ) (old out base : ℕ)
    (holds : (statementFormula v vars q old out base).eval a = true) :
    cfg out = stepAux q (cfg old).var (cfg old).stk := by
  induction q generalizing old out base with
  | push k f next ih =>
      simp only [statementFormula, Formula.eval, Bool.and_eq_true] at holds
      obtain ⟨hprim, hnext⟩ := holds
      have hfields := (eval_pushPrimitive v _ _ k f a _ _
        (encodes old) (encodes base) (bounded old) (bounded base)).mp hprim
      have h := ih base out (base + 1) hnext
      simpa only [stepAux, hfields.1, hfields.2] using h
  | peek k f next ih =>
      simp only [statementFormula, Formula.eval, Bool.and_eq_true] at holds
      obtain ⟨hprim, hnext⟩ := holds
      have hfields := (eval_peekPrimitive v _ _ k f a _ _
        (encodes old) (encodes base) (bounded old) (bounded base)).mp hprim
      have h := ih base out (base + 1) hnext
      simpa only [stepAux, hfields.1, hfields.2] using h
  | pop k f next ih =>
      simp only [statementFormula, Formula.eval, Bool.and_eq_true] at holds
      obtain ⟨hprim, hnext⟩ := holds
      have hfields := (eval_popPrimitive v _ _ k f a _ _
        (encodes old) (encodes base) (bounded old) (bounded base)).mp hprim
      have h := ih base out (base + 1) hnext
      simpa only [stepAux, hfields.1, hfields.2] using h
  | load f next ih =>
      simp only [statementFormula, Formula.eval, Bool.and_eq_true] at holds
      obtain ⟨hprim, hnext⟩ := holds
      have hfields := (eval_loadPrimitive v _ _ f a _ _
        (encodes old) (encodes base) (bounded old) (bounded base)).mp hprim
      have h := ih base out (base + 1) hnext
      simpa only [stepAux, hfields.1, hfields.2] using h
  | branch test yes no ihy ihn =>
      simp only [statementFormula, Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true] at holds
      obtain hyes | hno := holds
      · obtain ⟨hguard, hbody⟩ := hyes
        have ht := (eval_branchPrimitive v _ test a _ (encodes old)).mp hguard
        simpa only [stepAux, ht, Bool.cond_true] using ihy old out base hbody
      · obtain ⟨hguard, hbody⟩ := hno
        have hgfalse : (branchPrimitive v (vars old) test).eval a = false := by
          cases hg : (branchPrimitive v (vars old) test).eval a with
          | false => rfl
          | true => simp [hg] at hguard
        have ht : test (cfg old).var = false := by
          cases ht : test (cfg old).var with
          | false => rfl
          | true =>
              have hg := (eval_branchPrimitive v _ test a _ (encodes old)).mpr ht
              rw [hgfalse] at hg
              contradiction
        simpa only [stepAux, ht, Bool.cond_false] using
          ihn old out (base + statementSlots yes) hbody
  | goto target =>
      have hfields := (eval_terminalPrimitive v _ _ (fun state => some (target state)) a _ _
        (encodes old) (encodes out) (bounded old) (bounded out)).mp holds
      exact cfg_eq_of_fields _ _ hfields.2.2 hfields.1 hfields.2.1
  | halt =>
      have hfields := (eval_terminalPrimitive v _ _ (fun _ => none) a _ _
        (encodes old) (encodes out) (bounded old) (bounded out)).mp holds
      exact cfg_eq_of_fields _ _ hfields.2.2 hfields.1 hfields.2.1

end
end Complexity.Reduction

#print axioms Complexity.Reduction.statementFormula_sound
