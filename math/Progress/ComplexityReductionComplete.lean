import ComplexityReductionCompleteTrace
import ComplexityReductionCompleteStorage

/-! The reverse direction of the actual recursive Boolean compiler. The
fresh scratch list is explicitly produced by execution of the statement. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2
noncomputable section

/-- Every actual statement execution satisfies its compiled formula when
its explicitly constructed intermediate states occupy the reserved slots. -/
theorem statementFormula_complete {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (q : Stmt tm.Γ tm.Λ tm.σ) (old out base : ℕ)
    (scratch : Stores cfg base (statementWitness q (cfg old)))
    (result : cfg out = stepAux q (cfg old).var (cfg old).stk) :
    (statementFormula v vars q old out base).eval a = true := by
  induction q generalizing old out base with
  | push k f next ih =>
      have hs := (stores_cons_iff cfg base _ _).mp scratch
      simp only [statementFormula, Formula.eval, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply (eval_pushPrimitive v _ _ k f a _ _
          (encodes old) (encodes base) (bounded old) (bounded base)).mpr
        rw [hs.1]
        exact ⟨rfl, rfl⟩
      · apply ih base out (base + 1)
        · simpa only [hs.1] using hs.2
        · simpa only [hs.1, pushCfg, stepAux] using result
  | peek k f next ih =>
      have hs := (stores_cons_iff cfg base _ _).mp scratch
      simp only [statementFormula, Formula.eval, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply (eval_peekPrimitive v _ _ k f a _ _
          (encodes old) (encodes base) (bounded old) (bounded base)).mpr
        rw [hs.1]
        exact ⟨rfl, rfl⟩
      · apply ih base out (base + 1)
        · simpa only [hs.1] using hs.2
        · simpa only [hs.1, peekCfg, stepAux] using result
  | pop k f next ih =>
      have hs := (stores_cons_iff cfg base _ _).mp scratch
      simp only [statementFormula, Formula.eval, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply (eval_popPrimitive v _ _ k f a _ _
          (encodes old) (encodes base) (bounded old) (bounded base)).mpr
        rw [hs.1]
        exact ⟨rfl, rfl⟩
      · apply ih base out (base + 1)
        · simpa only [hs.1] using hs.2
        · simpa only [hs.1, popCfg, stepAux] using result
  | load f next ih =>
      have hs := (stores_cons_iff cfg base _ _).mp scratch
      simp only [statementFormula, Formula.eval, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply (eval_loadPrimitive v _ _ f a _ _
          (encodes old) (encodes base) (bounded old) (bounded base)).mpr
        rw [hs.1]
        exact ⟨rfl, rfl⟩
      · apply ih base out (base + 1)
        · simpa only [hs.1] using hs.2
        · simpa only [hs.1, loadCfg, stepAux] using result
  | branch test yes no ihy ihn =>
      have hs := (stores_append_iff cfg base _ _).mp scratch
      simp only [statementFormula, Formula.eval, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true]
      cases ht : test (cfg old).var with
      | true =>
          left
          refine ⟨(eval_branchPrimitive v _ test a _ (encodes old)).mpr ht, ?_⟩
          apply ihy old out base hs.1
          simpa only [stepAux, ht, Bool.cond_true] using result
      | false =>
          right
          refine ⟨?_, ?_⟩
          · cases hg : (branchPrimitive v (vars old) test).eval a with
            | false => rfl
            | true =>
                have he := (eval_branchPrimitive v _ test a _ (encodes old)).mp hg
                simp [ht] at he
          · apply ihn old out (base + statementSlots yes)
            · simpa only [statementWitness_length] using hs.2
            · simpa only [stepAux, ht, Bool.cond_false] using result
  | goto label =>
      apply (eval_terminalPrimitive v _ _ (fun state => some (label state)) a _ _
        (encodes old) (encodes out) (bounded old) (bounded out)).mpr
      rw [result]
      exact ⟨rfl, rfl, rfl⟩
  | halt =>
      apply (eval_terminalPrimitive v _ _ (fun _ => none) a _ _
        (encodes old) (encodes out) (bounded old) (bounded out)).mpr
      rw [result]
      exact ⟨rfl, rfl, rfl⟩

/-- With its concrete execution witness stored, compilation has both semantic
directions, rather than merely ruling out false accepting transitions. -/
theorem statementFormula_iff_execution {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (vars : ℕ → ConfigVars v H) (a : ℕ → Bool) (cfg : ℕ → tm.Cfg)
    (encodes : ∀ i, EncodesConfig v (vars i) a (cfg i))
    (bounded : ∀ i k, ((cfg i).stk k).length ≤ H)
    (q : Stmt tm.Γ tm.Λ tm.σ) (old out base : ℕ)
    (scratch : Stores cfg base (statementWitness q (cfg old))) :
    (statementFormula v vars q old out base).eval a = true ↔
      cfg out = stepAux q (cfg old).var (cfg old).stk :=
  ⟨statementFormula_sound v vars a cfg encodes bounded q old out base,
    statementFormula_complete v vars a cfg encodes bounded q old out base scratch⟩

end
end Complexity.Reduction

#print axioms Complexity.Reduction.statementFormula_complete
#print axioms Complexity.Reduction.statementFormula_iff_execution
