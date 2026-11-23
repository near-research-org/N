import ComplexityReductionStackGates
import ComplexityReductionFiniteGates
import Definitions

/-! Concrete full-stack primitive gates for the actual finite TM2 state.
The finite choice tables enumerate register/symbol values of the fixed
machine; they do not enumerate configurations or bounded stack contents. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Select a formula from a fixed finite register. -/
def selectedFormula {n : ℕ} (p : Fin n → ℕ) (body : Fin n → Formula) : Formula :=
  anyFin (fun i => .conj (.var (p i)) (body i))

theorem eval_selectedFormula {n : ℕ} (a : ℕ → Bool) (p : Fin n → ℕ)
    (body : Fin n → Formula) (i : Fin n) (hp : Selects a p i) :
    (selectedFormula p body).eval a = true ↔ (body i).eval a = true := by
  simp only [selectedFormula, eval_anyFin, Formula.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, hb⟩
    have hji := ((selects_iff a p i).mp hp).2 j hj
    simpa [hji] using hb
  · intro hb
    exact ⟨i, ((selects_iff a p i).mp hp).1, hb⟩

/-- Fixed finite alphabets used to encode each genuine machine field. -/
structure Vocabulary (tm : Turing.FinTM2) where
  registers : ℕ
  register : tm.σ ≃ Fin registers
  labels : ℕ
  label : Option tm.Λ ≃ Fin labels
  symbols : tm.K → ℕ
  symbol : ∀ k, Option (tm.Γ k) ≃ Fin (symbols k)
  tapes : ℕ
  tape : tm.K ≃ Fin tapes

/-- Propositional addresses for one configuration. -/
structure ConfigVars {tm : Turing.FinTM2} (v : Vocabulary tm) (H : ℕ) where
  register : Fin v.registers → ℕ
  label : Fin v.labels → ℕ
  tape : ∀ k, Fin H → Fin (v.symbols k) → ℕ

/-- The local correctness statements refer to the original machine fields. -/
def EncodesConfig {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (a : ℕ → Bool) (c : tm.Cfg) : Prop := by
  classical
  exact Selects a p.register (v.register c.var) ∧
  Selects a p.label (v.label c.l) ∧
  ∀ k, EncodesCells (v.symbol k) (p.tape k) a (c.stk k)

/-- Register update table, finite for every fixed original verifier. -/
def registerGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) : Formula :=
  selectedFormula old.register (fun i => .var (new.register (v.register (f (v.register.symm i)))))

theorem eval_registerGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d) :
    (registerGate v old new f).eval a = true ↔ d.var = f c.var := by
  classical
  rw [registerGate, eval_selectedFormula a _ _ _ hc.1]
  simp only [Formula.eval, Equiv.symm_apply_apply]
  rw [hd.1 (v.register (f c.var)), decide_eq_true_eq, v.register.injective.eq_iff]
  exact eq_comm

/-- Copy every stack, using linearly many local cell constraints. -/
def copyTapesGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) : Formula :=
  allFin (fun j => copyGate (old.tape (v.tape.symm j)) (new.tape (v.tape.symm j)))

/-- Copy every stack except the one updated by the instruction. -/
def otherTapesGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) : Formula := by
  classical
  exact allFin (fun j => if v.tape.symm j = k then top else
    copyGate (old.tape (v.tape.symm j)) (new.tape (v.tape.symm j)))

theorem eval_copyTapesGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ k, (c.stk k).length ≤ H) (dh : ∀ k, (d.stk k).length ≤ H) :
    (copyTapesGate v old new).eval a = true ↔ d.stk = c.stk := by
  classical
  simp only [copyTapesGate, eval_allFin,
    eval_copyGate (v.symbol _) a _ _ _ _ (ch _) (dh _) (hc.2.2 _) (hd.2.2 _)]
  constructor
  · intro h; funext k
    have hh := h (v.tape k)
    rw [v.tape.symm_apply_apply k] at hh
    exact hh
  · intro h j; rw [h]

theorem eval_otherTapesGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ j, (c.stk j).length ≤ H) (dh : ∀ j, (d.stk j).length ≤ H) :
    (otherTapesGate v old new k).eval a = true ↔ ∀ j, j ≠ k → d.stk j = c.stk j := by
  classical
  simp only [otherTapesGate, eval_allFin]
  constructor
  · intro h j hj
    have hh := h (v.tape j)
    rw [v.tape.symm_apply_apply j] at hh
    simpa [hj, eval_copyGate (v.symbol j) a _ _ _ _ (ch j) (dh j)
      (hc.2.2 j) (hd.2.2 j)] using hh
  · intro h j
    by_cases hj : v.tape.symm j = k
    · simp [hj]
    · simp only [hj, if_false]
      exact (eval_copyGate (v.symbol _) a _ _ _ _ (ch _) (dh _)
        (hc.2.2 _) (hd.2.2 _)).mpr (h _ hj)

/-- Concrete gate for TM2's load primitive, including untouched stacks. -/
def loadPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) : Formula :=
  .conj (registerGate v old new f) (copyTapesGate v old new)

theorem eval_loadPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (f : tm.σ → tm.σ) (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ k, (c.stk k).length ≤ H) (dh : ∀ k, (d.stk k).length ≤ H) :
    (loadPrimitive v old new f).eval a = true ↔ d.var = f c.var ∧ d.stk = c.stk := by
  simp only [loadPrimitive, Formula.eval, Bool.and_eq_true,
    eval_registerGate v old new f a c d hc hd,
    eval_copyTapesGate v old new a c d hc hd ch dh]

/-- Concrete gate for TM2 push: the symbol comes from the old register. -/
def pushPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → tm.Γ k) : Formula :=
  .conj (registerGate v old new id)
    (.conj (selectedFormula old.register (fun i =>
      pushGate (v.symbol k) (f (v.register.symm i)) (old.tape k) (new.tape k)))
      (otherTapesGate v old new k))

theorem eval_pushPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → tm.Γ k)
    (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ j, (c.stk j).length ≤ H) (dh : ∀ j, (d.stk j).length ≤ H) :
    (pushPrimitive v old new k f).eval a = true ↔
      d.var = c.var ∧ d.stk = Function.update c.stk k (f c.var :: c.stk k) := by
  classical
  simp only [pushPrimitive, Formula.eval, Bool.and_eq_true,
    eval_registerGate v old new id a c d hc hd,
    eval_selectedFormula a _ _ _ hc.1, Equiv.symm_apply_apply,
    eval_pushGate (v.symbol k) a _ _ _ _ _ (ch k) (dh k) (hc.2.2 k) (hd.2.2 k),
    eval_otherTapesGate v old new k a c d hc hd ch dh, id_eq]
  constructor
  · rintro ⟨hv, hk, ho⟩
    refine ⟨hv, ?_⟩
    funext j
    by_cases hj : j = k
    · subst j; simpa using hk
    · simpa [hj] using ho j hj
  · rintro ⟨hv, hs⟩
    refine ⟨hv, ?_, ?_⟩
    · simpa using congrFun hs k
    · intro j hj; simpa [hj] using congrFun hs j

/-- A terminal instruction also fixes the exact next label. -/
def terminalPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (label : tm.σ → Option tm.Λ) : Formula :=
  .conj (loadPrimitive v old new id)
    (selectedFormula old.register (fun i =>
      .var (new.label (v.label (label (v.register.symm i))))))

theorem eval_terminalPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (label : tm.σ → Option tm.Λ)
    (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ j, (c.stk j).length ≤ H) (dh : ∀ j, (d.stk j).length ≤ H) :
    (terminalPrimitive v old new label).eval a = true ↔
      d.var = c.var ∧ d.stk = c.stk ∧ d.l = label c.var := by
  classical
  simp only [terminalPrimitive, Formula.eval, Bool.and_eq_true,
    eval_loadPrimitive v old new id a c d hc hd ch dh, id_eq,
    eval_selectedFormula a _ _ _ hc.1, Equiv.symm_apply_apply]
  rw [hd.2.1 (v.label (label c.var)), decide_eq_true_eq, v.label.injective.eq_iff]
  tauto

/-- Inspect the first bounded cell, with an exact empty-stack case at H = 0. -/
def headFormula {α : Type} {M : ℕ} (e : Option α ≃ Fin M)
    (body : Option α → Formula) : {H : ℕ} → (Fin H → Fin M → ℕ) → Formula
  | 0, _ => body none
  | _ + 1, p => selectedFormula (p 0) (fun s => body (e.symm s))

theorem eval_headFormula {α : Type} [DecidableEq α] {M H : ℕ}
    (e : Option α ≃ Fin M) (body : Option α → Formula)
    (p : Fin H → Fin M → ℕ) (a : ℕ → Bool) (xs : List α)
    (hx : xs.length ≤ H) (hp : EncodesCells e p a xs) :
    (headFormula e body p).eval a = true ↔ (body xs.head?).eval a = true := by
  cases H with
  | zero =>
      have he : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)
      subst xs
      rfl
  | succ H =>
      have hs : Selects a (p 0) (e xs.head?) := by
        intro s
        rw [hp 0 s]
        congr 1
        apply propext
        have hh : cell xs 0 = xs.head? := by cases xs <;> rfl
        change cell xs 0 = e.symm s ↔ s = e xs.head?
        rw [hh]
        exact (e.apply_eq_iff_eq_symm_apply).symm.trans eq_comm
      simp only [headFormula, eval_selectedFormula a _ _ _ hs, Equiv.symm_apply_apply]

/-- Actual peek/pop register update table: old register plus observed symbol. -/
def readRegisterGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) : Formula :=
  selectedFormula old.register (fun i => headFormula (v.symbol k)
    (fun symbol => .var (new.register (v.register (f (v.register.symm i) symbol))))
    (old.tape k))

theorem eval_readRegisterGate {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ)
    (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : (c.stk k).length ≤ H) :
    (readRegisterGate v old new k f).eval a = true ↔ d.var = f c.var (c.stk k).head? := by
  classical
  rw [readRegisterGate, eval_selectedFormula a _ _ _ hc.1]
  simp only [Equiv.symm_apply_apply]
  rw [eval_headFormula (v.symbol k) _ _ a _ ch (hc.2.2 k)]
  simp only [Formula.eval]
  rw [hd.1 _, decide_eq_true_eq, v.register.injective.eq_iff]
  exact eq_comm

/-- Concrete gate for peek, preserving every stack. -/
def peekPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) : Formula :=
  .conj (readRegisterGate v old new k f) (copyTapesGate v old new)

theorem eval_peekPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ)
    (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ j, (c.stk j).length ≤ H) (dh : ∀ j, (d.stk j).length ≤ H) :
    (peekPrimitive v old new k f).eval a = true ↔
      d.var = f c.var (c.stk k).head? ∧ d.stk = c.stk := by
  simp only [peekPrimitive, Formula.eval, Bool.and_eq_true,
    eval_readRegisterGate v old new k f a c d hc hd (ch k),
    eval_copyTapesGate v old new a c d hc hd ch dh]

/-- Concrete gate for pop, including the observed symbol's register effect. -/
def popPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) : Formula :=
  .conj (readRegisterGate v old new k f)
    (.conj (popGate (v.symbol k) (old.tape k) (new.tape k)) (otherTapesGate v old new k))

theorem eval_popPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old new : ConfigVars v H) (k : tm.K) (f : tm.σ → Option (tm.Γ k) → tm.σ)
    (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v old a c) (hd : EncodesConfig v new a d)
    (ch : ∀ j, (c.stk j).length ≤ H) (dh : ∀ j, (d.stk j).length ≤ H) :
    (popPrimitive v old new k f).eval a = true ↔
      d.var = f c.var (c.stk k).head? ∧ d.stk = Function.update c.stk k (c.stk k).tail := by
  classical
  simp only [popPrimitive, Formula.eval, Bool.and_eq_true,
    eval_readRegisterGate v old new k f a c d hc hd (ch k),
    eval_popGate (v.symbol k) a _ _ _ _ (ch k) (dh k) (hc.2.2 k) (hd.2.2 k),
    eval_otherTapesGate v old new k a c d hc hd ch dh]
  constructor
  · rintro ⟨hv, hk, ho⟩
    refine ⟨hv, ?_⟩
    funext j
    by_cases hj : j = k
    · subst j; simpa using hk
    · simpa [hj] using ho j hj
  · rintro ⟨hv, hs⟩
    refine ⟨hv, ?_, ?_⟩
    · simpa using congrFun hs k
    · intro j hj; simpa [hj] using congrFun hs j

/-- Concrete finite-control branch guard. -/
def branchPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old : ConfigVars v H) (test : tm.σ → Bool) : Formula :=
  selectedFormula old.register (fun i => if test (v.register.symm i) then top else bottom)

theorem eval_branchPrimitive {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (old : ConfigVars v H) (test : tm.σ → Bool) (a : ℕ → Bool) (c : tm.Cfg)
    (hc : EncodesConfig v old a c) :
    (branchPrimitive v old test).eval a = true ↔ test c.var = true := by
  rw [branchPrimitive, eval_selectedFormula a _ _ _ hc.1]
  simp only [Equiv.symm_apply_apply]
  cases ht : test c.var <;> simp [ht]

end
end Complexity.Reduction

#print axioms Complexity.Reduction.eval_loadPrimitive
#print axioms Complexity.Reduction.eval_pushPrimitive
#print axioms Complexity.Reduction.eval_terminalPrimitive

#print axioms Complexity.Reduction.eval_peekPrimitive
#print axioms Complexity.Reduction.eval_popPrimitive
#print axioms Complexity.Reduction.eval_branchPrimitive
