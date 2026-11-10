import ComplexityReductionFormulaInputGates
import ComplexityReductionFormulaInputShape

/-! A concrete polynomial-size initial-state formula for an arbitrary original
NP verifier. Certificate bits remain unconstrained Boolean choices inside a
bounded tagged suffix, rather than an enumeration of certificates. -/
set_option backward.isDefEq.respectTransparency false
namespace Complexity.Reduction
noncomputable section

theorem eval_inputStackFormula {α : Type} [DecidableEq α] {M H : ℕ}
    (e : Option α ≃ Fin M) (left right : Bool → α) (x : Word) (B : ℕ)
    (p : Fin H → Fin M → ℕ) (a : ℕ → Bool) (xs : List α)
    (hp : EncodesCells e p a xs) :
    (inputStackFormula e left right x B p).eval a = true ↔ InputCells left right x B H xs := by
  simp only [inputStackFormula, eval_allFin, eval_inputCellFormula e left right x B _ _ a _ (hp _)]
  constructor
  · intro h i hi; exact h ⟨i, hi⟩
  · intro h i; exact h i.val i.isLt

/-- Original tagged product encoding translated to the machine alphabet. -/
theorem verifierInput_eq {verify} (machine : VerifierMachine verify) (x certificate : Word) :
    verifierInput machine x certificate =
      x.map (fun b => machine.inputAlphabet.invFun (Sum.inl b)) ++
      certificate.map (fun b => machine.inputAlphabet.invFun (Sum.inr b)) := by
  simp [verifierInput, certificateEncoding, Computability.encodingProd,
    Computability.encodingList, List.map_append, List.map_map, Function.comp_def]

/-- Only the genuine input stack may carry the tagged input and certificate. -/
def initialTapesFormula {verify} (machine : VerifierMachine verify)
    (v : Vocabulary machine.tm) {H : ℕ} (p : ConfigVars v H) (x : Word) (B : ℕ) : Formula := by
  classical
  exact allFin (fun j => if v.tape.symm j = machine.tm.k₀ then
    inputStackFormula (v.symbol machine.tm.k₀)
      (fun b => machine.inputAlphabet.invFun (Sum.inl b))
      (fun b => machine.inputAlphabet.invFun (Sum.inr b)) x B (p.tape machine.tm.k₀)
    else emptyStackFormula (v.symbol (v.tape.symm j)) (p.tape (v.tape.symm j)))

theorem eval_initialTapesFormula {verify} (machine : VerifierMachine verify)
    (v : Vocabulary machine.tm) {H : ℕ} (p : ConfigVars v H) (x : Word) (B : ℕ)
    (a : ℕ → Bool) (c : machine.tm.Cfg) (hc : EncodesConfig v p a c)
    (ch : ∀ k, (c.stk k).length ≤ H) :
    (initialTapesFormula machine v p x B).eval a = true ↔
      InputCells (fun b => machine.inputAlphabet.invFun (Sum.inl b))
        (fun b => machine.inputAlphabet.invFun (Sum.inr b)) x B H (c.stk machine.tm.k₀) ∧
      ∀ k, k ≠ machine.tm.k₀ → c.stk k = [] := by
  classical
  simp only [initialTapesFormula, eval_allFin]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hh := h (v.tape machine.tm.k₀)
      rw [v.tape.symm_apply_apply] at hh
      simp only [if_pos rfl] at hh
      exact (eval_inputStackFormula _ _ _ _ _ _ _ _ (hc.2.2 _)).mp hh
    · intro k hk
      have hh := h (v.tape k)
      rw [v.tape.symm_apply_apply] at hh
      simp only [if_neg hk] at hh
      exact (eval_emptyStackFormula _ _ _ _ (hc.2.2 _) (ch _)).mp hh
  · rintro ⟨hi, ho⟩ j
    by_cases hj : v.tape.symm j = machine.tm.k₀
    · simp only [if_pos hj]
      exact (eval_inputStackFormula _ _ _ _ _ _ _ _ (hc.2.2 _)).mpr hi
    · simp only [if_neg hj]
      exact (eval_emptyStackFormula _ _ _ _ (hc.2.2 _) (ch _)).mpr (ho _ hj)

/-- Fix the original initial finite state and label in addition to its stacks. -/
def initialFormula {verify} (machine : VerifierMachine verify)
    (v : Vocabulary machine.tm) {H : ℕ} (p : ConfigVars v H) (x : Word) (B : ℕ) : Formula :=
  .conj (.var (p.register (v.register machine.tm.initialState)))
    (.conj (.var (p.label (v.label (some machine.tm.main))))
      (initialTapesFormula machine v p x B))

private theorem initial_config_eq {tm : Turing.FinTM2} (c : tm.Cfg)
    (input : List (tm.Γ tm.k₀))
    (hv : c.var = tm.initialState) (hl : c.l = some tm.main)
    (hi : c.stk tm.k₀ = input) (ho : ∀ k, k ≠ tm.k₀ → c.stk k = []) :
    c = Turing.initList tm input := by
  have hs : c.stk = (Turing.initList tm input).stk := by
    funext k
    by_cases hk : k = tm.k₀
    · subst k; simpa [Turing.initList] using hi
    · simpa [Turing.initList, hk] using ho k hk
  cases c with
  | mk label state tapes =>
      simp only at hv hl hs
      cases hv
      cases hl
      cases hs
      rfl

/-- The complete initial formula has exactly the allowed original NP inputs.
Both directions preserve the original alphabet equivalence and exact state. -/
theorem eval_initialFormula {verify} (machine : VerifierMachine verify)
    (v : Vocabulary machine.tm) {H : ℕ} (p : ConfigVars v H) (x : Word) (B : ℕ)
    (a : ℕ → Bool) (c : machine.tm.Cfg) (hc : EncodesConfig v p a c)
    (ch : ∀ k, (c.stk k).length ≤ H) (hH : x.length + B ≤ H) :
    (initialFormula machine v p x B).eval a = true ↔
      ∃ certificate : Word, certificate.length ≤ B ∧
        c = Turing.initList machine.tm (verifierInput machine x certificate) := by
  classical
  simp only [initialFormula, Formula.eval, Bool.and_eq_true]
  rw [hc.1 _, hc.2.1 _, decide_eq_true_eq, decide_eq_true_eq,
    v.register.injective.eq_iff, v.label.injective.eq_iff,
    eval_initialTapesFormula machine v p x B a c hc ch,
    inputCells_iff _ _ x B H _ (ch _) hH]
  constructor
  · rintro ⟨hv, hl, ⟨certificate, hcert, hin⟩, hother⟩
    refine ⟨certificate, hcert, ?_⟩
    apply initial_config_eq c _ hv.symm hl.symm
    · exact hin.trans (verifierInput_eq machine x certificate).symm
    · exact hother
  · rintro ⟨certificate, hcert, rfl⟩
    refine ⟨rfl, rfl, ⟨certificate, hcert, ?_⟩, ?_⟩
    · simpa [Turing.initList] using verifierInput_eq machine x certificate
    · intro k hk; simp [Turing.initList, hk]

/-- Uniform serialized-size bound: only a constant number of literals per
bounded cell, with no factor exponential in the certificate bound. -/
theorem initialFormula_encoded_bound {verify} (machine : VerifierMachine verify)
    (v : Vocabulary machine.tm) {H : ℕ} (p : ConfigVars v H) (x : Word) (B V : ℕ)
    (hp : ConfigVarsBound p V) :
    (initialFormula machine v p x B).encode.length ≤
      v.tapes * (H * (3 * V + 15) + 12) + 2 * V + 20 := by
  classical
  have ht : (initialTapesFormula machine v p x B).encode.length ≤
      v.tapes * (H * (3 * V + 15) + 12) + 10 := by
    apply allFin_encoded_bound
    intro j
    split
    · exact inputStackFormula_encoded_bound _ _ _ _ _ _ V (hp.2.2 _)
    · have he := emptyStackFormula_encoded_bound (v.symbol (v.tape.symm j))
        (p.tape (v.tape.symm j)) V (hp.2.2 _)
      have hm := Nat.mul_le_mul_left H (show V + 5 ≤ 3 * V + 15 by omega)
      omega
  have hr := hp.1 (v.register machine.tm.initialState)
  have hl := hp.2.1 (v.label (some machine.tm.main))
  simp only [initialFormula, conj_encoded_length]
  simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

end
end Complexity.Reduction

#print axioms Complexity.Reduction.eval_initialFormula
#print axioms Complexity.Reduction.initialFormula_encoded_bound
