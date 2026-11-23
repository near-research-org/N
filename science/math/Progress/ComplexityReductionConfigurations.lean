import ComplexityReductionPrimitives
import ComplexityReductionRows

/-! Every finite-alphabet verifier has an actual finite vocabulary, and the
Boolean validity constraints decode arbitrary satisfying assignments to real
TM2 configurations. No configuration-representation hypothesis is assumed. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Finite vocabularies exist for precisely the alphabet hypothesis in the
original polynomial-time benchmark, including every working stack. -/
def finiteVocabulary (tm : Turing.FinTM2) (hΓ : ∀ k, Finite (tm.Γ k)) : Vocabulary tm := by
  classical
  letI := tm.σFin
  letI := tm.ΛFin
  letI := tm.kFin
  letI (k : tm.K) : Finite (tm.Γ k) := hΓ k
  letI (k : tm.K) : Fintype (tm.Γ k) := Fintype.ofFinite (tm.Γ k)
  exact {
    registers := Fintype.card tm.σ
    register := Fintype.equivFin tm.σ
    labels := Fintype.card (Option tm.Λ)
    label := Fintype.equivFin (Option tm.Λ)
    symbols := fun k => Fintype.card (Option (tm.Γ k))
    symbol := fun k => Fintype.equivFin (Option (tm.Γ k))
    tapes := Fintype.card tm.K
    tape := Fintype.equivFin tm.K
  }

theorem finiteVocabulary_exists (tm : Turing.FinTM2) (hΓ : ∀ k, Finite (tm.Γ k)) :
    Nonempty (Vocabulary tm) := ⟨finiteVocabulary tm hΓ⟩

/-- Validity of one complete bounded configuration, including all working
stacks and both finite-control fields. -/
def configValidity {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) : Formula :=
  .conj (oneHot (List.ofFn p.register))
    (.conj (oneHot (List.ofFn p.label))
      (allFin (fun j => rowValidityGate (v.symbol (v.tape.symm j))
        (p.tape (v.tape.symm j)))))

/-- Soundness constructs a genuine configuration from arbitrary satisfying
bits. Completeness holds for every bounded configuration represented by those
bits; both use the exact finite stack-list decoding theorem. -/
theorem eval_configValidity {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (a : ℕ → Bool) :
    (configValidity v p).eval a = true ↔
      ∃ c : tm.Cfg, EncodesConfig v p a c ∧ ∀ k, (c.stk k).length ≤ H := by
  classical
  simp only [configValidity, Formula.eval, Bool.and_eq_true,
    eval_oneHot_iff_selects, eval_allFin, eval_rowValidityGate]
  constructor
  · rintro ⟨⟨r, hr⟩, ⟨⟨l, hl⟩, hrows⟩⟩
    have h : ∀ k, ∃ xs : List (tm.Γ k), xs.length ≤ H ∧
        EncodesCells (v.symbol k) (p.tape k) a xs := by
      intro k
      obtain ⟨j, rfl⟩ := v.tape.symm.surjective k
      exact hrows j
    choose contents hsize henc using h
    refine ⟨⟨v.label.symm l, v.register.symm r, contents⟩, ?_, hsize⟩
    exact ⟨by simpa using hr, by simpa using hl, henc⟩
  · rintro ⟨c, hc, hsize⟩
    refine ⟨⟨v.register c.var, hc.1⟩, ⟨⟨v.label c.l, hc.2.1⟩, ?_⟩⟩
    intro j
    exact ⟨c.stk (v.tape.symm j), hsize _, hc.2.2 _⟩

/-- Decoding also preserves the exact bounded configuration: the finite
control signals and every list cell uniquely determine all its fields. -/
theorem encodesConfig_unique {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (a : ℕ → Bool) (c d : tm.Cfg)
    (hc : EncodesConfig v p a c) (hd : EncodesConfig v p a d)
    (ch : ∀ k, (c.stk k).length ≤ H) (dh : ∀ k, (d.stk k).length ≤ H) : c = d := by
  classical
  have hr : c.var = d.var := by
    apply v.register.injective
    have htrue := ((selects_iff a p.register (v.register c.var)).mp hc.1).1
    exact ((selects_iff a p.register (v.register d.var)).mp hd.1).2 _ htrue
  have hl : c.l = d.l := by
    apply v.label.injective
    have htrue := ((selects_iff a p.label (v.label c.l)).mp hc.2.1).1
    exact ((selects_iff a p.label (v.label d.l)).mp hd.2.1).2 _ htrue
  have hs : c.stk = d.stk := by
    funext k
    apply bounded_cells_eq (ch k) (dh k)
    intro i hi
    have hbits := (hc.2.2 k ⟨i, hi⟩ (v.symbol k (cell (c.stk k) i))).symm.trans
      (hd.2.2 k ⟨i, hi⟩ (v.symbol k (cell (c.stk k) i)))
    simp only [Equiv.symm_apply_apply, decide_true] at hbits
    have he : cell (d.stk k) i = cell (c.stk k) i := by
      exact of_decide_eq_true hbits.symm
    exact he.symm
  cases c
  cases d
  simp_all

end
end Complexity.Reduction

#print axioms Complexity.Reduction.finiteVocabulary_exists
#print axioms Complexity.Reduction.eval_configValidity
#print axioms Complexity.Reduction.encodesConfig_unique
