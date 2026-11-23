import ComplexityReductionConfigurations
import ComplexityReductionPrimitiveBounds

/-! A literal finite configuration endpoint, in the benchmark's actual SAT
syntax. All registers, labels and bounded working-stack cells are constrained. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Specify a complete bounded machine configuration with literal fields. -/
def fixedConfigFormula {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (target : tm.Cfg) : Formula :=
  .conj (.var (p.register (v.register target.var)))
    (.conj (.var (p.label (v.label target.l)))
      (allFin (fun j => allFin (fun i : Fin H =>
        isSymbol (v.symbol (v.tape.symm j)) (p.tape (v.tape.symm j) i)
          (cell (target.stk (v.tape.symm j)) i.val)))))

/-- Endpoint satisfaction is exact configuration equality, not merely an
accepting-control test or comparison of an output prefix. -/
theorem eval_fixedConfigFormula {tm : Turing.FinTM2} (v : Vocabulary tm) {H : ℕ}
    (p : ConfigVars v H) (a : ℕ → Bool) (c target : tm.Cfg)
    (hc : EncodesConfig v p a c)
    (ch : ∀ k, (c.stk k).length ≤ H) (th : ∀ k, (target.stk k).length ≤ H) :
    (fixedConfigFormula v p target).eval a = true ↔ c = target := by
  classical
  simp only [fixedConfigFormula, Formula.eval, Bool.and_eq_true, eval_allFin]
  rw [hc.1 _, hc.2.1 _, decide_eq_true_eq, decide_eq_true_eq,
    v.register.injective.eq_iff, v.label.injective.eq_iff]
  simp only [eval_isSymbol (v.symbol _) a _ _ _ (hc.2.2 _ _)]
  constructor
  · rintro ⟨hv, hl, hs⟩
    have hstack : c.stk = target.stk := by
      funext k
      apply bounded_cells_eq (ch k) (th k)
      intro i hi
      have hh := hs (v.tape k) ⟨i, hi⟩
      rw [v.tape.symm_apply_apply k] at hh
      exact hh
    cases c
    cases target
    simp_all
  · rintro rfl
    simp

/-- Actual binary serialization includes the unary natural-number variable
addresses and every stack cell. -/
theorem fixedConfigFormula_encoded_bound {tm : Turing.FinTM2} (v : Vocabulary tm)
    {H : ℕ} (p : ConfigVars v H) (target : tm.Cfg) (V : ℕ)
    (hp : ConfigVarsBound p V) :
    (fixedConfigFormula v p target).encode.length ≤
      v.tapes * (H * (V + 5) + 12) + 2 * V + 20 := by
  classical
  have hs : (allFin (fun j => allFin (fun i : Fin H =>
      isSymbol (v.symbol (v.tape.symm j)) (p.tape (v.tape.symm j) i)
        (cell (target.stk (v.tape.symm j)) i.val)))).encode.length ≤
      v.tapes * (H * (V + 5) + 12) + 10 := by
    apply allFin_encoded_bound
    intro j
    apply allFin_encoded_bound
    intro i
    exact isSymbol_encoded_bound _ _ _ V (hp.2.2 _ i)
  have hr := hp.1 (v.register target.var)
  have hl := hp.2.1 (v.label target.l)
  simp only [fixedConfigFormula, conj_encoded_length]
  simp only [Formula.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

end
end Complexity.Reduction

#print axioms Complexity.Reduction.eval_fixedConfigFormula
#print axioms Complexity.Reduction.fixedConfigFormula_encoded_bound
