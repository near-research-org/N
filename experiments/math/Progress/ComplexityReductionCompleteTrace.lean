import ComplexityReductionStatement
import ComplexityReductionBounds

/-! Constructed intermediate configurations for the actual recursive TM2
statement compiler. Both branch arms receive witnesses, so their allocated
scratch intervals are filled independently of which guard is selected. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
open Turing.TM2

/-- The actual register and stacks immediately after a push. The label is
irrelevant inside a macrostatement and is fixed to `none`. -/
def pushCfg {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → tm.Γ k) : tm.Cfg :=
  ⟨none, c.var, Function.update c.stk k (f c.var :: c.stk k)⟩

/-- The actual register and stacks immediately after a peek. -/
def peekCfg {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) : tm.Cfg :=
  ⟨none, f c.var (c.stk k).head?, c.stk⟩

/-- The actual register and stacks immediately after a pop. -/
def popCfg {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) : tm.Cfg :=
  ⟨none, f c.var (c.stk k).head?, Function.update c.stk k (c.stk k).tail⟩

/-- The actual register and stacks immediately after a load. -/
def loadCfg {tm : Turing.FinTM2} (c : tm.Cfg) (f : tm.σ → tm.σ) : tm.Cfg :=
  ⟨none, f c.var, c.stk⟩

/-- Scratch values are constructed by executing the primitive operations of
both syntactic branches. No existential trace or compiler oracle is assumed. -/
def statementWitness {tm : Turing.FinTM2} : Stmt tm.Γ tm.Λ tm.σ → tm.Cfg → List tm.Cfg
  | .push k f next, c => pushCfg c k f :: statementWitness next (pushCfg c k f)
  | .peek k f next, c => peekCfg c k f :: statementWitness next (peekCfg c k f)
  | .pop k f next, c => popCfg c k f :: statementWitness next (popCfg c k f)
  | .load f next, c => loadCfg c f :: statementWitness next (loadCfg c f)
  | .branch _ yes no, c => statementWitness yes c ++ statementWitness no c
  | .goto _, _ => []
  | .halt, _ => []

@[simp] theorem statementWitness_length {tm : Turing.FinTM2}
    (q : Stmt tm.Γ tm.Λ tm.σ) (c : tm.Cfg) :
    (statementWitness q c).length = statementSlots q := by
  induction q generalizing c with
  | push k f next ih | peek k f next ih | pop k f next ih | load f next ih =>
      simp [statementWitness, statementSlots, ih, Nat.add_comm]
  | branch test yes no ihy ihn => simp [statementWitness, statementSlots, ihy, ihn]
  | goto target => rfl
  | halt => rfl

theorem pushCfg_stack_length {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → tm.Γ k) (j : tm.K) :
    ((pushCfg c k f).stk j).length ≤ (c.stk j).length + 1 := by
  by_cases hj : j = k
  · subst j; simp [pushCfg]
  · simp [pushCfg, hj]

theorem peekCfg_stack_length {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (j : tm.K) :
    ((peekCfg c k f).stk j).length = (c.stk j).length := rfl

theorem popCfg_stack_length {tm : Turing.FinTM2} (c : tm.Cfg) (k : tm.K)
    (f : tm.σ → Option (tm.Γ k) → tm.σ) (j : tm.K) :
    ((popCfg c k f).stk j).length ≤ (c.stk j).length := by
  by_cases hj : j = k
  · subst j; simp [popCfg]
  · simp [popCfg, hj]

theorem loadCfg_stack_length {tm : Turing.FinTM2} (c : tm.Cfg)
    (f : tm.σ → tm.σ) (j : tm.K) :
    ((loadCfg c f).stk j).length = (c.stk j).length := rfl

/-- Every intermediate configuration, including the unselected branch's
scratch values, respects the structural maximum-push bound. -/
theorem statementWitness_height {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ)
    (c d : tm.Cfg) (hd : d ∈ statementWitness q c) (k : tm.K) :
    (d.stk k).length ≤ (c.stk k).length + pushes q := by
  induction q generalizing c d with
  | push j f next ih =>
      simp only [statementWitness, List.mem_cons] at hd
      have hfirst := pushCfg_stack_length c j f k
      simp only [pushes]
      rcases hd with rfl | hd
      · omega
      · have hrest := ih (pushCfg c j f) d hd
        omega
  | peek j f next ih =>
      simp only [statementWitness, List.mem_cons] at hd
      simp only [pushes]
      rcases hd with rfl | hd
      · simp only [peekCfg_stack_length]; omega
      · simpa only [peekCfg_stack_length] using ih (peekCfg c j f) d hd
  | pop j f next ih =>
      simp only [statementWitness, List.mem_cons] at hd
      have hfirst := popCfg_stack_length c j f k
      simp only [pushes]
      rcases hd with rfl | hd
      · omega
      · have hrest := ih (popCfg c j f) d hd
        omega
  | load f next ih =>
      simp only [statementWitness, List.mem_cons] at hd
      simp only [pushes]
      rcases hd with rfl | hd
      · simp only [loadCfg_stack_length]; omega
      · simpa only [loadCfg_stack_length] using ih (loadCfg c f) d hd
  | branch test yes no ihy ihn =>
      simp only [statementWitness, List.mem_append] at hd
      simp only [pushes]
      rcases hd with hd | hd
      · exact (ihy c d hd).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
      · exact (ihn c d hd).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
  | goto target => simp only [statementWitness, List.not_mem_nil] at hd
  | halt => simp only [statementWitness, List.not_mem_nil] at hd

/-- A fixed stack allocation suffices whenever it includes the initial
height plus the macrostatement's actual maximum number of pushes. -/
theorem statementWitness_bounded {tm : Turing.FinTM2} (q : Stmt tm.Γ tm.Λ tm.σ)
    (c : tm.Cfg) (H : ℕ) (hbound : ∀ k, (c.stk k).length + pushes q ≤ H)
    (d : tm.Cfg) (hd : d ∈ statementWitness q c) (k : tm.K) :
    (d.stk k).length ≤ H :=
  (statementWitness_height q c d hd k).trans (hbound k)

end Complexity.Reduction

#print axioms Complexity.Reduction.statementWitness_length
#print axioms Complexity.Reduction.statementWitness_height
#print axioms Complexity.Reduction.statementWitness_bounded
