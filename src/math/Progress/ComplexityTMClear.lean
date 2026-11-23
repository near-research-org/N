import ComplexityTMTransfer

/-! Real finite-stack cleanup code, with bounded executions. This discharges
one of the final-state conditions required by Turing.haltList. -/
namespace Complexity.TMClear

open Turing.TM2
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def code (src : K) (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
    (loop next : Λ) : Stmt Γ Λ σ :=
  .pop src put (.branch (fun s => (get s).isSome)
    (.goto (fun _ => loop)) (.goto (fun _ => next)))

variable (src : K) (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
variable (hget : ∀ v b, get (put v b) = b)
variable (hput : ∀ v a b, put (put v a) b = put v b)
variable (loop next : Λ) (M : Λ → Stmt Γ Λ σ)
variable (hM : M loop = code src get put loop next)

include hget hM

theorem step_cons (base : ∀ k, List (Γ k)) (v : σ) (a : Γ src) (xs : List (Γ src)) :
    step M ⟨some loop, v, Function.update base src (a :: xs)⟩ =
      some ⟨some loop, put v (some a), Function.update base src xs⟩ := by
  simp [step, hM, code, stepAux, hget, Function.update_idem]

theorem step_nil (base : ∀ k, List (Γ k)) (v : σ) :
    step M ⟨some loop, v, Function.update base src []⟩ =
      some ⟨some next, put v none, Function.update base src []⟩ := by
  simp [step, hM, code, stepAux, hget, Function.update_idem]

include hput

/-- Clearing an arbitrary finite stack takes its length plus one real TM2
transitions. Other stacks and all state fields outside put are preserved. -/
def run (base : ∀ k, List (Γ k)) (xs : List (Γ src)) (v : σ) :
    StateTransition.EvalsToInTime (step M)
      ⟨some loop, v, Function.update base src xs⟩
      (some ⟨some next, put v none, Function.update base src []⟩)
      (xs.length + 1) := by
  induction xs generalizing v with
  | nil =>
      refine ⟨⟨1, ?_⟩, by simp⟩
      simpa [flip] using step_nil src get put hget loop next M hM base v
  | cons a xs ih =>
      have first : StateTransition.EvalsToInTime (step M)
          ⟨some loop, v, Function.update base src (a :: xs)⟩
          (some ⟨some loop, put v (some a), Function.update base src xs⟩) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        simpa [flip] using step_cons src get put hget loop next M hM base v a xs
      have rest := ih (put v (some a))
      have both := StateTransition.EvalsToInTime.trans (step M) 1 (xs.length + 1)
        _ _ _ first rest
      simpa [hput, Nat.add_assoc] using both

end Complexity.TMClear

#print axioms Complexity.TMClear.step_cons
#print axioms Complexity.TMClear.step_nil
#print axioms Complexity.TMClear.run
