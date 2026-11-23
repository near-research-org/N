import ComplexityMachineSimulation

/-! Actual TM2 stack-transfer code and a composable execution proof. Each
iteration executes real pop/branch/push/goto statements, not a source cost
oracle. The theorem counts Mathlib TM2.step transitions exactly up to the
stated linear bound, and leaves arbitrary other stacks and registers intact. -/
namespace Complexity.TMTransfer

open Turing.TM2

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Pop the source; if nonempty, push the mapped symbol and loop, otherwise
jump to the caller's continuation. -/
def code (src dst : K) (symbol : Γ src) (map : Γ src → Γ dst)
    (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
    (loop next : Λ) : Stmt Γ Λ σ :=
  .pop src put (.branch (fun s => (get s).isSome)
    (.push dst (fun s => map ((get s).getD symbol)) (.goto (fun _ => loop)))
    (.goto (fun _ => next)))

/-- Source and destination content, with every other stack unchanged. -/
def stackView (base : ∀ k, List (Γ k)) (src dst : K)
    (xs : List (Γ src)) (ys : List (Γ dst)) : ∀ k, List (Γ k) :=
  Function.update (Function.update base src xs) dst ys

@[simp] theorem stackView_src (base : ∀ k, List (Γ k)) (src dst : K) (hne : src ≠ dst)
    (xs : List (Γ src)) (ys : List (Γ dst)) : stackView base src dst xs ys src = xs := by
  simp [stackView, hne]

@[simp] theorem stackView_dst (base : ∀ k, List (Γ k)) (src dst : K)
    (xs : List (Γ src)) (ys : List (Γ dst)) : stackView base src dst xs ys dst = ys := by
  simp [stackView]

theorem update_stackView_src (base : ∀ k, List (Γ k)) (src dst : K) (hne : src ≠ dst)
    (xs xs' : List (Γ src)) (ys : List (Γ dst)) :
    Function.update (stackView base src dst xs ys) src xs' = stackView base src dst xs' ys := by
  funext k
  by_cases hs : k = src
  · subst k; simp [stackView, hne]
  · by_cases hd : k = dst
    · subst k; simp [stackView, hs]
    · simp [stackView, hs, hd]

theorem update_stackView_dst (base : ∀ k, List (Γ k)) (src dst : K)
    (xs : List (Γ src)) (ys ys' : List (Γ dst)) :
    Function.update (stackView base src dst xs ys) dst ys' = stackView base src dst xs ys' := by
  simp [stackView, Function.update_idem]

variable (src dst : K) (hne : src ≠ dst) (symbol : Γ src) (map : Γ src → Γ dst)
variable (get : σ → Option (Γ src)) (put : σ → Option (Γ src) → σ)
variable (hget : ∀ v b, get (put v b) = b)
variable (hput : ∀ v a b, put (put v a) b = put v b)
variable (loop next : Λ) (M : Λ → Stmt Γ Λ σ)
variable (hM : M loop = code src dst symbol map get put loop next)

include hne hget hM

/-- One real machine step moves exactly one source symbol. -/
theorem step_cons (base : ∀ k, List (Γ k)) (v : σ)
    (a : Γ src) (xs : List (Γ src)) (ys : List (Γ dst)) :
    step M ⟨some loop, v, stackView base src dst (a :: xs) ys⟩ =
      some ⟨some loop, put v (some a), stackView base src dst xs (map a :: ys)⟩ := by
  simp [step, hM, code, stepAux, hget, hne, update_stackView_src,
    update_stackView_dst]

/-- Empty source: one real step transfers control to the supplied continuation. -/
theorem step_nil (base : ∀ k, List (Γ k)) (v : σ) (ys : List (Γ dst)) :
    step M ⟨some loop, v, stackView base src dst [] ys⟩ =
      some ⟨some next, put v none, stackView base src dst [] ys⟩ := by
  simp [step, hM, code, stepAux, hget, hne, update_stackView_src]

include hput

/-- A complete source-to-destination transfer takes exactly one transition per
symbol plus the empty-source exit. This theorem composes with other actual
TM2 programs because only the loop's code is prescribed. -/
def run (base : ∀ k, List (Γ k)) (xs : List (Γ src)) (ys : List (Γ dst)) (v : σ) :
    StateTransition.EvalsToInTime (step M)
      ⟨some loop, v, stackView base src dst xs ys⟩
      (some ⟨some next, put v none, stackView base src dst [] (xs.reverse.map map ++ ys)⟩)
      (xs.length + 1) := by
  induction xs generalizing ys v with
  | nil =>
      refine ⟨⟨1, ?_⟩, by simp⟩
      simpa [flip] using step_nil src dst hne symbol map get put hget loop next M hM base v ys
  | cons a xs ih =>
      have first : StateTransition.EvalsToInTime (step M)
          ⟨some loop, v, stackView base src dst (a :: xs) ys⟩
          (some ⟨some loop, put v (some a), stackView base src dst xs (map a :: ys)⟩) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        simpa [flip] using step_cons src dst hne symbol map get put hget loop next M hM base v a xs ys
      have rest := ih (map a :: ys) (put v (some a))
      have both := StateTransition.EvalsToInTime.trans (step M) 1 (xs.length + 1)
        _ _ _ first rest
      simpa [hput, List.reverse_cons, List.map_append, List.append_assoc,
        Nat.add_assoc] using both

end Complexity.TMTransfer

#print axioms Complexity.TMTransfer.step_cons
#print axioms Complexity.TMTransfer.step_nil
#print axioms Complexity.TMTransfer.run
