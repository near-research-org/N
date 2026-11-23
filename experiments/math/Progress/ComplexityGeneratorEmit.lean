import ComplexityTMTransfer

/-! Actual finite TM2 code for compile-time literal words. These words are
fixed parts of the generator's program (constructor tags and finite table
entries), never an input-dependent formula supplied as one machine step. -/
namespace Complexity.GeneratorEmit

open Turing.TM2
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Push a fixed literal word in stream order onto the reverse-output buffer. -/
def code (output : K) (word : List (Γ output)) (next : Λ) : Stmt Γ Λ σ :=
  word.foldr (fun symbol rest => .push output (fun _ => symbol) rest)
    (.goto (fun _ => next))

/-- The precise buffer effect of the static code, preserving the register
and every other stack. -/
theorem stepAux_code (output : K) (word : List (Γ output)) (next : Λ)
    (state : σ) (tapes : ∀ k, List (Γ k)) :
    stepAux (code output word next) state tapes =
      ⟨some next, state, Function.update tapes output (word.reverse ++ tapes output)⟩ := by
  induction word generalizing tapes with
  | nil => simp [code, stepAux]
  | cons symbol word ih =>
      change stepAux (code output word next) state
        (Function.update tapes output (symbol :: tapes output)) = _
      rw [ih]
      simp [List.reverse_cons, Function.update_idem, List.append_assoc]

/-- This is a real program transition; code equality ties it to a fixed label. -/
theorem step_code (M : Λ → Stmt Γ Λ σ) (label next : Λ)
    (output : K) (word : List (Γ output))
    (hcode : M label = code output word next)
    (state : σ) (tapes : ∀ k, List (Γ k)) :
    step M ⟨some label, state, tapes⟩ =
      some ⟨some next, state, Function.update tapes output (word.reverse ++ tapes output)⟩ := by
  simp only [step, hcode, stepAux_code]

/-- A fixed literal block executes in one TM2 macrotransition. The caller's
finite program, rather than its input, fixes the block's length. -/
def run (M : Λ → Stmt Γ Λ σ) (label next : Λ)
    (output : K) (word : List (Γ output))
    (hcode : M label = code output word next)
    (state : σ) (tapes : ∀ k, List (Γ k)) :
    StateTransition.EvalsToInTime (step M) ⟨some label, state, tapes⟩
      (some ⟨some next, state, Function.update tapes output (word.reverse ++ tapes output)⟩) 1 := by
  refine ⟨⟨1, ?_⟩, le_rfl⟩
  change step M ⟨some label, state, tapes⟩ = _
  exact step_code M label next output word hcode state tapes

end Complexity.GeneratorEmit

#print axioms Complexity.GeneratorEmit.stepAux_code
#print axioms Complexity.GeneratorEmit.run
