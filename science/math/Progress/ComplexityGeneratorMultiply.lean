import ComplexityGeneratorCopyEmit

/-! Concrete finite-stack multiplication code. The outer loop saves one
counter-A token, calls the checked preserving counter-B emitter, and repeats.
After A is exhausted it restores A. All symbols and registers are Boolean;
there is no arithmetic oracle in a machine instruction. This module checks
the code's actual outer transitions and complete inner-factor emission. The
full nested-loop composition theorem is not yet supplied. -/
set_option backward.isDefEq.respectTransparency false
namespace Complexity.GeneratorMultiply

open Turing.TM2
variable {K Λ : Type} [DecidableEq K]

/-- Five distinct caller-owned stacks: A, B, saved A, saved B, output. -/
structure Layout (K : Type) where
  position : Fin 5 → K
  injective : Function.Injective position

def outerCode (s : Layout K) (outer inner restoreA : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop (s.position 0) (fun _ bit => bit)
    (.branch Option.isSome
      (.push (s.position 2) (fun bit => bit.getD false) (.goto (fun _ => inner)))
      (.goto (fun _ => restoreA)))

def innerCode (s : Layout K) (inner restoreB : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  GeneratorCopyEmit.code (s.position 1) (s.position 3) (s.position 4)
    false (Equiv.refl Bool) (fun _ => true) id (fun _ bit => bit) inner restoreB

def restoreInnerCode (s : Layout K) (restoreB outer : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  GeneratorCopyEmit.restoreCode (s.position 1) (s.position 3)
    false (Equiv.refl Bool) id (fun _ bit => bit) restoreB outer

def restoreOuterCode (s : Layout K) (restoreA next : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  TMTransfer.code (s.position 2) (s.position 0) false id id
    (fun _ bit => bit) restoreA next

/-- A nonempty outer counter is consumed and saved in one actual transition,
then control enters the actual preserving inner emitter. -/
theorem outer_cons_step (s : Layout K) (outer inner restoreA : Λ)
    (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (hM : M outer = outerCode s outer inner restoreA)
    (v : Option Bool) (S : K → Word) (bit : Bool) (tail : Word)
    (hA : S (s.position 0) = bit :: tail) :
    step M ⟨some outer, v, S⟩ =
      some ⟨some inner, some bit,
        Function.update (Function.update S (s.position 0) tail) (s.position 2)
          (bit :: S (s.position 2))⟩ := by
  have h20 : s.position 2 ≠ s.position 0 := s.injective.ne (by decide)
  simp [step, hM, outerCode, stepAux, hA, h20]

/-- Once A is exhausted, one transition enters its restoration loop. -/
theorem outer_nil_step (s : Layout K) (outer inner restoreA : Λ)
    (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (hM : M outer = outerCode s outer inner restoreA)
    (v : Option Bool) (S : K → Word) (hA : S (s.position 0) = []) :
    step M ⟨some outer, v, S⟩ =
      some ⟨some restoreA, none, S⟩ := by
  simp [step, hM, outerCode, stepAux, hA]

/-- One full inner iteration emits exactly B ones, restores counter B, clears
its scratch, and returns to the caller's outer label in 2B+2 actual steps.
The other stacks, including the outer counter and its saved prefix, are unchanged. -/
def emitFactorRun (s : Layout K) (inner restoreB outer : Λ)
    (M : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (hI : M inner = innerCode s inner restoreB)
    (hR : M restoreB = restoreInnerCode s restoreB outer)
    (base : K → Word) (ys output : Word) (v : Option Bool) :
    StateTransition.EvalsToInTime (step M)
      ⟨some inner, v,
        GeneratorCopyEmit.stackView base (s.position 1) (s.position 3) (s.position 4)
          ys [] output⟩
      (some ⟨some outer, none,
        GeneratorCopyEmit.stackView base (s.position 1) (s.position 3) (s.position 4)
          ys [] (List.replicate ys.length true ++ output)⟩)
      (2 * ys.length + 2) := by
  simpa [List.map_const] using GeneratorCopyEmit.run
    (K := K) (Γ := fun _ : K => Bool) (Λ := Λ) (σ := Option Bool)
    (s.position 1) (s.position 3) (s.position 4)
    (s.injective.ne (by decide)) (s.injective.ne (by decide)) (s.injective.ne (by decide))
    false (Equiv.refl Bool) (fun _ => true) id (fun _ bit => bit)
    (fun _ _ => rfl) (fun _ _ _ => rfl) inner restoreB outer M hI hR base ys output v

end Complexity.GeneratorMultiply

#print axioms Complexity.GeneratorMultiply.outer_cons_step
#print axioms Complexity.GeneratorMultiply.outer_nil_step
#print axioms Complexity.GeneratorMultiply.emitFactorRun
