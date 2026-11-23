import FTN
import Definitions

namespace Complexity

/-- Propositional formulas for the SAT language in Cook–Levin. -/
inductive Formula where
  | var : ℕ → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  deriving DecidableEq, Repr

def Formula.eval (assignment : ℕ → Bool) : Formula → Bool
  | .var i => assignment i
  | .neg p => !(p.eval assignment)
  | .conj p q => p.eval assignment && q.eval assignment
  | .disj p q => p.eval assignment || q.eval assignment

/-- Prefix syntax: two bits select the constructor; variable indices are
unary with a terminating zero. This ordinary explicit encoding avoids
silently using a possibly exponential generic Gödel encoding as input size. -/
def Formula.encode : Formula → Word
  | .var i => [false, false] ++ List.replicate i true ++ [false]
  | .neg p => [false, true] ++ p.encode
  | .conj p q => [true, false] ++ p.encode ++ q.encode
  | .disj p q => [true, true] ++ p.encode ++ q.encode

def Formula.Satisfiable (f : Formula) : Prop :=
  ∃ assignment : ℕ → Bool, f.eval assignment = true

/-- Malformed words are excluded; accepted words encode a satisfiable formula. -/
def SAT : Language := {word | ∃ f : Formula, f.encode = word ∧ f.Satisfiable}

theorem variable_in_SAT : (Formula.var 0).encode ∈ SAT := by
  exact ⟨.var 0, rfl, fun _ => true, rfl⟩

theorem contradiction_unsatisfiable :
    ¬ (Formula.conj (.var 0) (.neg (.var 0))).Satisfiable := by
  rintro ⟨assignment, h⟩
  cases he : assignment 0 <;> simp [Formula.eval, he] at h

end Complexity

#print axioms Complexity.variable_in_SAT
#print axioms Complexity.contradiction_unsatisfiable
