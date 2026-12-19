module

public import ToE.Constants
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Color in isolation

The Standard Model inputs here are three colors, their duals, and the
traceless endomorphism representation for gluons. The round trips below
determine how much information survives removal of the trace. Color
labels describe internal degrees of freedom of confined fields.
-/

@[expose] public section

namespace ToE.StandardModel.Particle


/-- A basis label for the fundamental color representation. -/
abbrev Color := Fin 3

/-- A label in the dual basis, keeping the two roles distinct. -/
structure Anticolor where
  /-- Index of the corresponding fundamental basis vector. -/
  color : Color
  deriving DecidableEq

namespace Color

/-- Reverse the role of a basis label. This identifies labels only. -/
def anti : Color ≃ Anticolor where
  toFun := Anticolor.mk
  invFun := Anticolor.color
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Anticolor := Fintype.ofEquiv Color anti

/-- Color has three basis labels. -/
theorem triplet : Fintype.card Color = 3 := Fintype.card_fin 3

/-- Dualizing preserves the number of labels. -/
theorem antitriplet : Fintype.card Anticolor = 3 :=
  (Fintype.card_congr anti).symm.trans triplet

/-- Six oriented off-diagonal entries and two free diagonal entries. -/
abbrev GluonAxis := Fin 6 ⊕ Fin 2

noncomputable section

/-- One color index and one dual index, using the same numbering for both. -/
abbrev Amplitude := Color → Color → ℂ

/-- The complexified adjoint color space. -/
def traceless : Submodule ℂ Amplitude where
  carrier := {a | a 0 0 + a 1 1 + a 2 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a 0 0 + a 1 1 + a 2 2 = 0 at ha
    change b 0 0 + b 1 1 + b 2 2 = 0 at hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    rw [add_add_add_comm (a 0 0), add_add_add_comm (a 0 0 + a 1 1), ha, hb, add_zero]
  smul_mem' := by
    intro c a ha
    change a 0 0 + a 1 1 + a 2 2 = 0 at ha
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, ← smul_add, ha, smul_zero]

/-- Read the six ordered pairs first, then the first two diagonal entries. -/
def read (a : traceless) : GluonAxis → ℂ :=
  Sum.elim ![a.val 0 1, a.val 1 0, a.val 0 2, a.val 2 0, a.val 1 2, a.val 2 1]
    ![a.val 0 0, a.val 1 1]

/-- Fill the last diagonal entry from the sum of the first two. -/
def restore (v : GluonAxis → ℂ) : traceless :=
  let e := fun i => v (.inl i)
  let d := fun i => v (.inr i)
  ⟨![![d 0, e 0, e 2], ![e 1, d 1, e 4], ![e 3, e 5, -(d 0 + d 1)]],
    add_neg_cancel (d 0 + d 1)⟩

/-- No information in a traceless amplitude is lost. -/
theorem recover : ∀ a : traceless, restore (read a) = a :=
  fun a => by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> try rfl
    exact neg_eq_of_add_eq_zero_right a.property

/-- The eight coordinates are freely specifiable. -/
theorem independent : ∀ v : GluonAxis → ℂ, read (restore v) = v :=
  fun v => by
    funext axis
    cases axis with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl

/-- Both round trips respect complex superposition. -/
def coordinates : traceless ≃ₗ[ℂ] (GluonAxis → ℂ) where
  toFun := read
  invFun := restore
  left_inv := recover
  right_inv := independent
  map_add' a b := by
    funext axis
    cases axis with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  map_smul' c a := by
    funext axis
    cases axis with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl

/-- Number of independent color amplitudes in the coordinate equivalence. -/
theorem octet : Fintype.card GluonAxis = 8 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Dimension of the complexified gluon color space. -/
theorem dimension : Module.finrank ℂ traceless = 8 := by
  rw [coordinates.finrank_eq, Module.finrank_pi, octet]

/-- The dual Lie algebra action is the negative transpose. -/
def reverse (a : traceless) : traceless :=
  ⟨fun i j => -a.val j i, by
    change -a.val 0 0 + -a.val 1 1 + -a.val 2 2 = 0
    rw [← neg_add, ← neg_add, show a.val 0 0 + a.val 1 1 + a.val 2 2 = 0 from a.property,
      neg_zero]⟩

/-- The octet closes under reversal. -/
theorem reverse_twice : ∀ a : traceless, reverse (reverse a) = a :=
  fun a => by
    apply Subtype.ext
    funext i j
    exact neg_neg (a.val i j)

/-- Dualization exchanges the two orientations of each off-diagonal pair. -/
def reverseAxis : GluonAxis → GluonAxis
  | .inl i => .inl (![1, 0, 3, 2, 5, 4] i)
  | .inr i => .inr i

/-- Dualizing twice recovers the original label. -/
theorem reverseAxis_twice : ∀ axis : GluonAxis, reverseAxis (reverseAxis axis) = axis :=
  fun axis => by
    cases axis with
    | inl i => fin_cases i <;> rfl
    | inr _ => rfl

/-- Every amplitude is negated at the reversed label. -/
theorem reverse_read (a : traceless) (axis : GluonAxis) :
    read (reverse a) axis = -read a (reverseAxis axis) := by
  cases axis with
  | inl i => fin_cases i <;> rfl
  | inr i => fin_cases i <;> rfl

/-- An individual amplitude is unchanged exactly when it is skew-symmetric. -/
theorem reverse_fixed_iff (a : traceless) :
    reverse a = a ↔ ∀ i j, -a.val j i = a.val i j := by
  constructor
  · intro h i j
    exact congrArg (fun b : traceless => b.val i j) h
  · intro h
    exact Subtype.ext (funext fun i => funext (h i))

end

end Color

end ToE.StandardModel.Particle
