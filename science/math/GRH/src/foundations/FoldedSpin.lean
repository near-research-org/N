import SpinCancellation

namespace FTM.FoldedSpin

open scoped BigOperators

variable {α : Type*} (c t : FTM.Spin α) (P : α → Prop) [DecidablePred P]

def representative (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : α) : {x // P x} :=
  if hx : P x then ⟨x, hx⟩ else ⟨c.forward x, (select x).mpr hx⟩

theorem representative_selected (select : ∀ x, P (c.forward x) ↔ ¬ P x)
    (x : {x // P x}) : representative c P select x.val = x := by
  apply Subtype.ext
  simp [representative, x.property]

theorem representative_complement (hc : Function.Involutive c.forward)
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : α) :
    representative c P select (c.forward x) = representative c P select x := by
  apply Subtype.ext
  by_cases hx : P x
  · have hcx : ¬ P (c.forward x) := fun h => (select x).mp h hx
    simp [representative, hx, hcx, hc x]
  · have hcx : P (c.forward x) := (select x).mpr hx
    simp [representative, hx, hcx]

theorem representative_spin_representative (hc : Function.Involutive c.forward)
    (commutes : ∀ x, t.forward (c.forward x) = c.forward (t.forward x))
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : α) :
    representative c P select (t.forward (representative c P select x).val) =
      representative c P select (t.forward x) := by
  by_cases hx : P x
  · simp [representative, hx]
  · have hval : (representative c P select x).val = c.forward x := by
      simp [representative, hx]
    rw [hval, commutes x, representative_complement c P hc select]

def folded (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : {x // P x}) : {x // P x} :=
  representative c P select (t.forward x.val)

theorem folded_involutive (hc : Function.Involutive c.forward)
    (ht : Function.Involutive t.forward)
    (commutes : ∀ x, t.forward (c.forward x) = c.forward (t.forward x))
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) :
    Function.Involutive (folded c t P select) := by
  intro x
  unfold folded
  rw [representative_spin_representative c t P hc commutes select, ht,
    representative_selected c P select]

def spin (hc : Function.Involutive c.forward) (ht : Function.Involutive t.forward)
    (commutes : ∀ x, t.forward (c.forward x) = c.forward (t.forward x))
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) : FTM.Spin {x // P x} where
  forward := folded c t P select
  backward := folded c t P select
  backward_forward := folded_involutive c t P hc ht commutes select
  forward_backward := folded_involutive c t P hc ht commutes select

theorem representative_weight {K : Type*} (weight : α → K)
    (preserves : ∀ x, weight (c.forward x) = weight x)
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : α) :
    weight (representative c P select x).val = weight x := by
  by_cases hx : P x
  · simp [representative, hx]
  · simpa [representative, hx] using preserves x

theorem spin_reverses {K : Type*} [Neg K] (weight : α → K)
    (preserves : ∀ x, weight (c.forward x) = weight x)
    (reverses : ∀ x, weight (t.forward x) = -weight x)
    (hc : Function.Involutive c.forward) (ht : Function.Involutive t.forward)
    (commutes : ∀ x, t.forward (c.forward x) = c.forward (t.forward x))
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) (x : {x // P x}) :
    weight ((spin c t P hc ht commutes select).forward x).val = -weight x.val := by
  change weight (representative c P select (t.forward x.val)).val = -weight x.val
  rw [representative_weight c P weight preserves select, reverses]

theorem selected_sum_zero {K : Type*} [Field K] [Fintype {x // P x}]
    (weight : α → K) (nontrivial : (-1 : K) ≠ 1)
    (preserves : ∀ x, weight (c.forward x) = weight x)
    (reverses : ∀ x, weight (t.forward x) = -weight x)
    (hc : Function.Involutive c.forward) (ht : Function.Involutive t.forward)
    (commutes : ∀ x, t.forward (c.forward x) = c.forward (t.forward x))
    (select : ∀ x, P (c.forward x) ↔ ¬ P x) :
    ∑ x : {x // P x}, weight x.val = 0 := by
  apply FTM.SpinCancellation.sum_eq_zero (spin c t P hc ht commutes select)
    (fun x => weight x.val) (-1) nontrivial
  intro x
  simpa using spin_reverses c t P weight preserves reverses hc ht commutes select x

#print axioms folded_involutive
#print axioms spin_reverses
#print axioms selected_sum_zero

end FTM.FoldedSpin
