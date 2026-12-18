import Foundations.Lean.ClassicalChoice

namespace Ordinary

noncomputable section

universe a

def agree {α : Sort a} (r : α → α → Prop) (x y : α) :=
  ∀ p : α → Prop, (∀ a b, r a b → (p a ↔ p b)) → (p x ↔ p y)

theorem sound {α : Sort a} {r : α → α → Prop} {x y : α} (h : r x y) :
    agree r x y := fun _ stable => stable x y h

theorem leastEquivalence {α : Sort a} (r : α → α → Prop) :
    Equivalence (agree r) ∧
    ∀ s : α → α → Prop, Equivalence s → (∀ i j, r i j → s i j) →
      ∀ x y, agree r x y → s x y := by
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun h p hp => (h p hp).symm,
    fun h k p hp => (h p hp).trans (k p hp)⟩, ?_⟩
  intro s e sub x y h
  have stable (i j : α) (edge : r i j) : s x i ↔ s x j :=
    ⟨fun t => e.trans t (sub i j edge), fun t => e.trans t (e.symm (sub i j edge))⟩
  exact (h (s x) stable).mp (e.refl x)

variable (r : Nat → Nat → Prop) [DecidableRel r] (hr : Equivalence r)
include hr

def representative (i : Nat) := first (fun j => r j i) ⟨i, hr.refl i⟩

theorem classEquality (i j : Nat) :
    (representative r hr i).val = (representative r hr j).val ↔ r i j := by
  let a := representative r hr i
  let b := representative r hr j
  constructor
  · intro e
    have h : r a.val j := (show a.val = b.val from e).symm ▸ b.property.1
    exact hr.trans (hr.symm a.property.1) h
  · intro h
    exact Nat.le_antisymm
      (a.property.2 b.val (hr.trans b.property.1 (hr.symm h)))
      (b.property.2 a.val (hr.trans a.property.1 h))

theorem readClass {β : Sort a} (observe : Nat → β)
    (stable : ∀ i j, r i j → observe i = observe j) (i : Nat) :
    observe (representative r hr i).val = observe i :=
  stable _ _ (representative r hr i).property.1

theorem quotientReflects {i j : Nat} (e : Quot.mk r i = Quot.mk r j) : r i j :=
  let read : Quot r → Nat := Quot.lift (fun k => (representative r hr k).val)
    (fun a b => (classEquality r hr a b).mpr)
  (classEquality r hr i j).mp (congrArg read e)

end

end Ordinary
