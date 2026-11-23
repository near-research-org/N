prelude
import CommutativeMonoids

set_option autoImplicit false

/-! Time reflection for native carry spins. Reversing the arrows is automatic;
a state involution conjugating them is additional data. The upper-dial
backward correction below makes that data compose through the carry rule. -/
namespace FTM.SpinReversal

universe u v

/-- This swaps the two existing arrows; it does not choose a state reflection. -/
def reversed {α : Type u} (a : Spin α) : Spin α where
  forward := a.backward
  backward := a.forward
  backward_forward := a.forward_backward
  forward_backward := a.backward_forward

/-- An actual state reflection, including the dihedral conjugacy equation. -/
structure Reflection {α : Type u} (a : Spin α) where
  reflect : α → α
  involutive : ∀ x, reflect (reflect x) = x
  reverses : ∀ x, reflect (a.forward x) = a.backward (reflect x)

theorem Reflection.reverses_backward {α : Type u} {a : Spin α}
    (r : Reflection a) (x : α) :
    r.reflect (a.backward x) = a.forward (r.reflect x) := by
  have h := congrArg a.forward (r.reverses (a.backward x))
  rw [a.forward_backward, a.forward_backward] at h
  exact h.symm

/-- An involutive isomorphism to the spin with reversed arrows. -/
def Reflection.isomorphism {α : Type u} {a : Spin α}
    (r : Reflection a) : Isomorphism a (reversed a) where
  forward := r.reflect
  backward := r.reflect
  backward_forward := r.involutive
  forward_backward := r.involutive
  preserves_spin := r.reverses

/-- Moving the reflection axis one click gives a second involution. -/
def Reflection.shifted {α : Type u} {a : Spin α}
    (r : Reflection a) : Reflection a where
  reflect := fun x => a.forward (r.reflect x)
  involutive := by
    intro x
    rw [r.reverses, r.involutive, a.forward_backward]
  reverses := by
    intro x
    rw [r.reverses, a.forward_backward, a.backward_forward]

/-- One forward click is exactly the composition of the two reflections. -/
theorem Reflection.two_mirrors {α : Type u} {a : Spin α}
    (r : Reflection a) (x : α) :
    r.shifted.reflect (r.reflect x) = a.forward x := by
  change a.forward (r.reflect (r.reflect x)) = a.forward x
  rw [r.involutive]

theorem Reflection.origin_iff {α : Type u} {a : Spin α}
    (r : Reflection a) (o : α) (ho : r.reflect o = o) (x : α) :
    r.reflect x = o ↔ x = o := by
  constructor
  case mp =>
    intro h
    have hh := congrArg r.reflect h
    rw [r.involutive, ho] at hh
    exact hh
  case mpr =>
    intro h
    rw [h, ho]

/-- Reflecting a mixed-radix state requires borrowing one upper click exactly
when the lower dial is away from its origin. No finiteness or cyclicity is used. -/
def carryReflect {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (z : α × β) : α × β :=
  (r.reflect z.1, if z.1 = o then s.reflect z.2 else b.backward (s.reflect z.2))

theorem carryReflect_involutive {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (ho : r.reflect o = o) (z : α × β) :
    carryReflect r s o (carryReflect r s o z) = z := by
  cases z with
  | mk x y =>
    change (r.reflect (r.reflect x),
      if r.reflect x = o then s.reflect (if x = o then s.reflect y else b.backward (s.reflect y))
      else b.backward (s.reflect (if x = o then s.reflect y else b.backward (s.reflect y)))) = (x,y)
    cases decEq x o with
    | isTrue hx =>
      have hr : r.reflect x = o := (r.origin_iff o ho x).mpr hx
      rw [ite_eq_left hx, ite_eq_left hr, r.involutive, s.involutive]
    | isFalse hx =>
      have hr : r.reflect x ≠ o := fun h => hx ((r.origin_iff o ho x).mp h)
      rw [ite_eq_right hx, ite_eq_right hr, r.involutive,
        s.reverses_backward, s.involutive, b.backward_forward]

theorem carryReflect_reverses {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (ho : r.reflect o = o) (z : α × β) :
    carryReflect r s o ((a.together b o).forward z) =
      (a.together b o).backward (carryReflect r s o z) := by
  cases z with
  | mk x y =>
    change (r.reflect (a.forward x),
      if a.forward x = o then s.reflect (if a.forward x = o then b.forward y else y)
      else b.backward (s.reflect (if a.forward x = o then b.forward y else y))) =
      (a.backward (r.reflect x),
        if r.reflect x = o then b.backward (if x = o then s.reflect y else b.backward (s.reflect y))
        else (if x = o then s.reflect y else b.backward (s.reflect y)))
    rw [r.reverses]
    have left_snd :
        (if a.forward x = o then s.reflect (if a.forward x = o then b.forward y else y)
        else b.backward (s.reflect (if a.forward x = o then b.forward y else y))) =
          b.backward (s.reflect y) := by
      cases decEq (a.forward x) o with
      | isTrue h => rw [ite_eq_left h, ite_eq_left h, s.reverses]
      | isFalse h => rw [ite_eq_right h, ite_eq_right h]
    rw [left_snd]
    cases decEq x o with
    | isTrue hx =>
      have hr : r.reflect x = o := (r.origin_iff o ho x).mpr hx
      rw [ite_eq_left hx, ite_eq_left hr]
    | isFalse hx =>
      have hr : r.reflect x ≠ o := fun h => hx ((r.origin_iff o ho x).mp h)
      rw [ite_eq_right hx, ite_eq_right hr]

/-- The general carry closure theorem, packaged as reflection data. -/
def Reflection.together {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (ho : r.reflect o = o) : Reflection (a.together b o) where
  reflect := carryReflect r s o
  involutive := carryReflect_involutive r s o ho
  reverses := carryReflect_reverses r s o ho

/-- Origin-fixing reflections remain origin-fixing under native carry. -/
theorem Reflection.together_origin {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (p : β) (ho : r.reflect o = o) (hp : s.reflect p = p) :
    (r.together s o ho).reflect (o,p) = (o,p) := by
  change (r.reflect o, if o = o then s.reflect p else b.backward (s.reflect p)) = (o,p)
  rw [ite_eq_left rfl, ho, hp]

/-- The naive coordinatewise map already fails at a lower origin that moves,
provided the upper reflected state moves backward. -/
theorem coordinatewise_obstruction {α : Type u} {β : Type v} [DecidableEq α]
    {a : Spin α} {b : Spin β} (r : Reflection a) (s : Reflection b)
    (o : α) (y : β) (ho : r.reflect o = o)
    (hlow : a.forward o ≠ o) (hhigh : s.reflect y ≠ b.backward (s.reflect y)) :
    (fun z : α × β => (r.reflect z.1,s.reflect z.2)) ((a.together b o).forward (o,y)) ≠
      (a.together b o).backward (r.reflect o,s.reflect y) := by
  intro h
  have hh := congrArg Prod.snd h
  change s.reflect (if a.forward o = o then b.forward y else y) =
    (if r.reflect o = o then b.backward (s.reflect y) else s.reflect y) at hh
  rw [ite_eq_right hlow, ite_eq_left ho] at hh
  exact hhigh hh

open CommutativeMonoids

def twoReflection : Reflection p.spin where
  reflect := fun x => x
  involutive := fun _ => rfl
  reverses := by intro x; cases x <;> rfl

def threeReflection : Reflection q.spin where
  reflect := fun x => match x with | .a => .a | .b => .c | .c => .b
  involutive := by intro x; cases x <;> rfl
  reverses := by intro x; cases x <;> rfl

/-- A native six-ring reflection obtained from the general carry construction. -/
def sixReflection : Reflection (p.together q).spin :=
  @Reflection.together _ _ p.decideEq _ _ twoReflection threeReflection p.origin rfl

theorem six_origin : sixReflection.reflect (p.together q).origin = (p.together q).origin := rfl

theorem six_borrow : sixReflection.reflect (Two.b, Three.a) = (Two.b, Three.c) := rfl

/-- Concrete negative control: naive reflection gives (b,a), but reversal gives (b,c). -/
theorem naive_six_fails :
    (fun z : (p.together q).Carrier => (twoReflection.reflect z.1,threeReflection.reflect z.2))
      ((p.together q).spin.forward (p.together q).origin) ≠
      (p.together q).spin.backward (p.together q).origin := by
  change (Two.b, Three.a) ≠ (Two.b, Three.c)
  intro h
  have hh := congrArg Prod.snd h
  cases hh

#print axioms Reflection.isomorphism
#print axioms Reflection.shifted
#print axioms Reflection.two_mirrors
#print axioms carryReflect_involutive
#print axioms carryReflect_reverses
#print axioms Reflection.together
#print axioms Reflection.together_origin
#print axioms coordinatewise_obstruction
#print axioms sixReflection
#print axioms naive_six_fails

end FTM.SpinReversal
