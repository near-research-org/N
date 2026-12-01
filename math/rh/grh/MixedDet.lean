import grh.RamifiedFrames

/-! Composition of integral frame changes over an arbitrary commutative
ring. Cofactor cancellation in the kernel also handles characteristic two. -/
set_option autoImplicit false
namespace RH.GRH.MixedDet
open Lean.Grind Kernel.Operators
variable {A : Type} [CommRing A] {h : Nat}

@[ton_fold] theorem sum_coordinates (f : Fin h → A) :
    listSum f (List.finRange h)=finSum f := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [List.finRange_succ,listSum,listSum_map,finSum,ih]

def compose (M N : Fin h → Fin h → A) (i j : Fin h) : A :=
  listSum (fun k => M i k*N k j) (List.finRange h)

@[ton_fold] theorem compose_eq (M N : Fin h → Fin h → A) : compose M N=opComp M N :=
  funext fun _ => funext fun _ => sum_coordinates _

@[ton_law] law compose_det (M N : Fin h → Fin h → A) :
    RamifiedFrames.det (compose M N)=RamifiedFrames.det M*RamifiedFrames.det N

@[ton_law] theorem compose_action {I : Type} (M N : Fin h → Fin h → A)
    (Y : Fin h → I → A) (i : Fin h) (x : I) :
    RamifiedFrames.rowAction (compose M N) Y i x =
      RamifiedFrames.rowAction M (fun j => RamifiedFrames.rowAction N Y j) i x := by
  simp only [RamifiedFrames.rowAction,compose_eq,sum_coordinates]
  exact congrFun (opComp_mulVec M N (fun j => Y j x)) i

#print axioms compose_det
#print axioms compose_action
end RH.GRH.MixedDet
