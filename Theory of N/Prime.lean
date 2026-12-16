prelude
import Compiler

noncomputable section

namespace N

private def divides (divisor n : Nat) : Bool :=
  divisor.casesOn (motive := fun _ => Bool) (n.casesOn true (fun _ => false)) fun reset =>
    let countdown := n.recOn (motive := fun _ => Nat) 0 fun _ left =>
      left.casesOn reset (fun k => k)
    countdown.casesOn true (fun _ => false)

def IsPrime (p : Nat) : Prop :=
  let reject : Prop := ∀ P : Prop, P
  p.casesOn (motive := fun _ => Prop) reject fun pred =>
    pred.casesOn (motive := fun _ => Prop) reject fun count =>
      count.recOn (motive := fun _ => Prop) PUnit.{0} fun k prior =>
        (divides k.succ.succ p).casesOn (motive := fun _ => Prop) prior reject

end N
