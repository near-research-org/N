prelude
import Langlands.Information
import Langlands.SetTheory.Ordinal

-- The natural count of a traversal is the number of occupied positions.
-- Repeated symbols count separately. Missing positions contribute nothing.
proof naturalInformationLoss :=
  let count (c : Category) := (symbols c).length
  let initial (n i : Nat) := ∀ Q : Prop, (∀ k : Fin n, Eq k.val.succ i.succ → Q) → Q

  -- The count n determines exactly the positions 0 through n−1 in ω.
  have positions (c : Category) (i : Nat) :
      And (initial (count c) i → Eq (i.blt (count c)) true)
          (Eq (i.blt (count c)) true → initial (count c) i) :=
    ordinals.right.left (count c) i

  -- A decoder from the count would also decode the original dimensions
  -- from the ordered symbols, by first taking their length.
  let lost {A : Type} (encode : Nat → A) (axis : Category → Nat) :=
    ∀ decode : A → Nat, Not (∀ c : Category, Eq c.valid true →
      Eq (decode (encode (count c))) (axis c))
  have loss {A : Type} (encode : Nat → A) :
      And (lost encode Category.period) (lost encode Category.width) :=
    ⟨fun decode => informationLoss.right.left (fun xs => decode (encode xs.length)),
     fun decode => informationLoss.right.right (fun xs => decode (encode xs.length))⟩
  And.intro positions (And.intro (loss (@id Nat)) (loss initial))
