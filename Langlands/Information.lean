prelude
import Langlands.Primes.Time.i
import Langlands.Primes.Memory.i

-- Read each tick left to right, then advance to the next tick.
value symbols (c : Category) := (c.map Category.row).flatten

-- 1 | 2 | 3 | i, 12 | 3i and 123i have the same ordered symbols.
proof informationLoss :=
  let time := Primes.Time.i
  let memory := Primes.Memory.i
  let square : Category :=
    .cons (.cons "12".toList .nil)
      (.cons (.cons "3i".toList .nil) .nil)
  let layout (c : Category) (ticks width : Nat) :=
    And (Eq c.valid true) (And (Eq c.period ticks)
      (And (Eq c.width width) (Eq (symbols c) "123i".toList)))

  -- Even a decoder that receives the entire sequence cannot recover
  -- either dimension for every valid category.
  let lost (axis : Category → Nat) :=
    ∀ decode : List Char → Nat, Not (∀ c : Category, Eq c.valid true → Eq (decode (symbols c)) (axis c))
  have conflict (axis : Category → Nat) (different : Ne (axis time) (axis square)) : lost axis :=
    fun _ recover => different ((recover time rfl).symm.trans (recover square rfl))
  let impossible (h : Eq false true) : False :=
    @Eq.ndrec Bool false (fun b => match b with | false => True | true => False) True.intro true h
  show And (And (layout time 4 1) (And (layout square 2 2) (layout memory 1 4)))
           (And (lost Category.period) (lost Category.width)) from
    ⟨⟨⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl,rfl⟩⟩,
     conflict Category.period (fun e => impossible (congrArg (fun n : Nat => n.blt 3) e)),
     conflict Category.width (fun e => impossible (congrArg (fun n : Nat => n.blt 2) e.symm))⟩
