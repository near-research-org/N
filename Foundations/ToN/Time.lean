prelude

namespace Time

universe «1»

inductive Tick : Type «1» where
  | now
  | later (previous : Tick)

theorem induction {P : Tick.{«1»} → Prop}
    (now : P .now)
    (later : ∀ tick, P tick → P (.later tick)) :
    ∀ tick, P tick :=
  Tick.rec (motive := P) now later

end Time
