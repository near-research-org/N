prelude

namespace Time

universe «1»

inductive _root_.Time : Type «1» where
  | now
  | later (previous : Time)

theorem induction {P : Time.{«1»} → Prop}
    (now : P .now)
    (later : ∀ tick, P tick → P (.later tick)) :
    ∀ tick, P tick :=
  Time.rec (motive := P) now later

end Time
