prelude

universe «1»

inductive Time : Type «1» where
  | now
  | later (previous : Time)

theorem Time.induction {P : Time.{«1»} → Prop}
    (now : P .now)
    (later : ∀ tick, P tick → P (.later tick)) :
    ∀ tick, P tick :=
  Time.rec (motive := P) now later
