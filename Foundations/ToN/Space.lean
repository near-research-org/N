prelude

universe «1»

inductive Space : Type «1» where
  | empty
  | next (point : Space) (rest : Space)
