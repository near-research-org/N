prelude

universe «1»

inductive Space : Type «1» where
  | empty
  | cons (point : Space) (rest : Space)
