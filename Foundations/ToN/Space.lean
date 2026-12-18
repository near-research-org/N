prelude
import Point

namespace N

universe «1»

inductive Points : Type «1» where
  | empty
  | next : Point.{«1»} → Points → Points

structure Space : Type «1» where
  points : Points.{«1»}

end N
