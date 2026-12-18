prelude
import Point

namespace N

universe «1»

inductive Space : Type «1» where
  | empty
  | next (point : Point.{«1»}) (rest : Space)

end N
