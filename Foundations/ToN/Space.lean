prelude
import Point

namespace N

universe «1»

inductive Space : Type «1» where
  | empty
  | next : Point.{«1»} → Space → Space

end N
