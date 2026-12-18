prelude
import Foundations.ToN.Point

namespace N

universe a

abbrev Size := Type a

structure Space (size : Size) : Type a where
  points : size → Point.{a}

end N
