prelude
import Point
import Tick

namespace N

universe a

abbrev Size := Type a

structure Space (size : Size) : Type a where
  tick : Tick.{a}
  points : size → Point.{a}

end N
