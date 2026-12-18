prelude
import Point
import Tick

namespace N

universe a

structure Space (Size : Type a) : Type a where
  tick : Tick.{a}
  points : Size → Point.{a}

end N
