prelude
import Point
import Tick

namespace N

universe a

structure Space (Size : Type a) (tick : Tick.{a}) : Type a where
  points : Size → Point.{a}

end N
