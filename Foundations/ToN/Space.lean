prelude
import Point
import Tick

namespace N

universe «1»

structure Space (Size : Type «1») (tick : Tick.{«1»}) : Type «1» where
  points : Size → Point.{«1»}

end N
