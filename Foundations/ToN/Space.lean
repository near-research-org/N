prelude
import Point

namespace N

universe «1»

structure Space (Index : Type «1») : Type «1» where
  points : Index → Point.{«1»}

end N
