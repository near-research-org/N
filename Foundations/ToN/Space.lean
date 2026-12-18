prelude
import Point

namespace N

universe «1»
universe «2»

structure Space (Size : Type «1») : Type (max «1» «2») where
  points : Size → Point.{«2»}

end N
