prelude
import Init.Prelude

namespace N

universe a
universe b

abbrev Result (Error : Type a) (Value : Type b) : Type (max a b) :=
  Except Error Value

end N
