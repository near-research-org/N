prelude
import Init.Prelude

namespace N

universe «1»
universe «2»

abbrev Result (Error : Type «1») (Value : Type «2») : Type (max «1» «2») :=
  Except Error Value

end N
