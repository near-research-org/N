prelude

namespace ToN

inductive 𝒩 where
  | construct
  | refute
  | pile (a : 𝒩)
  | tick (a : 𝒩)
  | parallel (a b : 𝒩)
  | sequence (a b : 𝒩)

end ToN
