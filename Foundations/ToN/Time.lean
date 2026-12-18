prelude
import Space

namespace N

noncomputable section

universe a

def Time {Size : Type a} {tick : Tick.{a}} (_ : Space Size tick) : Tick.{a + 1} :=
  Tick.rec ⟨⟩ tick

end

end N
