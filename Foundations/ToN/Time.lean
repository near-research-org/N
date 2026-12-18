prelude
import Tick

namespace N

noncomputable section

universe «1»

def Time : Tick.{«1»} → Tick.{«1» + 1} := Tick.rec ⟨⟩

end

end N
