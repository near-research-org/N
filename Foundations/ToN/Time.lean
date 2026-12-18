prelude
import Tick

namespace N

universe «1»

noncomputable def Time : Tick.{«1»} → Tick.{«1» + 1} := Tick.rec ⟨⟩

end N
