prelude
import Space

namespace N

universe «1»
universe «2»

noncomputable def Time {Size : Type «1»} (now : Space.{«1», «2»} Size) :
    Space.{«1», (max «1» «2») + 1} Size :=
  ⟨fun i => (now.points i).recOn (motive := fun _ => Point.{(max «1» «2») + 1}) ⟨⟩⟩

end N
