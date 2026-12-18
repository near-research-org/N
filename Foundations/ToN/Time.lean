prelude
import Tick

namespace N

universe a

structure Time (Duration : Type a) : Type a where
  ticks : Duration → Tick.{a}

end N
