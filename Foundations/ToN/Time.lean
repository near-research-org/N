prelude
import Tick

namespace N

universe a

abbrev Duration := Type a

structure Time (duration : Duration) : Type a where
  ticks : duration → Tick.{a}

end N
