prelude
import Foundations.ToN.Time
import Foundations.ToN.Point

namespace N

universe a

abbrev Category (duration : Duration.{a}) := Time duration → Space.{a}

end N
