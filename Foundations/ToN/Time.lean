prelude

namespace N

universe a

abbrev Duration := Type a

abbrev Time (duration : Duration.{a}) := duration

end N
