prelude

namespace N

universe a

abbrev Space := Type a

abbrev Point (space : Space.{a}) := space

abbrev Duration := Type a

abbrev Time (duration : Duration.{a}) := duration

abbrev Category (duration : Duration.{a}) := Time duration → Space.{a}

end N
