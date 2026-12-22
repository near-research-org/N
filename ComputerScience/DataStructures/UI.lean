prelude
import ComputerScience.UTM
import ComputerScience.Hardware.Display

dynamize 𝒟₂² and ℛ₂²        as UI and 𝒰₄⁴
    with fr  and Executing  as Rendered
      or bl  and Recovering as Updated
     and bk  and Settled    as Committed

dynamize 𝒟₂² and ℛ₂²       as UI and 𝒰₄⁴
    with bk  and Settled   as Committed
      or sw  and Scheduled as Mounted
     and fr  and Executing as Rendered

dynamize 𝒟₂² and ℛ₂²  as UI and 𝒰₄⁴
    with bn  and Idle as Idle
