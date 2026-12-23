prelude
import ComputerScience.UTM
import ComputerScience.Hardware.CPU
import ComputerScience.Hardware.GPU
import ComputerScience.Hardware.Display
import ComputerScience.Hardware.SSD

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC and 𝒮₁₀¹⁰
    with cb  and cp  as SocA
      or cl  and rd  as SocB
     and cg  and br  as SocC

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC and 𝒮₁₀¹⁰
    with cg  and br  as SocC
      or cm  and dp  as SocD
     and cb  and cp  as SocA

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC and 𝒮₁₀¹⁰
    with cz  and gi  as SocHalt

dynamize 𝒮₁₀¹⁰ and 𝒟₂² and 𝒩₂²     and 𝒮₄⁴       as MacMini and ℳ₁₈¹⁸
    with SocA  and fr  and Transit and Erase     as Active
      or SocB  and bl  and Recv    and WearLevel as Render
     and SocC  and bk  and Ack     and ReadPage  as Sync

dynamize 𝒮₁₀¹⁰ and 𝒟₂² and 𝒩₂²     and 𝒮₄⁴       as MacMini and ℳ₁₈¹⁸
    with SocC  and bk  and Ack     and ReadPage  as Sync
      or SocD  and sw  and Send    and Program   as Dispatch
     and SocA  and fr  and Transit and Erase     as Active

dynamize 𝒮₁₀¹⁰   and 𝒟₂² and 𝒩₂²     and 𝒮₄⁴     as MacMini and ℳ₁₈¹⁸
    with SocHalt and bn  and Offline and Standby as Sleep
