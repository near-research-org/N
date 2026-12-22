prelude
import ComputerScience.UTM
import ComputerScience.Hardware.CPU
import ComputerScience.Hardware.GPU
import ComputerScience.Hardware.Display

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

dynamize 𝒮₁₀¹⁰ and 𝒟₂² and 𝒩₂²     as MacMini and ℳ₁₄¹⁴
    with SocA  and fr  and Transit as Active
      or SocB  and bl  and Recv    as Render
     and SocC  and bk  and Ack     as Sync

dynamize 𝒮₁₀¹⁰ and 𝒟₂² and 𝒩₂²     as MacMini and ℳ₁₄¹⁴
    with SocC  and bk  and Ack     as Sync
      or SocD  and sw  and Send    as Dispatch
     and SocA  and fr  and Transit as Active

dynamize 𝒮₁₀¹⁰   and 𝒟₂² and 𝒩₂²     as MacMini and ℳ₁₄¹⁴
    with SocHalt and bn  and Offline as Sleep
