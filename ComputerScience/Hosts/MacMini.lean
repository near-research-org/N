prelude
import ComputerScience.Hardware.CPU
import ComputerScience.Hardware.GPU
import ComputerScience.Hardware.Display
import ComputerScience.Hardware.Network

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC     and 𝒮₁₀¹⁰
    with cb  and cp  as SocA    and s10a
      or cl  and rd  as SocB    and s10b
     and cg  and br  as SocC    and s10c

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC     and 𝒮₁₀¹⁰
    with cg  and br  as SocC    and s10c
      or cm  and dp  as SocD    and s10d
     and cb  and cp  as SocA    and s10a

dynamize 𝒞₆⁶ and 𝒢₄⁴ as SoC     and 𝒮₁₀¹⁰
    with cz  and gi  as SocHalt and s10z

dynamize 𝒟₂² and 𝒩₂² as IOBridge and ℐ₄⁴
    with fr  and tr  as BusA     and i4a
      or bl  and rv  as BusB     and i4b
     and bk  and ak  as BusC     and i4c

dynamize 𝒟₂² and 𝒩₂² as IOBridge and ℐ₄⁴
    with bk  and ak  as BusC     and i4c
      or sw  and sn  as BusD     and i4d
     and fr  and tr  as BusA     and i4a

dynamize 𝒟₂² and 𝒩₂² as IOBridge and ℐ₄⁴
    with bn  and no  as BusIdle  and i4z

dynamize 𝒮₁₀¹⁰ and ℐ₄⁴ as MacMini  and ℳ₁₄¹⁴
    with s10a  and i4b as Active   and mmA
      or s10b  and i4c as Render   and mmB
     and s10c  and i4d as Sync     and mmC

dynamize 𝒮₁₀¹⁰ and ℐ₄⁴ as MacMini  and ℳ₁₄¹⁴
    with s10c  and i4d as Sync     and mmC
      or s10d  and i4a as Dispatch and mmD
     and s10a  and i4b as Active   and mmA

dynamize 𝒮₁₀¹⁰ and ℐ₄⁴ as MacMini  and ℳ₁₄¹⁴
    with s10z  and i4z as Sleep    and mmZ
