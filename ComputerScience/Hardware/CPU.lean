prelude
import ComputerScience.UTM

dynamize ℳ₁¹ and ℳ₁¹ as Efficiency and ℰ₂²
    with s   and r   as Fetch      and ft
      or r   and v   as Decode     and dc
     and v   and w   as Execute    and ex

dynamize ℳ₁¹ and ℳ₁¹ as Efficiency and ℰ₂²
    with v   and w   as Execute    and ex
      or w   and s   as Writeback  and wb
     and s   and r   as Fetch      and ft

dynamize ℳ₁¹ and ℳ₁¹ as Efficiency and ℰ₂²
    with z   and z   as Halt       and hl

dynamize ℰ₂² and ℰ₂² as Performance and 𝒫₄⁴
    with ft  and dc  as WideFetch   and wf
      or dc  and ex  as WideDecode  and wd
     and ex  and wb  as WideExec    and wx

dynamize ℰ₂² and ℰ₂² as Performance and 𝒫₄⁴
    with ex  and wb  as WideExec    and wx
      or wb  and ft  as WideCommit  and wc
     and ft  and dc  as WideFetch   and wf

dynamize ℰ₂² and ℰ₂² as Performance and 𝒫₄⁴
    with hl  and hl  as WideHalt    and wz

dynamize 𝒫₄⁴ and ℰ₂² as CPU        and 𝒞₆⁶
    with wf  and dc  as Burst      and cb
      or wd  and ex  as Balance    and cl
     and wx  and wb  as Background and cg

dynamize 𝒫₄⁴ and ℰ₂² as CPU        and 𝒞₆⁶
    with wx  and wb  as Background and cg
      or wc  and ft  as Migrate    and cm
     and wf  and dc  as Burst      and cb

dynamize 𝒫₄⁴ and ℰ₂² as CPU        and 𝒞₆⁶
    with wz  and hl  as Idle       and cz
