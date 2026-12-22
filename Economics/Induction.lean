prelude
import ComputerScience.UTM
import ComputerScience.DataStructures.Runtime
import Math.Information
import Economics.Capital

dynamize ℳ₁¹  and α₁¹ as Specialist and 𝒮₂²
    with s    and run as Sealed     and sp0
      or Read and err as Refuted    and sp1
     and v    and can as Reverted   and sp2

dynamize ℳ₁¹ and α₁¹ as Specialist and 𝒮₂²
    with v   and can as Reverted   and sp2
      or w   and ok  as Committed  and sp3
     and s   and run as Sealed     and sp0

dynamize ℳ₁¹ and α₁¹ as Specialist and 𝒮₂²
    with z   and p   as Idle       and spEq

dynamize 𝒮₂²  and 𝒦₂² as Predictor and 𝒫₄⁴
    with sp0  and k1  as SealMDL   and pr0
      or sp1  and k2  as Surprise  and pr1
     and sp2  and k3  as Realign   and pr2

dynamize 𝒮₂²  and 𝒦₂² as Predictor and 𝒫₄⁴
    with sp2  and k3  as Realign   and pr2
      or sp3  and k0  as CommitMDL and pr3
     and sp0  and k1  as SealMDL   and pr0

dynamize 𝒮₂²  and 𝒦₂² as Predictor and 𝒫₄⁴
    with spEq and kEq as FixedMDL  and prEq

dynamize 𝒮₂²  and 𝒢₂² as SelfInduction and ℛ₄⁴
    with sp0  and g1  as Seed          and r0
      or sp1  and g2  as Test          and r1
     and sp2  and g3  as Reclaim       and r2

dynamize 𝒮₂²  and 𝒢₂² as SelfInduction and ℛ₄⁴
    with sp2  and g3  as Reclaim       and r2
      or sp3  and g0  as ScaleUp       and r3
     and sp0  and g1  as Seed          and r0

dynamize 𝒮₂²  and 𝒢₂² as SelfInduction and ℛ₄⁴
    with spEq and gEq as Converged     and rEq
