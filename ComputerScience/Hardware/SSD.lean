prelude
import ComputerScience.UTM

dynamize ℳ₁¹ and α₁¹ as Storage and 𝒮₂²
    with s   and run as Load
      or r   and err as Miss
     and v   and can as Dirty

dynamize ℳ₁¹ and α₁¹ as Storage and 𝒮₂²
    with v   and can as Dirty
      or w   and ok  as Flush
     and s   and run as Load

dynamize ℳ₁¹ and α₁¹ as Storage and 𝒮₂²
    with z   and p   as Closed

dynamize 𝒮₂²   and 𝒮₂²   as SSD and 𝒮₄⁴
    with Load  and Miss  as ReadPage
      or Miss  and Dirty as Program
     and Dirty and Flush as Erase

dynamize 𝒮₂²   and 𝒮₂²   as SSD and 𝒮₄⁴
    with Dirty and Flush as Erase
      or Flush and Load  as WearLevel
     and Load  and Miss  as ReadPage

dynamize 𝒮₂²    and 𝒮₂²    as SSD and 𝒮₄⁴
    with Closed and Closed as Standby
