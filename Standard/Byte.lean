prelude
import N

enumerate Bit  as 𝒷
     with One  as ↑
      and Zero as ↓

structure Pair as 𝒷₂
     with High as 𝒷
      and Low  as 𝒷

structure Nibble as 𝒷₄
     with High   as 𝒷₂
      and Low    as 𝒷₂

structure Byte as 𝔹
     with High as 𝒷₄
      and Low  as 𝒷₄
