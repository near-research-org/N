prelude
import N

enumerate Qubit         as ψ
     with One           as ↑
       or Superposition as ─
      and Zero          as ↓

structure QPair as ψ₂
     with High  as ψ
      and Low   as ψ

structure QNibble as ψ₄
     with High    as ψ₂
      and Low     as ψ₂

structure QByte as ψ₈
     with High  as ψ₄
      and Low   as ψ₄
