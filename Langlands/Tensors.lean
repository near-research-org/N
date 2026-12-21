prelude
import N.Primes

dynamize Contravariant as 𝒰
    loop Positive      as ↑
    then Neutral       as ─
    then Negative      as ↓
    then Neutral       as ─
    loop Positive      as ↑

dynamize Contravariant as 𝒰̄
    loop Negative      as ↓
    then Neutral       as ─
    then Positive      as ↑
    then Neutral       as ─
    loop Negative      as ↓

dynamize Covariant as 𝒟
    loop Forward   as ↻
    then Static    as ∅
    then Backward  as ↺
    then Static    as ∅
    loop Forward   as ↻

dynamize Covariant as 𝒟̄
    loop Backward  as ↺
    then Static    as ∅
    then Forward   as ↻
    then Static    as ∅
    loop Backward  as ↺

-- In X_q^p the Time subscript q counts covariant slots (𝒟) first.
-- The Memory superscript p counts contravariant slots (𝒰) second.
-- Omit a zero axis. Rank pairs below are (Time, Memory).

-- (0, 1) Contravariant vector (1 up, 0 down).
structure Tensor as 𝒯¹
     with Vector as 𝒰

-- (1, 0) Covariant covector / 1-form (0 up, 1 down).
structure Tensor   as 𝒯₁
     with Covector as 𝒟

-- (1, 1) Linear operator / matrix (1 output up, 1 input down).
structure Tensor   as 𝒯₁¹
     with Vector   as 𝒰
      and Covector as 𝒟

-- (0, 2) Contravariant bivector / 2-tensor (2 up, 0 down).
structure Tensor as 𝒯²
     with First  as 𝒰
      and Second as 𝒰

-- (2, 0) Metric tensor g_μν (0 up, 2 down; defines distance / inner product).
structure Tensor as 𝒯₂
     with First  as 𝒟
      and Second as 𝒟

-- (3, 1) Riemann curvature tensor R^μ_νρσ (1 up, 3 down; General Relativity).
structure Tensor as 𝒯₃¹
     with Output as 𝒰
      and First  as 𝒟
      and Second as 𝒟
      and Third  as 𝒟
