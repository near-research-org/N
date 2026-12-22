prelude
import Langlands.Reals
import Langlands.Lagrangian

dynamize Belief    as b¹
    with Certain   as ↑
      or Uncertain as ─
     and Refuted   as ↓

dynamize Coding   as κ₁
    with Compress as ↻
      or Optimal  as ∅
     and Expand   as ↺

dynamize b¹ and κ₁ as Entropy    and ℐ₁¹
    with ↑  and ∅  as Compressed and ic
      or ─  and ↻  as Encode     and ik
     and ↓  and ∅  as Surprised  and is

dynamize b¹ and κ₁ as Entropy    and ℐ₁¹
    with ↓  and ∅  as Surprised  and is
      or ─  and ↺  as Decode     and ix
     and ↑  and ∅  as Compressed and ic

dynamize b¹ and κ₁ as Entropy    and ℐ₁¹
    with ─  and ∅  as Optimal    and i0

dynamize ℐ₁¹ and ℝ₁¹ as Compression and 𝒦₂²
    with ic  and δ   as Distill     and k0
      or ik  and l   as Prune       and k1
     and is  and Δ   as Generalize  and k2

dynamize ℐ₁¹ and ℝ₁¹ as Compression and 𝒦₂²
    with is  and Δ   as Generalize  and k2
      or ix  and r   as Ground      and k3
     and ic  and δ   as Distill     and k0

dynamize ℐ₁¹ and ℝ₁¹ as Compression and 𝒦₂²
    with i0  and o   as MinimumMDL  and kEq
