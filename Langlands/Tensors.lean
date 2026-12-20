prelude
import Langlands.Lattice
import Langlands.Calculus

-- Tensor algebra in (p, q) contravariant / covariant rank notation (𝒯ᵖ_q):
-- upper index p counts contravariant vector slots (ℤ),
-- lower index q counts covariant dual / gradient slots (∇).

-- (0, 0)-tensor: Scalar (0 up, 0 down).
structure Tensor as 𝒯⁰₀
     with Scalar as ℤ⁰

-- (1, 0)-tensor: Contravariant vector (1 up, 0 down).
structure Tensor as 𝒯¹₀
     with Vector as ℤ

-- (0, 1)-tensor: Covariant covector / 1-form (0 up, 1 down).
structure Tensor   as 𝒯⁰₁
     with Covector as ∇

-- (1, 1)-tensor: Linear operator / matrix (1 output up, 1 input down).
structure Tensor   as 𝒯¹₁
     with Vector   as ℤ
      and Covector as ∇

-- (2, 0)-tensor: Contravariant bivector / 2-tensor (2 up, 0 down).
structure Tensor as 𝒯²₀
     with First  as ℤ
      and Second as ℤ

-- (0, 2)-tensor: Metric tensor g_μν (0 up, 2 down; defines distance / inner product).
structure Tensor as 𝒯⁰₂
     with First  as ∇
      and Second as ∇

-- (1, 3)-tensor: Riemann curvature tensor R^μ_νρσ (1 up, 3 down; General Relativity).
structure Tensor as 𝒯¹₃
     with Output as ℤ
      and First  as ∇
      and Second as ∇
      and Third  as ∇
