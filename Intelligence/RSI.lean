prelude
import Economics.Capital
import Economics.Induction

dynamize 𝒫₄⁴ and ℛ₄⁴ and 𝒜₂² as RSI and ℐ₁₀¹⁰
    with pr0 and r1  and f1  as Hypothesize
      or pr1 and r2  and f2  as Evaluate
     and pr2 and r3  and f3  as Reallocate

dynamize 𝒫₄⁴ and ℛ₄⁴ and 𝒜₂² as RSI and ℐ₁₀¹⁰
    with pr2 and r3  and f3  as Reallocate
      or pr3 and r0  and f0  as Evolve
     and pr0 and r1  and f1  as Hypothesize

dynamize 𝒫₄⁴  and ℛ₄⁴ and 𝒜₂² as RSI and ℐ₁₀¹⁰
    with prEq and rEq and fEq as FixedPoint
