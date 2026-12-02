prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis
import ToN.NumberFields
import ToN.Adeles
import ToN.HeckeL
import ToN.ModularL
import ToN.SelbergClass
import ToN.AutomorphicGLn

/-!
# Automorphic Grand Riemann Hypothesis (`riemann/automorphic_grand_rh/Main.lean`)

Status: OPEN (All cuspidal automorphic L-functions `L(s, π)` on `GL_n(𝔸_K)` and Rankin–Selberg
products `L(s, π₁ × π₂)` across all `n ≥ 1` and all number fields `K`).
Standalone unlinked conjecture statements over `BracketComplex` via `ToN.AutomorphicGLn`.
-/

open ToN

/-- **Automorphic Grand Riemann Hypothesis (`Automorphic Grand RH`)**: for every rank `n ≥ 1`,
    every number field `K`, and every irreducible unitary cuspidal automorphic representation `π`
    of `GL_n(𝔸_K)`, all critical-strip zeros of `L(s, π)` lie on `Re(s) = 1/2`. -/
claim automorphic_grand_rh :
    (G : AdelicGLnGroup) → (π : CuspidalAutomorphicRep G) → OnCriticalLineStrip π.series.fn

/-- **Rankin–Selberg Grand Riemann Hypothesis**: for every pair of cuspidal automorphic
    representations `(π₁, π₂)`, all critical-strip zeros of `L(s, π₁ × π₂)` lie on
    `Re(s) = 1/2`. -/
claim rankin_selberg_grand_rh
    (RS : (G1 G2 : AdelicGLnGroup) → (π1 : CuspidalAutomorphicRep G1) →
          (π2 : CuspidalAutomorphicRep G2) → RankinSelbergL G1 G2 π1 π2) :
    (G1 G2 : AdelicGLnGroup) → (π1 : CuspidalAutomorphicRep G1) → (π2 : CuspidalAutomorphicRep G2) →
      OnCriticalLineStrip (RS G1 G2 π1 π2).toSelberg.series.fn
