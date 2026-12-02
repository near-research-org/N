prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis
import ToN.SelbergClass

/-!
# Selberg Class & Relaxed Selberg Class RH (`riemann/selberg_rh/Main.lean`)

Status: OPEN (Single horizontal peak of the RH theorem graph).
Standalone unlinked conjecture statements over `BracketComplex` via `ToN.SelbergClass`.
-/

open ToN

/-- **Strict Selberg Class RH**: every textbook Selberg class L-function `F ∈ 𝒮` has all
    critical-strip zeros on `Re(s) = 1/2`. -/
claim strict_selberg_rh :
    (F : StrictSelbergL) → OnCriticalLineStrip F.base.series.fn

/-- **Relaxed Selberg Class RH (Single Horizontal Peak)**: every Dirichlet series satisfying
    Jacquet–Shalika absolute convergence (`abscissa ≤ 1`), pole only at `s = 1`, Luo–Rudnick–Sarnak
    local bounds (`θ < 1/2`, `Re(μ_j) > -1/2`), and a completed Gamma functional equation
    `s ↔ 1 - s` has all critical-strip zeros on `Re(s) = 1/2`. -/
claim relaxed_selberg_rh :
    (F : RelaxedSelbergL) → OnCriticalLineStrip F.series.fn
