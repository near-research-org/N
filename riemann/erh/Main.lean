prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis
import ToN.NumberFields
import ToN.SelbergClass
import ToN.HeckeL

/-!
# Extended & Hecke Riemann Hypothesis (`riemann/erh/Main.lean`)

Status: OPEN (Dedekind zeta functions `ζ_K(s)` and idele-class Hecke L-functions `L(s, ψ)`).
Standalone unlinked conjecture statements over `BracketComplex` via `ToN.HeckeL`.
-/

open ToN

/-- **Extended Riemann Hypothesis (`Dedekind ERH`)**: for every algebraic number field `K`,
    all critical-strip zeros of the Dedekind zeta function `ζ_K(s)` lie on `Re(s) = 1/2`. -/
claim dedekind_erh (Z : (K : NumberFieldIdeals) → DedekindZetaL K) :
    (K : NumberFieldIdeals) → OnCriticalLineStrip (Z K).toSelberg.series.fn

/-- **Hecke Riemann Hypothesis (`Hecke RH`)**: for every algebraic number field `K` and every
    unitary idele-class Hecke character `ψ`, all critical-strip zeros of `L(s, ψ)` lie on
    `Re(s) = 1/2`. -/
claim hecke_rh (H : (K : NumberFieldIdeals) → (ψ : HeckeCharacterData K) → HeckeLFunction K ψ) :
    (K : NumberFieldIdeals) → (ψ : HeckeCharacterData K) →
      OnCriticalLineStrip (H K ψ).toSelberg.series.fn
