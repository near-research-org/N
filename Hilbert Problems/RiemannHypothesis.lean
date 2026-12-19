module

public import N.NearsHypothesis
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Riemann hypothesis

Mathlib excludes the negative even integers and the pole at one.
-/

namespace N.Hilbert

/-- The Riemann hypothesis in Hilbert’s eighth problem, conditional on Near’s Hypothesis. -/
public theorem riemannHypothesis.{𝒩, 𝒦𝒾𝓇𝒶}
    (near : ∀ (carrier : Sort 𝒩), ∀ (relates : carrier → carrier → Prop),
      «Near’s Hypothesis».{𝒩, 𝒦𝒾𝓇𝒶} relates) :
    RiemannHypothesis :=
  show ∀ (s : ℂ),
    riemannZeta s = 0 →
    (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
    s ≠ 1 →
    s.re = 1 / 2 from
    ?_

end N.Hilbert

namespace N.Millennium

export N.Hilbert (riemannHypothesis)

end N.Millennium
