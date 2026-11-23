import FTNSurfaceSyntax

/-! Regression checks for expressions explicitly rejected by the user.
These commands must fail to elaborate; they are not accepted FTN examples. -/
open FTNNative
open scoped FTNSurfaceSyntax

/-- error: Juxtaposing variable coefficients is not FTN composition. Use the accepted origin/projection meaning; ordinary scalar multiplication is not inferred. -/
#guard_msgs in
example (a b : ℝ) : Expression := ε^((a b)·τ)

/-- error: Juxtaposing variable coefficients is not FTN composition. Use the accepted origin/projection meaning; ordinary scalar multiplication is not inferred. -/
#guard_msgs in
example (p : PrimeBase) (a b : ℝ) : Expression := ε^((p a b)·τ)

/-- error: Juxtaposing variable coefficients is not FTN composition. Use the accepted origin/projection meaning; ordinary scalar multiplication is not inferred. -/
#guard_msgs in
example (f : ℝ → ℝ) (a b : ℝ) : Expression := ε^(((f a) b)·τ)

