# 123: the base case — short curves are positive

Lean (`ShortReach.lean`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

    reflection_positive_short : ∃ L₀ > 0, ∀ pole-free f with support in [−L/2, L/2], 0 < L ≤ L₀,
      0 ≤ Re (universe's weight on f paired with its mirror)

Pieces: `gammaBracket_gt` (space's slowing > −2π everywhere), `one_le_gammaBracket` (≥ 1 for |r| ≥ 120),
`plancherel_paperFT` (∫|F|² = 2π∫|f|²), `norm_paperFT_le_of_poleFree` (pole-free short f: F vanishes to
second order, |F(r)| ≤ (L/2)²(r² + (1/2 + |r|)/2)·‖f‖₁), `sq_integral_norm_le` (‖f‖₁² ≤ L‖f‖₂²),
`space_alone_positive` (∫|F|²·slowing ≥ 0 for L ≤ L₀ = 1/(120 K²)). Short curves see no prime circle
(122's `short_reach`), so this is positivity at reach L₀.
