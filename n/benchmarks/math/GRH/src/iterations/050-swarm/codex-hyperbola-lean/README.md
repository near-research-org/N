# Exact hyperbola reflection

Proved in [Hyperbola.lean](Hyperbola.lean), Lean 4.34.1. All five exported axiom
reports contain only `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`.
These are classical identities, not a new cancellation bound.

Write `S = Nat.sqrt N`, `L(N) = Σ_{1≤n≤N} λ(n)`, and
`M(N) = Σ_{1≤n≤N} μ(n)`. Every quotient below is natural-number division.

- `moebius_floor_sum`, for N ≥ 1:
  `Σ_{d≤N} μ(d) · (N/d) = 1`.
- `folded_walk_hyperbola`, for every N:
  `S = Σ_{d≤S} λ(d) · (N/d) + Σ_{m≤S} L(N/m) − S·L(S)`.
- `class_walk_hyperbola`, for N ≥ 1:
  `1 = Σ_{d≤S} μ(d) · (N/d) + Σ_{m≤S} M(N/m) − S·M(S)`.
- `walk_stacking_hyperbola`, for every N:
  `L(N) = Σ_{u≤sqrt(S)} M(N/u²) + Σ_{d≤S} μ(d)·sqrt(N/d) − sqrt(S)·M(S)`.

All sums start at 1. The final identity splits the square-stacking convolution
at the square scale; its first block consequently reaches the fourth-root scale.

`convolution_hyperbola` proves the general identity over any commutative ring:

```text
Σ_{n≤N} (f*g)(n)
  = Σ_{a≤S} f(a) Σ_{b≤N/a} g(b)
  + Σ_{b≤S} g(b) Σ_{a≤N/b} f(a)
  − (Σ_{a≤S} f(a))(Σ_{b≤S} g(b)).
```

The proof partitions the pairs `ab ≤ N`: at least one factor is ≤ S; their
overlap is the complete S-by-S rectangle. In glyph terms, every sub-word / complement
pair below the cutoff meets the square scale. The overlap is counted once after
subtracting the rectangle. The specializations reuse the checked 041/046 identities
`λ*1 = squares` and `squares*μ = λ`.

## Recheck

```sh
N/research/math/rh/iterations/050-swarm/codex-hyperbola-lean/build.sh
```

This checks `Hyperbola.lean` against the 048 source-built dependencies in
`build/littlewood-048/` and the existing Mathlib/OpenAI slice. If those dependency
oleans are absent, run `048-littlewood/build.sh` first. Generated files stay in this
front's `build/` directory. Only this front's directory was changed.

## Where it stops

None of these equalities controls the absolute size of the unfolded walk. Taking
absolute values separately loses the cancellation between the two strips and their
overlap. The next useful step is a bound for that combined signed expression,
retaining the sub-word/complement correlation rather than bounding each sum alone.

## Status

Historical Lean verification of exact hyperbola identities. No estimate
controlling their combined signed remainder was proved; this front is wrapped up.
