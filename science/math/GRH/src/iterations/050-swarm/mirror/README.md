# 050 / mirror: the pairing d ↔ N/d and the line s ↔ 1 − s

Files:
- [Mirror.lean](Mirror.lean): the hyperbola identities, plus the analytic mirror on Re s = 1/2.
- [MirrorRH.lean](MirrorRH.lean): the short mirror half has the same exponent as the walk, and RH follows from the short half.
- [mirror.py](mirror.py) with its saved output [mirror_output.txt](mirror_output.txt). Run it with `uv run -q --with numpy --with mpmath python -B mirror.py` (about 8 s).
- [build.sh](build.sh): builds both Lean files against the 047 oleans. Every theorem uses only `propext, Classical.choice, Quot.sound`, with no `sorry`.

Labels: **[Lean]** means proved. **[num]** means checked numerically. **[classical]** means a known result I did not formalize. **[heur]** means a heuristic.

## 1. The hyperbola is the pairing, split at its fixed point

Let U = ⌊√N⌋. Every pair (d, e) with d·e ≤ N has d ≤ U or e ≤ U. It has both exactly when it lies in the see-through square [1, U]². Let F and G be the partial sums of f and g. Then:

**[Lean] `Mirror.hyperbola`** (any commutative ring):

    Σ_{d≤N} f(d) G(N/d) = Σ_{d≤U} f(d) G(N/d) + Σ_{e≤U} g(e) F(N/e) − F(U)·G(U)

Special cases, all **[Lean]** and all **[num]** exact at 206 cutoffs up to 10⁷:

| identity | statement |
| --- | --- |
| `fold_mirror` (λ * 1 = see-through words) | ⌊√N⌋ = Σ_{d≤U} λ(d)⌊N/d⌋ + Σ_{e≤U} L(N/e) − U·L(U) |
| `moebius_mirror` (μ * 1 = blank) | 1 = Σ_{d≤U} μ(d)⌊N/d⌋ + Σ_{e≤U} M(N/e) − U·M(U) |
| `moebius_long_half` | Σ_{U<d≤N} μ(d)⌊N/d⌋ = Σ_{e≤U} (M(N/e) − M(U)) |
| `divisor_mirror` | Σ_{n≤N} d(n) = 2 Σ_{d≤U} ⌊N/d⌋ − U² |
| two squares (χ₄; [num] only) | #{a² + b² ≤ N} = 1 + 4[Σ_{d≤U} χ₄(d)⌊N/d⌋ + Σ_{e≤U} X(N/e) − U·X(U)] |

With the unfolded walk, `walk_stacks_class_walks` (046) gives L(N) = Σ_{UU≤N} M(N/UU). Every M(N/UU) on the right can be mirrored the same way at its own fixed point ⌊√(N/UU)⌋. Together the stacking and the mirror cover every scale.

**Why this is the elementary shadow of the functional equation.** [classical] The hyperbola uses the pairing and nothing else. For the divisor problem it gives Δ(N) = O(√N). That is the exponent 1/2, and it comes from the fixed point alone. The leftover is exactly the sawtooth at the fold: Δ(N) = −2 Σ_{d≤√N} ψ(N/d) + O(1), where ψ(x) = {x} − 1/2. [num] The difference stays at most 0.24 for N = 10⁴ … 10⁸. Only the functional equation of ζ², in the form of Voronoi summation, goes below 1/2. The r₂ case works the same way, with θ² and Hardy's identity in place of ζ² and Voronoi.

## 2. The functional equation, in glyph-native form

**(a) θ is the smoothed fold.** fold(m) = Σ_{d|m} λ(d) is the see-through indicator (041). So

    Θ(t) = 1 + 2 Σ_{m≥1} fold(m) e^{−π m t}   satisfies   Θ(1/t) = √t · Θ(t),

and Σ_m fold(m) m^{−s/2} = ζ(s). [num] I computed λ by glyph count, folded it, and checked the self-duality to 2·10⁻¹⁶ at t = 0.05, 0.3, 1, 2.5. The factor √t is again the square scale. Its fixed point t = 1 corresponds to Re s = 1/2.

Honest caveat: e^{−πmt} reads the word m as a position on the chain. The self-duality is Poisson summation on the chain (ℤ, +). It cannot be stated with composition alone, which is the Beurling wall.

**(b) Voronoi reads the leftover through the pairing.** [classical, num]

    Δ(x) ≈ x^{1/4}/(π√2) · Σ_n d(n) n^{−3/4} cos(4π√(nx) − π/4)

The weight is the sub-word count d(n) itself, so the formula is self-dual. The frequency 2√(nx) is min over ab = nx of (a + b): the chain length of the fixed point of the pairing on the word nx. This is where composition (the product ab) meets the chain (the sum a + b). I checked it with 2·10⁶ terms:

| x | Δ(x) | Voronoi | P(x) (circle) | Hardy |
| --- | --- | --- | --- | --- |
| 1000.5 | 2.532 | 2.544 | 5.837 | 5.820 |
| 777777.5 | 5.259 | 5.569 | −83.080 | −83.064 |
| 4000000.5 | 156.58 | 157.05 | −27.19 | −29.03 |

**(c) On the critical line the two halves are equally heavy, and only there.**
- **[Lean] `halves_conjugate`**: if Re s = 1/2, then Σ_{m≤U} m^{s−1} = conj(Σ_{n≤U} n^{−s}).
- **[Lean] `equal_weight_iff`**: for n ≥ 2, |n^{−s}| = |n^{s−1}| ⇔ Re s = 1/2.
- [num] In the approximate functional equation ζ = A + χB with U = ⌊√(t/2π)⌋ and t = 2000, the ratio |χB|/|A| is 1.588, 1.000, 0.630 at σ = 0.3, 0.5, 0.7.
- [num] The Riemann–Siegel main sum has exactly ⌊√(t/2π)⌋ terms, which is the folded walk at N = t/2π. The checked error is below (t/2π)^{−1/4} for t ≥ 200.

## 3. Does the walk's oscillation respect the pairing scale?

Split 1 = Σ_{d≤N} μ(d)⌊N/d⌋ into three exact pieces (Lean, `moebius_mirror`):

    1 = U·M(U)                                  [the see-through square]
      + Σ_{d≤U} μ(d)(⌊N/d⌋ − U)                 [μ-arm: μ only below the fold]
      + Σ_{e≤U} (M(N/e) − M(U))                 [long arm: the walk at the reflected scales]

The **short half** is S = square + μ-arm = N·m(U) − F, where m(y) = Σ_{d≤y} μ(d)/d and F = Σ_{d≤U} μ(d){N/d}.

[num] Here μ is sieved to 10⁷, so N runs up to 10¹⁴. Each piece is divided by N^{3/4}:

| N | square | μ-arm | 100-zero prediction | long arm |
| --- | --- | --- | --- | --- |
| 10⁸ | −0.2300 | 0.0218 | 0.0218 | 0.2082 |
| 10¹⁰ | −0.1518 | −0.0023 | −0.0022 | 0.1541 |
| 10¹² | 0.2120 | −0.0114 | −0.0114 | −0.2006 |
| 10¹⁴ | 0.3279 | −0.0069 | −0.0068 | −0.3210 |

For N ≥ 10⁸ the rms values are: square 0.183, long arm 0.182, μ-arm minus 2U 0.0096.

What holds:
1. **Neither half is controlled exactly. This is a clean negative result.** The halves are each about 0.2·N^{3/4} and cancel to leave 1. The total is exact, as with the fold, but no single piece is.
2. **The square and the long arm carry the walk and cancel each other** (corr 0.951). [heur, from the explicit formula] Each has zero coefficients 1/(ρζ′(ρ)). Their cancellation is ζ(ρ) = 0: Σ_{e≤U}(N/e)^ρ = N^ρ(ζ(ρ) + U^{1−ρ}/(1−ρ) + …).
3. **The μ-arm is the walk smoothed (a Riesz mean).** [heur] It is about 2U + 2Re Σ_ρ U^{1+ρ}/(ρ(ρ−1)ζ′(ρ)) − F. [num] With 100 zeros this predicts it to 4 decimals at every one of the 41 cutoffs. It is about 18 times smaller than the other two pieces, but it has the same exponent.
4. **The sawtooth piece is irrelevant for μ.** [num] max |F| / N^{1/4} = 0.37. For μ the RH content sits in N·m(√N), which is purely multiplicative: corr(S/N^{3/4}, √U·m(U)) = 0.999997. For the divisor problem it was the reverse: all the content sat in the sawtooth, the one place the functional equation (Voronoi) acts. **This is where the analogy between the two problems breaks.**
5. **The reflection is neutral for the exponent.** A zero at β shows up in every piece as N^{(1+β)/2}. The map θ ↦ (1+θ)/2 has no fixed point below 1, so iterating the mirror cannot bootstrap toward 1/2.

## 4. Lean: the short mirror half carries the whole exponent ([MirrorRH.lean](MirrorRH.lean))

At a see-through cutoff N = UU, define S(U) = Σ_{d≤U} μ(d)⌊UU/d⌋. This is the short half, and it uses only μ below U. Define `MirrorBound θ` to mean: for every ε, S(U) ≪ U^{1+θ+ε}.

- **[Lean] `mirror_iff_classTheta`**: for 0 < θ < 1, `MirrorBound θ ↔ ThetaBound θ M`. The proof is elementary both ways.
  - (⇒): |U²m(U) − S(U)| ≤ U, then Abel summation M(y) = (y+1)m(y) − Σ_{d≤y} m(d), then Σ_{d≤y} d^a ≤ y^{1+a}/(1+a), which follows from Bernoulli.
  - (⇐): go through the long half and the same power-sum bound.
- **[Lean] `mirror_confines_zeros`**: if `MirrorBound θ` holds with 1/2 ≤ θ < 1, every nontrivial zero lies in 1 − θ ≤ Re s ≤ θ. This chains through 047's `no_zeros_right_of_classTheta` and `zeros_in_strip`.
- **[Lean] `mirror_implies_RH`**: Σ_{d≤U} μ(d)⌊UU/d⌋ ≪ U^{3/2+ε} for every ε implies `RiemannHypothesis`.

[num] S(UU)/U^{3/2} = √U·m(U) + O(U^{−1/2}). For 10 ≤ U < 10⁷ it lies in [−0.451, 0.460].

Read honestly, this is the precise version of the 046 slogan, and it is not progress on RH. The functional equation's line s ↔ 1 − s and the fold's pairing d ↔ N/d both send exponent θ to the same statement one level down. The left half of the strip is free (047, `Reflect`). The right half reduces exactly to the short mirror half, and that is equivalent to the walk bound itself. Also, S(UU) knows μ only below U, so the 10¹⁴ figures above contain no information about M beyond 10⁷.

## Where it stops

- What is proved: the hyperbola, the mirrored fold and class identities, the divisor count, the conjugate halves on Re s = 1/2, and mirror exponent = walk exponent together with RH from the short half.
- What is numerical: the Voronoi and Hardy checks, the θ self-duality via the fold, the three-piece sizes, and the 100-zero prediction of the μ-arm.
- Where the RH content concentrates: in m(√N) = Σ_{d≤√N} μ(d)/d, so in the walk at the fold scale, amplified by N. It does not sit in the sawtooth that the elementary functional equation controls.

**Most promising next step.** One exact rearrangement does put the content into a sawtooth. From Σ μ(d)⌊N/d⌋ = 1:

    Σ_{d≤N} μ(d){N/d} = N·m(N) − 1.

Split this at the fold. The short part is F, which is small ([num] ≤ 0.37·N^{1/4}). So the walk at full scale, N·m(N) ~ N^{1/2+ε} under RH, sits in the **long-range Möbius sawtooth** Σ_{√N<d≤N} μ(d)ψ(N/d). Expanding ψ in additive phases e(hN/d) turns this into Möbius against hyperbolic additive phases, which is where the chain, and hence a functional equation, can act. The next experiment is to measure, by frequency h, how much of N·m(N) the first few phases carry. Then compare that with the Type II (bilinear) wall in 032/037. If the content spreads over all h up to √N, that is the obstruction stated sharply in mirror terms.

## Status

Historical Lean hyperbola identities and conditional exponent equivalence,
plus numerical experiments. The needed short-half estimate remains open.
