# 125: splitting a curve into two shorter pole-free curves

Lean (`Split.lean`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

- `correctors`: inside any interval, two bumps produce every pair of home/mirror values (their
  determinant is ≥ m₁m₂(e^{(b−a)/2−3d} − e^{(a−b)/2+3d}) > 0, d = (b−a)/8).
- `split_poleFree`: a pole-free f within W/2 of home is f₁ + f₂, both pole-free, f₁ within
  [−W/2, w/2] and f₂ within [−w/2, W/2] (each of width (W+w)/2 < W), for any 0 < w < W.

With `W_split` (124): W(f) = W(f₁) + W(f₂) + cross terms. The pieces' own energies are covered by the
step's hypothesis (reach (W+w)/2); the births newly reached between (W+w)/2 and W enter only through
the cross terms W(f₁, f₂) + W(f₂, f₁). Open: bound the cross terms.
- `Cross.lean`: `cross_pieces`: for pole-free f, g, W(f, g) = space's cross energy − the prime circles read across f and g; `space_cross`: space's cross energy is (1/2π)∫ F·conj G·slowing.
- `NewBirths.lean`: `tsupport_pair_subset`: supp f ⊆ [a,b], supp g ⊆ [c,d] ⇒ f paired with g's mirror lives in [a−d, b−c]. `new_births_cross` (0 ≤ w ≤ W): beyond (W+w)/2 both halves' own pairings vanish, f₁ with f₂'s mirror vanishes on the right and f₂ with f₁'s mirror on the left. So each newly reached birth is read once per side, by one cross pairing.

- `NewBirthTerm.lean`: `pair_swap`: (g with f's mirror)(x) = conj (f with g's mirror)(−x). `pair_add`: the pairing of f₁ + f₂ splits in four. `new_birth_term`: for a birth at x > (W+w)/2, the whole curve's tower term k(x) + k(−x) = 2·Re (f₂ with f₁'s mirror)(x). So the newly reached births subtract 2 Σ (log p / p^{m/2}) Re (f₂⋆f̃₁)(m log p) over p^m in (e^{(W+w)/2}, e^W].

- `Gram.lean`: **the step, exactly.** `posAt_iff_gram` (0 < δ < L): PosAt (L+δ) ⇔ for every pole-free left curve f₁ (within [−(L+δ)/2, (L−δ)/2]) and right curve f₂ (within [−(L−δ)/2, (L+δ)/2]), A = W(f₁) ≥ 0, B = W(f₂) ≥ 0, C² ≤ 4AB with C = W(f₁,f₂) + W(f₂,f₁) (real parts). `step_iff_cross`: given PosAt L, PosAt (L+δ) ⇔ `CrossCS L δ`, the cross Cauchy–Schwarz C² ≤ 4AB alone (the diagonal comes from PosAt L by shifting each curve home). So the recursive step is now exactly one inequality between left and right curves, and by `new_birth_term` the newly reached births enter C only.

- `Window.lean`: `cs_of_window`: positivity at reach L gives C² ≤ 4AB for any two pole-free curves inside one window of length L. `cs_unless_ends`: so `CrossCS L δ` can fail only when the left curve reaches the far-left strip [−(L+δ)/2, −(L−δ)/2) **and** the right curve reaches the far-right strip ((L−δ)/2, (L+δ)/2]: the two ends, L apart, meeting for the first time.

- `Unbounded.lean`: `posAt_mono`, `reflection_of_unbounded`, `reflection_of_jumps`: the step need not visit every reach. From the base, PosAt L → ∃ L' ≥ L + 1, PosAt L' gives reflection positivity, so each jump may land on a reach of our choosing.

The far-end pairs (left curve e₁ in the far-left strip, right curve e₂ in the far-right strip) pair at distance in [L−δ, L+δ]. There, space's cross energy and the births' weight Λ(n)/√n both have size e^{−L/2}, and pole-freeness cancels the births' average (the home term). What remains is the births' fluctuation around their average at distance L, measured against space's cross energy. That comparison is the open content of the step.

- `Mirror.lean`: **the flip across home.** `W_mirror`: W(θf, θg) = W(g, f) for the mirror θf(u) = conj f(−u).
  `W_even_odd`: W(f) = W(even part) + W(odd part), because the cross terms cancel. `posAt_iff_reflection`
  (0 < δ < L): PosAt (L+δ) ⇔ every pole-free curve g in the left window [−(L+δ)/2, (L−δ)/2] satisfies
  |X(g)| ≤ 2W(g), where X(g) = W(g, θg) + W(θg, g) is g's pairing with its own mirror across home. The even
  part of any curve is g₊ + θg₊ and the odd part is g₋ − θg₋, with g± = ½(f₁ ± θf₂) built from the split. So
  the cross inequality, which had two independent curves, is now one curve and its mirror:
  reflection positivity across home, in the exact sense of the step.

- `Freq.lean`: **the step in frequency.** `births_freq`: by Fourier inversion, the read births are a frequency
  weight, Σ_n Λ(n)/√n (k(log n) + k(−log n)) = (1/2π)∫ K(r) B(r) dr with B(r) = Σ_{n<N} 2Λ(n)/√n cos(r log n).
  `W_freq`: W(f, g) = (1/2π)∫ F conj G (slowing − B). `reflection_freq`: W(g) = (1/2π)∫|G|²(slowing − B) and
  X(g) = (1/π) Re ∫ G²(slowing − B). `posAt_iff_freq`: PosAt (L+δ) ⇔ every pole-free left curve g has
  |Re ∫ G² w| ≤ ∫ |G|² w, with w = slowing − B. Pointwise |Re G²| ≤ |G|², so the inequality holds for free
  wherever w ≥ 0. The whole step sits on the band where w < 0: there the phase of G² (the spins) must not
  line up with the negative weight better than |G|² does. Equivalently (|G|² ± Re G² = 2(Re G)², 2(Im G)²):
  ∫ (Re G)² w ≥ 0 and ∫ (Im G)² w ≥ 0.

- `Price.lean`: **prices beyond the horizon** (economics: prices are Lagrange multipliers, and a price can be
  changed for free by what the market cannot trade). `free_beyond`: if ψ vanishes on [−2h, 2h], then
  ∫ F conj G Ψ = 0 for all curves within [−h, h] (Fubini + Fourier inversion), so adding Ψ to the weight
  changes no energy. `posAt_of_price`: if some such ψ makes slowing − births + Re Ψ ≥ 0 at every
  frequency, positivity holds at reach 2h (with the integrability of |F|²·slowing as a named hypothesis,
  as in the explicit formula's source). So the negative band can be cancelled by a price set beyond the
  horizon, and the step becomes: extend the price as the reach grows. The explicit formula says the
  limiting price is the zeros' point measure, positive exactly when every zero comes home with its
  mirror.

- `Ledger.lean`: **the ledger at the zeros** (Pedro: apparent arbitrage is recursion). By the explicit formula,
  W(f, g) = Σ_ρ m_ρ F(γ_ρ) conj G(conj γ_ρ). For g and its mirror, each zero books outside value
  m G(γ) conj G(conj γ) and self-dealing m(G(γ)² + conj G(conj γ)²). `ledger_bound`: if every zero is its own
  mirror (Re ρ = 1/2, so γ real), then |X(g)| ≤ 2W(g) for every C² compactly supported g, because each zero
  books 2m Re G² against m|G|². For a distinct mirror pair (γ, conj γ) of multiplicity m, put
  a = G(γ), b = G(conj γ). Its contributions are Wpair = 2m Re(a conj b) and
  Xpair = 2m Re(a² + b²). Thus 2Wpair + Xpair = 2m Re((a + conj b)²), whereas
  2Wpair − Xpair = −2m Re((a − conj b)²); the minus sign in the second identity is essential.
  A single zero on the line instead contributes 4m(Re a)² and 4m(Im a)² respectively, both
  nonnegative. An off-line pair's expressions need not be nonnegative for arbitrary a, b.
  Calling the diagonal "outside value" and the cross pairing "self-dealing" is an economic
  interpretation; the arithmetic definitions alone do not identify external resources or prove
  that a bust recoups them. `ledger_bound` still assumes every zero is on the line.

- `Floor.lean`: **proof by contradiction, the attempt** (Pedro: negative energy would break a conservation law).
  The conservation laws in hand (Plancherel, `W_shift`, `W_mirror`, the explicit-formula ledger) are all
  unconditional, so they hold wherever the zeros are, and negative energy contradicts none of them by itself.
  What they give is an a priori floor: `energy_floor`: W(f) ≥ −(2π + Σ_{n<N} 2|Λ(n)/√n|)·∫|f|² for every pole-free
  f within [−h, h] (2h < log N). The contradiction needs a law that an off-line zero would break: an
  amplification that pushes some curve's energy below this floor (as Deligne's tensor powers do over finite
  fields). The floor grows like e^{L/2} with the reach, faster than what an off-line zero of real part β
  produces (about e^{(β−1/2)L}), so the floor alone cannot catch it.

Status: Lean-checked, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). The recursive step is reduced, exactly, to `CrossCS L δ`; proving CrossCS for all L is open.
