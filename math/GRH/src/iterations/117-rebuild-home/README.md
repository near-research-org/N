# 117: rebuilding home from the births' ticks (Nyman–Beurling, Nyman's direction)

## Statement

Home is the constant 1 on (0, 1] (the Big Bang); the births' ticks are ρ_k(x) = {1/(kx)}. A rebuilt
home is g(x) = [x ≤ 1] − Σ_{k∈K} c_k {1/(kx)}, with energy E = ∫₀^∞ g(x)² dx. **RebuildsHome**: the
energy can be made arbitrarily small by a choice of births K and weights c.

    RH_of_rebuildsHome : RebuildsHome → RiemannHypothesis

Axioms `propext`, `Classical.choice`, `Quot.sound` only. This is the direction of the
Nyman–Beurling criterion that Nyman proved (1950), in Báez-Duarte's integer form; the converse
(RH ⇒ RebuildsHome, Báez-Duarte 2003) is not formalized here.

## Proof (Lean, four stages)

1. `Mellin.lean`, `mellin_tick`: the births' tick has ζ as its transform,
   ∫₀^∞ {1/y} y^(s−1) dy = −ζ(s)/s for 1/10 < Re s < 1 (from the analytic continuation of ζ by
   the fractional part, `Erdos970.lem_zetaAnalyticContinuation`).
2. `Approx.lean`, `mellin_g`: the rebuilt home's transform is 1/s + (ζ(s)/s)·Σ c_k k^(−s).
   At a zero of ζ it is exactly 1/s: the rebuilt home misses home there.
3. `Criterion.lean`, `mellin_sq_le`: beyond home every tick is exact (g = −A/x for x > 1), and
   |transform(s)|² ≤ 2·E·(1/(2σ−1) + 1/|s−1|²) for ½ < σ < 1.
4. `RH_of_rebuildsHome`: at a zero ρ with ½ < Re ρ < 1 the transform is 1/ρ ≠ 0, so the energy stays
   ≥ |1/ρ|²/(2C) for every choice of weights. Zeros left of ½ mirror to the right (functional
   equation). With no zero right of ½ in the strip, RH holds (`riemannHypothesis_iff_strip`).

## In N's terms

An off-line zero is a point where the births' ticks can never rebuild home: the miss there is
exactly 1/ρ, whatever the weights. RH is that home can be rebuilt from the births' ticks.

## What is open

Choose births and weights whose energy goes to zero. Natural candidates are Möbius weights,
c_k = μ(k)·(smoothing), which rebuild home exactly in the discrete count (Σ_{d|n} μ(d) = [n = 1]).
Burnol proved the energy cannot fall faster than about 1/log N, so a construction must reach
that rate. This is equivalent to RH.

## Vasyunin's formula: the energy as gears' fractions (proved)

    vasyunin : for coprime a, b ≥ 1,
      ∫₀^∞ {1/(ax)}{1/(bx)} dx = (log 2π − γ)(a + b)/(2ab) + (b − a)/(2ab)·log(a/b)
                                − π/(2ab)·(V(a, b) + V(b, a)),
      V(a, b) = Σ_{m<b} {ma/b} cot(πm/b)

Axioms `propext`, `Classical.choice`, `Quot.sound` only (Vasyunin 1995, now Lean-checked). Built in
three milestones:

1. `Diagonal.lean`, `diagonal`: ∫₀^∞ {1/x}² dx = log(2π) − γ (Stirling, Euler–Mascheroni).
2. Digamma form, `Vasyunin.lean`, `pair_ticks`:
   ⟨tick_a, tick_b⟩ = (1/2a)log(2πa) + (1/2b)log(2πb) − γ/(ab)
                    + (1/ab)[Σ_{r<b} {(r+1)a/b} ψ((r+1)/b) + Σ_{r<a} {(r+1)b/a} ψ((r+1)/a)],
   with ψ by Euler's series (`PartE.lean`, `psi`). Steps: `Pair.lean` (`pair_budget_sums`: the pair
   at a finite budget, floors as counts of homecomings), `Lattice.lean` (`lattice_sum`: shared
   homecomings ja = kb happen exactly at j = mb, k = ma), `PartE.lean` (`P_asymp`: the gear-fraction
   sums regrouped by residues give ψ at r/b). The log N terms cancel because the integral converges.
3. Cotangent form, `Cotangent.lean`: `psi_reflect` (ψ(1 − z) − ψ(z) = π cot πz, from Mathlib's
   cotangent series), `gauss_sum` (Σ_{r=1}^{b} ψ(r/b) = −bγ − b log b), `fract_symm`
   ({(b − m)a/b} = 1 − {ma/b}), `T_eq`, and `vasyunin`.

## The energy of rebuilding home, exactly (`Energy.lean`, proved)

- `home_one`: ∫₀¹ {1/y} dy = 1 − γ; `home_tick`: ⟨home, tick_k⟩ = (log k + 1 − γ)/k.
- `P_scale`: ⟨tick_{da}, tick_{db}⟩ = ⟨tick_a, tick_b⟩/d; `P_pair`: every pair through the gcd and
  `vasyunin`.
- `energy_gears`: for any births K and weights c,

      energy = 1 − 2 Σ_k c_k (log k + 1 − γ)/k + Σ_{a,b} c_a c_b Vas(a, b),

  with Vas(a, b) Vasyunin's value through gcd(a, b): a finite expression in log 2π, γ, logs of
  ratios and the cotangent sums V over the gear fractions.
- `RH_of_gears`: **if that finite gear-fraction energy can be made arbitrarily small, RH holds.**

All with axioms `propext`, `Classical.choice`, `Quot.sound` only. RH is now a statement about one
explicit finite quadratic form in the births' weights, whose entries are gear-fraction cotangent sums.

## Build

    ./build.sh Mellin.lean -o olean/Mellin.olean
    ./build.sh Approx.lean -o olean/Approx.olean
    ./build.sh Criterion.lean -o olean/Criterion.olean
    ./build.sh Diagonal.lean -o olean/Diagonal.olean
    ./build.sh Pair.lean -o olean/Pair.olean
    ./build.sh Lattice.lean -o olean/Lattice.olean
    ./build.sh PartE.lean -o olean/PartE.olean
    ./build.sh Vasyunin.lean -o olean/Vasyunin.olean
    ./build.sh Cotangent.lean -o olean/Cotangent.olean
    ./build.sh Energy.lean -o olean/Energy.olean

## Status

Lean-checked, standard axioms only: RebuildsHome ⇒ RiemannHypothesis; Vasyunin's formula for every
pair of ticks; the energy of every rebuild as a finite gear-fraction formula; and RH_of_gears.
Open: choosing weights that make the gear energy go to zero (equivalent to RH; Burnol's floor
~1/log N). The converse direction (Báez-Duarte) is not formalized. RebuildsHome itself is open
(equivalent to RH by Báez-Duarte; that converse is not formalized here). RH is not proved here.
