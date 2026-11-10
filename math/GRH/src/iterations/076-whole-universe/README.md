# 076 — Summing the whole universe: a level, waves, and a conservation law

075 recorded better balance for the complete collection at the tested cutoff;
it did not prove that behavior for every cutoff. Physics (Seeliger, O4) needs a rule for how the whole universe is summed. For a prime
universe, bridge 004 found ζ's rule. This step applies that rule to the arrows of the birth rule.

## N1 statements (provisional notation from 072)

1. **The thermal sum has a −2 residue contribution; it is not constant.**
   - **The thermal sum.** Weight each tick n by e^(−n/T) and add every arrow. In the physics
     reading this is a temperature T, a Boltzmann factor; Pedro's earlier idea was the zeta
     distribution as a Gibbs distribution.
   - **What it gives.** The residue at zero contributes 1/ζ(0) = −2. The corrections include 12/T
     (from s = −1) and one wave per zero. The thermal weight suppresses each wave by Γ(ρ), about
     10⁻⁹ at the first zero.
   - **Analytic interpretation.** Mellin contour shifting separates residue contributions.
     The ordinary sum is temperature-dependent; the residues are not a conservation law.
   - **Record R1.** −1.170, −1.887, −1.988, −1.9988, −1.99988, −1.999988 for T = 10 to 10⁶, which
     is −2 + 12/T.
2. **The sharp walk is the level plus one wave per zero:**

     M(x) = −2 + Σ_ρ x^ρ/(ρ ζ′(ρ)) + (tiny terms from the trivial zeros).

   This is a schematic explicit formula, not an established unconditional identity here:
   the displayed coefficients require simple zeros, and the zero sum needs a specified
   limiting procedure and endpoint convention. Multiple zeros require higher-pole terms.

   - **Record R2,** with 100 zeros: M(7000) = −25 against −24.61; M(10⁴) = −23 against −25.79;
     M(10⁵) = −48 against −41.10. The rest is the higher waves.
3. **Scale-time.** Read the walk in u = log x, divided by √x.
   - **Each wave** is then e^((β − ½)u) · e^(iγu), where ρ = β + iγ.
   - **RH says every wave is a pure oscillation:** β = ½, no growth.
   - **A wave with β > ½ grows** exponentially in scale-time.
4. **RH as a weighted scale-energy bound.**
   - **The statement.** RH ⇔ for every σ > ½, the scale-time energy weighted by e^(−2(σ−½)u) is
     finite. That is, ∫ M(x)² x^(−2σ−1) dx < ∞.
   - **Analytic interpretation.** Plancherel, with ∫ M(x) x^(−s−1) dx = 1/(s ζ(s)).
   - **In words.** In scale-time, the energy of the whole universe's walk never grows faster than
     every exponential.
     This is weighted integrability, not a claim that energy is literally constant in time.
   - **The energy law (065) applied to finitely many waves.** Distinct frequencies average out.
     Passing to all waves and obtaining Σ 1/|ρζ′(ρ)|² requires convergence and interchange
     estimates; that conclusion has not been derived from RH here.
   - **Record R3** (to 10⁸):
     - **The mean energy over growing windows** is 0.0386, 0.0358, 0.0338, 0.0328 and 0.0322 at
       x = 10⁴, 10⁵, 10⁶, 10⁷ and 10⁸. It is levelling, not growing.
     - **The first 100 zero waves** account for 0.0283 of it, about 88%. The higher waves carry
       the rest.

## The physics reading

- **Reversibility is not sufficient for pure oscillations.** A reversible system can have
  growing modes (for example q″=q). A positive definite invariant energy with suitable
  control of the observable is an additional requirement; it has not been constructed here.
- **The prime universe is conservative.** Read in scale-time, RH says the prime universe has no
  time-odd modes: every wave is pure and nothing grows. **The primes don't radiate.**
- **An off-line zero would be a growing mode,** the prime universe's version of radiation.
- **The residue level is −2 (R1);** the full thermal sum is not temperature-independent.

## The door

This is where classical mathematics stands:
- **The scaling flow.** Connes puts the zeros as the spectrum of the scaling flow (scale-time) on
  the adele class space.
- **Weil's criterion.** RH ⇔ a positivity: energies are never negative.
- **Here before.** 063 and 064 reached this same door.

So the whole-universe rule leads straight to the classical door, as 073 and 074 did.

**Our candidate trick.**
- **What the birth rule already has.** It is reversible in tick-time. Every center can be run
  back one click, and births are undone at their own ticks: the state at a tick determines its
  past.
- **What would be enough.** If tick-time reversibility could be carried over to conservativity in
  scale-time, RH would follow.
- **The gap.** Ticks (+1) and scale (merging, ×) are the two drawings of 074. The carrying over is
  exactly where they must meet.
- **078's obstruction.** The finite-center class arrows do not converge in the tick
  odometer's invariant L² norm, despite stabilizing at every ordinary integer.
  [The exact calculation](../078-birth-certificate/Scale.md) rules out simply taking that
  limit to obtain the needed scale-time observable.

## Stuck

- **The carrying over.** From reversibility in ticks (the chain drawing) to conservativity in
  scale (the flower drawing). That is the +1 against merging of 073 and 074, now in the language
  of dynamics.
- **No record can show it.** The energy levels off up to 10⁸, but a growing wave with β slightly
  above ½ would grow too slowly to see.

## Status

- **N1 statements.** 1–4, with declared analytic interpretations: Mellin, Plancherel, the explicit
  formula.
- **Records.** R1–R3, to 10⁸.
- **The physics reading.** Labelled as a reading.
- **No Lean.** None.
- The residue level and finite wave records
  do not construct a positive invariant scale-energy. Reversibility alone is
  insufficient, and the required weighted energy control remains open.
