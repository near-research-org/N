# Force, in N1 and checked in Lean

The locked model of force ([MODEL.md](../MODEL.md) §3): the parts that are mathematics.

## N1 statement

1. **An even sky pulls nothing.** Each spin's reach is centred on itself. Summing an odd pull
   (f(−x) = −f(x)) over a set of spins closed under mirroring gives zero, for every spin.
2. **The switch.** Two spins whose rhythms differ by D, coupled with strength K, lock exactly when
   |D| ≤ 2K. Locking means their phase difference has a resting point: dφ/dt = D − 2K sin φ = 0.
   Unlocked, the arrows turn against each other and the pull's projection averages away.

## Lean

[Force.lean](Force.lean) checks `even_sky_cancels` and `locks_iff`. There is no `sorry`, and the
axioms are only Lean's standard ones. Build it as in [time](../time/README.md).

## Numerics (suite)

- **The integral** (suite/force_integral.py): a clump's pull falls as d^−1.997, and the outward
  average gives c² to 0.68.
- **The switch** (suite/force_integral.py): a step, smoothed into a tail by the jiggle.
- **The W's reach is not a locking distance** (suite/switch_ranges.py).

## Through N1's prover

On 2026-11-05 this file went through Codex's `n` pipeline:
1. `n build` with the slice environment;
2. `n import lean` with the named roots in
   [n1-requests/force.json](../n1-requests/force.json);
3. `n check`: source audit plus replay in a fresh trust-zero kernel. Every check passed; the axioms
   are `propext`, `Classical.choice` and `Quot.sound`;
4. `n install`, into the local registry.

## The force rule as a function of time (N, 2026-11-06)

Source: the mathematics record `N/rh/iterations/092-n-rules` (README §3b and F3-DERIVATION.md)
and `093-ftm` (Theorem 4). This physics page only reads it. The three clauses:

- **F1, conservation.** Composition keeps size: lengths are kept, there is no arbitrage, and it
  is the Noether charge of the tick. Status in N: **kernel-checked per finite clock**
  (`parseval.n1`, `signal.n1`, `energy.n1`). For growing time it needs R1/R2, which are open.
- **F2a, a clock is a circle.** This is now a **theorem, not an axiom**. It follows from S1 (one
  parameter), F1, and S3's composition being substitution, which is associative by construction.
  Every clock's readings form one circle in one plane about one axis. Status in N: a paper
  derivation recorded in 092 §3b, not yet kernel-checked as a separate statement.
- **F2b, the ambient 3 belongs to S4, the force.** The 3 directions are not a property of clocks.
  They enter where the force needs a torque axis. Cross products exist only in 3 and 7
  directions, and associativity removes 7.
- **F3, no focusing.** For a finite clock it is a paper theorem in the weak form λ ≤ B·|S|/L, from
  F1 plus composition-positivity (Cauchy–Schwarz). On prime clocks it is at its strongest. **For
  growing time it is OPEN.** That open form is Near's Ring Conjecture, so it carries GRH's
  weight. The R-rules (R1 sphere weight, R2 mirror, R3 concentration) are also open.

### What changes in the physics derivations

1. **Moving clocks (the lock), from two locked premises to F1 + F2a.**
   - **Before.** Two separate locked premises: "a clock is the wobble loop" (THEORY.md, moving
     clocks) and "a spin is a vector of unit size" (MODEL.md §3, item 4).
   - **Now.**
     - F2a makes the clock's readings a circle in one plane.
     - F1 keeps the composed length, so the total speed is c at every phase.
     - Drift v plus the turning velocity u has constant length for every phase only if v is
       orthogonal to the circle's plane. If v lay in the plane, |v + u| would change around the
       loop and break F1.
     - So |u|² = c² − v², and the loop turns slower by √(1 − v²/c²).
   - **Remaining parameter.** c itself (the "c from the pull of the whole universe" row stays
     OPEN).
   - **Scope.** F1 is checked per finite clock and F2a is a paper theorem. The derivation is
     paper-level and not kernel-checked.
   - **Checker rows.** The rows that rest on it were already labelled derived, and their values
     do not change: muon storage lifetimes, Ives–Stilwell, and the Double Pulsar time-dilation
     ratio. What changes is the label of their premise.
2. **The emission reciprocity step, reduced.**
   - **Before.** radiation.py put in "pulls 2× → emits 2× in amplitude" as a separate premise.
   - **Now.**
     - The force is one odd integrand (the Lean `even_sky_cancels` form, f(−x) = −f(x)). So the
       coupling of a source S to a locked-spin mode L equals the coupling of L to S (action equals
       reaction).
     - F1 then sets the energy carried off by L equal to the energy the orbit loses.
     - So the emission amplitude is the same vertex as the pull, and power goes as its square:
       2× pull gives 4× power, which is Einstein's 1/45.
   - **What is still put in.** The static 2× pull of locked spin has to carry over to the
     oscillating coupling. That is the same "pull weighs ρ + 3p" premise the clocks-in-a-pull row
     already rests on. So the reciprocity step is no longer a separate premise: it merges into one
     that is already counted.
   - **Scope.** Paper derivation, not kernel-checked. The suite row stays PASS*.
3. **Why 3, sharpened.**
   - **Before.** MODEL.md §3 said turning needs "exactly 3 directions (or the octonions' 7)".
   - **Now.** By F2b, S3's associativity removes 7, so the torque axis needs exactly 3. This
     matches suite/algebra.py and suite/cross.py.
   - **Checker rows.** No catalogue row measures it.
4. **F3 and the bound states: no progress, recorded as a blocker.**
   - **The physics reading (a proposal, not derived).** A bound state is energy focused into a
     small window. How much may focus, and at what cost, is what F3 bounds. The finite-clock form
     gives only uncertainty-type bounds. The suite already uses those implicitly (wave mechanics
     from E = ħω, p = ħk).
   - **What it does not give.** The numbers the composite sector lacks need the weighted
     growing-time form plus the R-rules, and those are open:
     - the slowing of spins on overlap (deuteron, nuclear binding);
     - the quark pull σ and the inside quark mass (hadron masses, radii, magnetic moments);
     - screening beyond the simplest estimate (helium);
     - the 1S Lamb shift.
   - **Checker rows.** None of them move. See suite/BLOCKERS.md, "Blocked on F3 / R-rules".

## Status

- **Lean-checked:** the cancellation and the locking condition.
- **From N (2026-11-06):**
  - F1 is kernel-checked per finite clock.
  - F2a is a theorem by paper derivation (092).
  - F3 is a paper theorem for finite clocks only. Its growing-time form is OPEN, as are R1–R3.
  - The three physics reductions above are paper derivations. None is kernel-checked, and none
    changes a predicted value.
- **Open:** the locking strengths, which set the W and Z masses, the weak strength, α's corrections,
  and the quark mass inside hadrons.
