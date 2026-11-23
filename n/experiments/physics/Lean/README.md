# Lean progress on the existing physics suite

These modules port calculations already present in `n/experiments/physics/ToE`, connect the
old clocks to `FTN.lean`, and test the premises that those calculations need.
They do not replace unported numerical simulations with empty prediction sets.
The full numerical suite is not yet ported. `manifest.json` records exactly
which calculation and observation each module covers.

The proved model calculations include the moving-clock derivation and the old
muon comparison, the circular magnetic-factor table and its exact residuals,
the radiation angular integral, and the shared-frame probability calculation.
The latter now gives correlation `-cos(a-b)`, marginal zero and score `2√2`
exactly, instead of estimating them by Monte Carlo. `Replay.lean` executes
exact-rational values in Lean for the finite numeric calculations.

These are conditional model calculations: their field law, coupling, initial
probabilities, measured parameters or measurement reset have not silently
become FTN axioms. The mathematical hypotheses are visible in theorem types
or the explicit model definitions. Every imported theorem is audited for
nonstandard axioms.

## Concrete progress and obstructions

- **Old clocks connect to current FTN.** `Existing/Time.lean` proves equality of
  the modular home events and births with FTN's circular home events and
  executable births. This is an actual interpretation bridge.
- **Unit composition is exact.** `Existing/Space.lean` proves unit-quaternion
  product norm preservation. The raw stored arithmetic spin cannot itself be
  that unit turn at every tick: its value at tick four is zero.
- **Moving-clock calculation is valid under its stated premise.**
  `Kinematics.lean` proves that constant total speed at every circle phase
  forces perpendicular drift and gives the square-root time-dilation factor.
  It also supplies a counterexample to inferring this total-speed premise
  merely from a constant circular speed.
- **The old coupling law is a substantive additional dynamical statement.**
  `PhaseLocking.lean` proves that the literal angular phases of already-born
  FTN clocks two and three retain fixed detuning. For nonzero coupling they
  cannot obey the Adler ODE used by the old locking calculation. A different
  derived physical-phase reading could avoid this obstruction; none is assumed.
- **A concrete spin readout can be written.** `ClockReadout.lean` constructs
  `(1 + Re(ball 1 t))/2` and proves that it equals `cos(πt)^2`. But another
  readout has the same normalization, reference endpoints, period and
  half-turn complement law while giving different values. Those constraints
  do not select the measurement-frequency rule. This does not port the
  different, fitted prime-stick experiment in `all_primes.py`.
  `ClockReadoutStrong.lean` strengthens the example: a convex blend has
  the same **least positive period one**, so the ambiguity does not depend
  on allowing a readout with a shorter fundamental period.
- **The magnetic-factor calculation does not select its potential.**
  `ModelCalculations.lean` proves that every `g > 1` can be fitted by a positive
  potential exponent in the old family. The choice of that exponent matters.
- **The handedness result was enforced at the boundary.** `Handedness.lean`
  proves that for `q > 1`, every admissible random draw stream stays entirely
  in the first hand, because `hand.py` explicitly sets the opposite-hand
  creation probability to zero. The `q = 1` control changes that boundary rule.
- **The square-root scaling needs cross-correlation control.**
  `CompositionStatistics.lean` proves the exact vector and ensemble square
  identities. Equal step lengths plus zero aggregate cross correlation give
  mean square `n ε²`; aligned directions give `n² ε²`. The old script samples
  random axes and sums linearized rotation vectors; it does not derive this
  cancellation for FTN or prove a long-product approximation. Its reported
  mean norm also differs from RMS norm.
- **The CHSH result requires the stated probability/reset law.**
  `SharedFrame.lean` proves the old result exactly. It also proves that zero
  marginal at every setting requires the fair first-outcome weight `1/2` in
  that model. Neither fairness nor the measurement-triggered reset has been
  inferred from the FTN isomorphism.

These findings identify specific candidate readings that fail and specific
premises that still need derivation. They do not prove that every possible
physical interpretation of FTN fails, or that an arbitrary new force term
would preserve its arithmetic interpretation.

## Candidate measurement law for review — not adopted

`MeasurementMixtures.lean` supplies a concrete conditional proposal. A
preparation has a coordinate in the closed complex unit disk. Randomly choosing
between two preparations with weights `w` and `1-w` is proposed to be encoded
by their convex combination. A readout preserving these preparation mixtures,
unchanged by reflection across the measured axis, and normalized to outcomes
one and zero at the two opposite endpoints is uniquely `(1 + Re z)/2`. On the
FTN clock this gives the existing cos-squared formula.

The competing readout from `ClockReadoutStrong` extends to the disk as
`(1 + (Re z)^3)/2`; it fails this mixture condition at the two endpoints with
weight `3/4`. The theorem therefore supplies a precise additional constraint
that eliminates that ambiguity.

No change to FTN has been made. In particular, the coordinate representation
of physical preparation mixtures is a proposed interpretation law, not an
identity inferred from the current isomorphism. This proposal also does not
supply the coupled force dynamics, the fair first measurement, or the
measurement-triggered reset used in the older CHSH script. Those remain
separate obligations.
