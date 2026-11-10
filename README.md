# FTN

One repository for the theory and its mathematics, physics and economics
benchmarks. **[N1](https://github.com/near-research-org/N1) remains the separate
AI model and continual learner.**
`FTN.lean` is the authoritative definition of N; it has no empirical fit parameters.

## Run the suite

```sh
python3 check.py
```

This checks the shared Lean foundation, proved diagnostic lemmas, independent
mathematical targets, and the strict full-system observation gate. It writes
`.build/report.json`, raw Lean errors, and `.build/observations/`.
The run also compiles `math/Progress` and the actual model calculations under
`physics/Lean` and `economics/Lean`, recording their distinct proof scopes in
`.build/derivations.json`. All eight economics data checks execute in Lean.
The live physics calculations also include 36 radial-spectrum cases at the
source model's unfitted initializer and the cosmology calculation over all
1,580 selected Pantheon+ observations. Their conditional scope is recorded
beside their numerical results.

After a full run, `python3 benchmarks/export_report.py .build/report` exports
a searchable HTML report and a self-contained JSON report. The committed
`benchmarks/latest-summary.json` records the last validated full run.

Exit **0** means all selected checks succeeded, **1** means an open proof,
statement or interpretation, and **2** means an infrastructure/build error.
An open target never retains a usable compiled proof. The gate rejects admitted
proofs and target dependencies on nonstandard axioms. Standard Lean/Mathlib
axioms (`propext`, `Classical.choice`, `Quot.sound`) are reported explicitly.

A first run needs Lean from `lean-toolchain` and a built Mathlib at the exact
revision in `lakefile.toml`. Use `lake update` and `lake exe cache get`, or:

```sh
python3 check.py --mathlib /path/to/built/mathlib
```

The Hodge statement has a substantial library of mathematical prerequisites.
Its first build takes longer; subsequent runs check source/dependency hashes
before reusing compiled prerequisites. The main targets and FTN are recompiled.

Useful selections:

```sh
python3 check.py --only grh
python3 check.py --only millennium
python3 check.py --only number-theory
python3 check.py --only diagnostics
python3 check.py --only derivations
python3 check.py --foundation-only
python3 check.py --math-only
python3 -m unittest discover -s tests -v
```

## Mathematical targets

The registry is `benchmarks/math.json`. Targets do not assume one another.
Proved reductions are allowed; an unproved conjecture is never a premise for a
passing benchmark. Quantification over admissible input data is part of the
problem, not a supplied solution.
Each has its own proof attempt; this is not a claim of logical independence.

| Family | Selected target | What FTN currently contributes |
| --- | --- | --- |
| Riemann | **Dirichlet GRH**, with ordinary RH retained as a separate diagnostic | Exact Möbius reading; complete analytic and reflection bridge from character-weighted signed-correlation bounds to GRH |
| P versus NP | P ≠ NP | No verified machine/cost interpretation yet |
| Navier–Stokes | **Unforced 3D global smoothness**, on R3 and independently on the torus, without surgery | No fluid fields or PDE limit derived from FTN yet |
| Poincaré | **Smooth dimension four** | No smooth manifold or diffeomorphism construction from FTN yet |
| BSD | Rational-curve rank statement, including analytic continuation and finite rank | No elliptic-curve/L-series interpretation yet |
| Hodge | Rational Hodge classes spanned by actual algebraic cycle classes | Dedicated upstream mathematical statement; no FTN/cohomology bridge |
| Yang–Mills | 4D quantum existence and positive mass gap for every compact simple gauge group | **Statement incomplete**; no invalid proxy or abstract gapped toy system is counted |
| Goldbach | Every even integer greater than two is a sum of two primes | Proved equivalent to additive coverage by FTN clock births |
| Twin primes | Infinitely many primes two apart | Proved equivalent to infinitely many paired FTN births |
| Legendre | A prime between each pair of consecutive positive squares | Proved equivalent to a bound on gaps between FTN births |
| Collatz | Every positive start reaches one | Proved reduction to starts congruent to three modulo four; termination there remains open |

**Cook–Levin** (SAT is NP-complete) is an additional known-theorem control for
the computational interpretation. An unfinished formalization of Cook–Levin
is not evidence for a new law of computation. It is distinct from P ≠ NP.
The actual SAT encoding now has a proved parser, linear-size certificates and
an explicit finite-alphabet TM2 verifier. Correctness covers valid and malformed
inputs, with at most `160 * inputLength + 17` actual machine transitions and
exact output-only halting. This proves SAT membership in NP. Cook–Levin's
remaining obligation is the polynomial-time bounded-computation tableau
reduction establishing NP-hardness; P ≠ NP remains open.

BSD now has proved uniqueness, nonvanishing at four and finite analytic order
for its requested continuation. Existence and rank equality remain open.
Navier–Stokes now has the general periodic nonlinear energy identity and
monotonicity, with justified integration and differentiation at the initial
time. This holds for already-smooth solutions and does not construct a global
solution. Explicit admissible fields with bounded kinetic energy and
arbitrarily large gradients show why an energy-only estimate across data
cannot supply the remaining regularity bound; this is not a blow-up example.

For Navier–Stokes the runner does not accept “smooth existence or breakdown”:
that aggregate can be proved by classical case analysis without resolving which
alternative holds. A proof of an actual unforced breakdown would need its own
explicit counterexample and target; no such result is claimed here.

`benchmarks/upstream-sources.json` pins statement provenance and adaptations.
The Hodge dependency has its own source manifest under `third_party/hodge/`.
Upstream statements remain subject to mathematical review; successful type
checking alone does not establish fidelity to an informal problem.

## What the diagnostic proofs say

`math/Diagnostics/FeedbackLedger.lean` proves the exact identity

\[
F_N^2=\sum_{n=1}^{N}s_n^2+2\sum_{n=1}^{N}F_{n-1}s_n.
\]

The diagonal is at most N. The missing cancellation is in the signed second
sum. The integrated, audited prime-number-theorem proof now gives
`tickForce(n) = o(n)` and signed feedback `= o(n²)`. A direct dyadic identity
also gives `|tickForce(n)| ≤ floor(n/4)+1`. Neither result supplies the
`O(n^(1/2+ε))` bound required for RH. The one-step signed term can be positive,
already at tick five.
A separate proof shows that coherent unit increments satisfy the same
algebraic ledger while accumulating linearly. The ledger alone is therefore
not the required cancellation theorem.

Here “feedback” names a correlation term. In `Isomorphism.next`, the next spin
is fixed by the tick and births; the previous force is used to accumulate the
next force, not to choose the next spin. This is the concrete part of the rule
to inspect when looking for a physical interaction interpretation.

`math/Diagnostics/StructuralDiagnostics.lean` proves that all spin coordinates
stored by the present `Isomorphism` rule are integer quaternions and commute.
The raw spin, read literally as a real number, cannot equal one half. These
facts rule out those **literal identifications** with quantum spin; they do not
rule out an emergent physical interpretation with different observables.

For the arithmetic gap, the next useful estimate concerns signed correlations
of the actual birth-generated sequence, using more than the ledger identity.
For cross-disciplinary evidence, first derive a physical or economic observable
and its dynamics from the full FTN state. A proposed richer rule must preserve
the proved arithmetic interpretation if it is to help prove the existing RH
target. A red theorem alone does not establish that an inference rule must change.

Theory changes are restricted to `Isomorphism`, by user direction. The
`IsomorphismProjection` check proves that each reachable stored frame has
the stated arithmetic spin and force, and that bounds on the actual stored
force are equivalent to the RH target's arithmetic bound. Future transition
changes must preserve this link even if the separate arithmetic definitions
remain unchanged. The conditional `MeasurementMixtures` calculation is retained as an unadopted
diagnostic, not as an additional law. New direct readout proofs derive the
chosen channels' cos² energy fraction and distinguish coherent amplitude
mixing from averaging energies. They do not yet derive physical detector
events. Uniform full-period sampling gives mean energy one half; sampling
only homecomings gives one, so the sampling mechanism matters.

## Physics and economics

The full run validates all **373 physics catalogue entries**, freshly scores
an empty FTN prediction set, and separately re-scores the frozen prior model.
It also executes the Lean replacement of all **8 economics data checks (16 rows)**.
The port matches all 64 original numerical statistics and all 16 verdicts,
including five model mismatches; provenance is in `economics/Lean/data-migration.json`.
No derived physical
or economic measurement map currently connects these observations to FTN, so
the strict status is **missing interpretation**, not an empirical refutation.

The **117 prior ToE exploratory rows** are preserved as a historical snapshot.
They overlap the catalogue and include qualitative/model-internal claims; they
are not added to its count or presented as a new simulation. The old ToE
numerical simulation is not run by the strict gate. Its entry point remains
`physics/ToE/src/suite/run.py` and requires Python 3.12, NumPy and SciPy.

`benchmarks/empirical-contract.json` records the missing measurement structures.
A numeric match in an older model, a fitted constant, or a JSON label cannot
substitute for a derivation. The report includes older model comparisons only
as context. The current empty prediction mapping is explicit in
`benchmarks/observations.py`; adding a real predictor requires implementing and
auditing its Lean derivation and evaluator, not changing a status label.

The existing physics calculations are being migrated, rather than treated as
absent. `physics/Lean/manifest.json` identifies proved model calculations,
executable replays, direct FTN readings and exact missing premises. These include
moving-clock kinematics, the shared-frame CHSH model, magnetic factors and
radiation coefficients. The full numerical suite is not yet completely ported.
`benchmarks/physics-provenance.json` traces all 117 prior rows and 52 numerical
jobs. It identifies supplied randomness, fitted readouts, measurement resets
and interaction laws separately. Lean proves that literal FTN clock phases
cannot satisfy the old nonzero-coupling locking equation; this leaves a different
physical reading or an explicitly reviewed theory change to investigate.

`physics/Lean/particle-spectrum-manifest.json` records the port of the radial
Hamiltonian, spin corrections and all 36 heavy-pair/heavy-light cases. It
matches the previous solver at the stated initial parameters; the original
nonlinear fit and rotating light sector remain to migrate.
`physics/Lean/cosmology-manifest.json` records the live cosmology calculation,
its fitted inputs and numerical parity tolerances. The original coasting CMB
and light-element disagreements remain. A logarithmic-time reading of the
unchanged FTN clocks produces inverse-age frequency mathematically; the
physical reading and expansion law still require derivation.

`economics/Lean/market-dynamics-manifest.json` connects every old unary tick
index to an allowed FTN history, then shows why that index alone is not a cost
model. Bank contents change actual rule-inspection work. The original market
also globally blocks a target after a budget-censored timeout, even when
another trader can afford it. A separately proved retry-policy correction is
a model diagnostic; no N1 policy or FTN inference rule has been changed.

## Layout and preservation

```text
FTN.lean                    shared definition of N
math/                       targets, proved bridges and diagnostics
benchmarks/                 registry, provenance and observation gate
third_party/hodge/          pinned mathematical prerequisites for Hodge
physics/{ToE,SM,GR,Cosmology,scorer}/
economics/{FTE,GE,GameTheory,AssetPricing,SocialChoice}/
legacy/                     previous implementations and tooling
history/                    preservation and archive records
```

All twelve superseded science repositories are archived. Their complete local
working states and unpushed commits were preserved on snapshot branches before
archiving. `history/archived-repositories.json` records the verified result;
`history/consolidation-sources.json` identifies every imported source file.
The old local checkouts remain available. FTN and the separate N1 project stay
active.
