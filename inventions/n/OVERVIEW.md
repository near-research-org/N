# FTN

One repository for N and its mathematics, physics and economics benchmarks.

For a fresh checkout, follow [the setup and verification commands](#fresh-checkout).

## Fresh checkout

Start from `main` in `near-research-org/N`. [NOTATION.md](NOTATION.md) specifies the current N language. [n.py](bin/n.py) runs its Bend frontend and symbolic backend. `nix run .#check` ([inventions/checker/check.py](../checker/check.py)) runs the retained N3D benchmarks, and `nix run .#test` runs the pytest suite.

### Run the canonical examples on Linux

Install Nix with flakes enabled. The root flake supplies the pinned Bend 2.0.29 release, clang, and Python with SymPy. From the repository root:

```sh
nix develop
"$FTN_BEND" inventions/n/bend/main.bend --check-only
python3 inventions/n/bin/n.py examples
```

The examples command checks 32 documented scopes. For the physics comparison, run `python3 experiments/physics/canonical/run.py`. The [recorded comparison](../checker/benchmarks/canonical-physics-2026-11-17.json) includes the previous results and input provenance.

### Check the meson proof

The root flake supplies elan and generates the pinned Lean and Lake configuration. Run these commands from the root.

```sh
nix develop
(cd inventions/n/lean && lake exe cache get)
(cd inventions/n/lean && lake env lean ../../physics/spin-force/MesonCentroid.lean)
```

[MesonCentroid.lean](../../experiments/physics/spin-force/MesonCentroid.lean) contains both structures generated from [meson.n](../../experiments/physics/spin-force/meson.n), proofs of the spin-weighted identity, and exact arithmetic on the eight catalogue masses.

### Earlier experimental work

- [Spin-force clocks](https://github.com/near-research-org/FTN/tree/9582406a6336bdb783c741571a3ca52b25e9e51f) includes the experimental changes to the older kernel. Use that revision to reproduce the clock experiment.
- [RH search](https://github.com/near-research-org/FTN/tree/25fc847c83c4283574ebee270a5248cfa6fd7031) preserves the exact working revision for [the search frontier](../../experiments/math/rh-search/FRONTIER.md).
- [Continuous projection](https://github.com/near-research-org/FTN/tree/177b3b3da0999c66b5d149a98e9fe8496ac52150) preserves the working revision for [the projection study](../../experiments/math/direct/continuous-projection/README.md).

Project-local research handoffs, scratch proofs, numerical tables, and previous run records are in the [cloud handoff release](https://github.com/near-research-org/FTN/releases/tag/ftn-cloud-handoff-2026-11-17). Its archive includes a file-by-file checksum manifest.

## Development configuration

Use the [root flake](../../flake.nix) from the repository root:

| Command | Purpose |
| --- | --- |
| `nix develop` | Bend, Python/SymPy, and Lean development |
| `nix run .#configure-lean` | Generate the local Lean and Lake files from the flake |
| `nix develop .#economics` | Economics numerics (SymPy and mpmath) |
| `nix flake check` | Check the N1 modules against the vendored checker |
| `nix run .#check-grh` and `nix run .#check-pvsnp` | Run the native/Lean suites with the project's Lake dependencies available |
| `nix develop .#cosmology` | Enter the locked cosmology Python environment |
| `nix develop .#cosmology-deploy` / `.#cosmology-job` | Enter the cloud tooling / Linux job shell |
| `nix build .#cosmology-json` or `.#cosmology-spot-json` | Render Terraform JSON without deploying |

The default development shell generates the ignored Lean and Lake files in the
checkout. Use `nix run .#configure-lean -- --refresh` to replace local copies
after changing the pins. GitHub reads its workflows from `.github/workflows/`.
Nix and uv read their dependency locks, and `inventions/legacy-checker/` preserves historical
snapshots.

## Canonical working version

**Start with [N's canonical syntax](NOTATION.md)** or its
[one-page guide](GIST.md). On 2026-11-16 Pedro made the newer notation
developed with his mathematics collaborator the current working version:
`ε`, `↑` / `↓`, `≅`, and no explicit zero-turn token. The latest correction
uses `τ` for one full turn and spells out repeated terms instead of using
numeric multipliers. Statements come first, with their ordinary-math
translations, including radian conversions, directly underneath.

Scopes can now constrain both amounts and bases. Subdivisions are defined
through composition relative to `τ`. The [worked examples](EXAMPLES.md)
run from arithmetic through partial differential equations, with each N
statement followed by its stated ordinary-math interpretation.

For how we choose formal libraries to seed and constructions to translate
as a proof needs them, see [Bootstrapping N’s proof library](PROOF-LIBRARY.md).

The earlier time-based N3D / 3D + Time version is set aside. Its specification
is preserved in the [notation archive](NOTATION-HISTORY.md).
`FTN.n`, the historical Bend kernel modules, and generated `FTN.lean` retain
that implementation behind explicit legacy commands. The suite and research
status below describe this retained work. Preserved AI research also describes
earlier implementations. N1 and the former standalone N checkout are retired.

## Compile canonical N

The [compiler guide](canonical/README.md) describes the Bend UTF-8
frontend, module vocabularies, scoped mathematics, and proof replay.
Run the native CLI from the checkout with Bend 2 and a C compiler available.
Commands that check proofs use the repository's pinned Lean and Mathlib.

```sh
inventions/n/bin/n compile example.n
inventions/n/bin/n chat example.n
inventions/n/bin/n solve example.n --input x
inventions/n/bin/n examples
inventions/n/bin/n search Goal.n -o Proof.lean
```

The examples command verifies the documented N scopes against their stated
ordinary-math interpretations. Search and Lean emission check proof
certificates with Lean.


## Build and bootstrap native N

The native [N command](../program/README.md#the-n-command) opens a session
for inspecting, editing, and building binary `.n` objects. The foundation objects are stored in
[`inventions/program/programs/`](../program/programs).

```sh
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n -o /tmp/n-compiler
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n --compiler /tmp/n-compiler -o /tmp/n-next
```

The compiler is written in N's program AST. The initial build interprets that
source with a small Python seed. The next build uses the native compiler itself.
Both emit C for the host toolchain. The [bootstrap guide](../program/README.md)
covers [native targets](../program/README.md#native-targets) and the
[N project build](../program/README.md#project-builds) for Apple, web, and
AWS worker outputs.
See also the [native mathematical target](canonical/README.md#build-a-native-executable).

## Build and bootstrap native N

The native [N command](../program/README.md#the-n-command) opens a session
for inspecting, editing, and building binary `.n` objects. The foundation objects are stored in
[`inventions/program/programs/`](../program/programs).

```sh
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n -o /tmp/n-compiler
python3 inventions/n/bin/n.py program inventions/program/programs/compiler.n --compiler /tmp/n-compiler -o /tmp/n-next
```

The compiler is written in N's program AST. The initial build interprets that
source with a small Python seed. The next build uses the native compiler itself.
Both emit C for the host toolchain. The [bootstrap guide](../program/README.md)
covers [native targets](../program/README.md#native-targets) and the
[N project build](../program/README.md#project-builds) for Apple, web, and
AWS worker outputs.
See also the [native mathematical target](canonical/README.md#build-a-native-executable).

## Run the suite

```sh
nix run .#check
```

This checks the retained Lean foundation, proved diagnostic lemmas, independent
mathematical targets, and the strict full-system observation gate. It writes
`.build/report.json`, raw Lean errors, and `.build/observations/`.
It does not validate the new canonical syntax.
The run also compiles `experiments/math/Progress` and the actual model calculations under
`experiments/physics/Lean` and `experiments/economics/Lean`, recording their distinct proof scopes in
`.build/derivations.json`. All eight economics data checks execute in Lean.
Live Lean calculations also fit the original hadron spectrum and nuclear
binding models, execute both cosmology calculations over the selected Pantheon+
observations, and run the ordinary proof-checker fragment used by the economics
models. Reports separate exact proofs, numerical evaluations and supplied
physical inputs; none of these fits is labelled a prediction derived from FTN.

After a full run, `python3 inventions/checker/benchmarks/export_report.py .build/report` exports
a searchable HTML report and a self-contained JSON report. The committed
`inventions/checker/benchmarks/latest-summary.json` records the last validated full run.

Exit **0** means all selected checks succeeded, **1** means an open proof,
statement or interpretation, and **2** means an infrastructure/build error.
An open target never retains a usable compiled proof. The gate rejects admitted
proofs and target dependencies on nonstandard axioms. Standard Lean/Mathlib
axioms (`propext`, `Classical.choice`, `Quot.sound`) are reported explicitly.

A first run needs the Lean and Mathlib versions pinned in the root flake.
Run `nix develop` and `cd inventions/n/lean && lake exe cache get`, or configure Lake and point the
checker at an existing built Mathlib:

```sh
nix run .#configure-lean
nix run .#check -- --mathlib /path/to/built/mathlib
```

The Hodge statement has a substantial library of mathematical prerequisites.
Its first build takes longer; subsequent runs check source/dependency hashes
before reusing compiled prerequisites. The main targets and FTN are recompiled.

Useful selections:

```sh
nix run .#check -- --only grh
nix run .#check -- --only millennium
nix run .#check -- --only number-theory
nix run .#check -- --only diagnostics
nix run .#check -- --only derivations
nix run .#check -- --foundation-only
nix run .#check -- --math-only
python3 -m unittest discover -s tests -v
```

## Mathematical targets

The registry is `inventions/checker/benchmarks/math.json`. Targets do not assume one another.
Proved reductions are allowed; an unproved conjecture is never a premise for a
passing benchmark. Quantification over admissible input data is part of the
problem, not a supplied solution.
Each has its own proof attempt; this is not a claim of logical independence.

| Family | Selected target | What FTN currently contributes |
| --- | --- | --- |
| Riemann | **Dirichlet GRH**, with ordinary RH retained as a separate diagnostic | Exact Möbius reading; complete analytic and reflection bridge from character-weighted signed-correlation bounds to GRH |
| P versus NP | P ≠ NP | Verified SAT machine and bounded-tableau components; the lower bound and FTN machine-state interpretation remain open |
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
reduction now constructs a concrete SAT formula for each original NP input,
with compiler soundness and completeness, fresh intermediate assignments,
and both directions of the accepting-tableau equivalence proved. The exact
remaining obligation is a uniform polynomial-time TM2 program that produces
this serialized formula. Polynomial output size alone does not discharge
that running-time obligation. The variable-encoding component now has an
actual finite-alphabet machine with a proved `4n + 10` transition bound,
including output reversal and cleanup; the complete generator is still open.
P ≠ NP remains open independently. Its proof
now uses the checked SAT verifier to obtain a concrete hypothetical
polynomial-time SAT decider from equality of the classes. The unresolved goal
is a lower bound against that machine, with finite alphabets and runtime
explicit.

BSD now has proved uniqueness, nonvanishing at four and finite analytic order
for its requested continuation. Existence and rank equality remain open.
Navier–Stokes has the periodic kinetic-energy identity and the actual local
gradient-energy balance, including nonlinear stretching and full Hessian
dissipation. A specified bound `K(t)` on compressive strain yields
`Y(t) ≤ Y(a) exp(2 ∫ₐᵗ K(s) ds)` for gradient energy. Integration and differentiation
are proved for already-smooth solutions; a uniform rate bound up to a possible
terminal time and solution continuation remain open. Explicit admissible fields
with bounded kinetic energy and
arbitrarily large gradients show why an energy-only estimate across data
cannot supply the remaining regularity bound; this is not a blow-up example.

For Navier–Stokes the runner does not accept “smooth existence or breakdown”:
that aggregate can be proved by classical case analysis without resolving which
alternative holds. A proof of an actual unforced breakdown would need its own
explicit counterexample and target; no such result is claimed here.

`inventions/checker/benchmarks/upstream-sources.json` pins statement provenance and adaptations.
The Hodge dependency has its own source manifest under `inventions/checker/third_party/hodge/`.
Upstream statements remain subject to mathematical review; successful type
checking alone does not establish fidelity to an informal problem.

## What the diagnostic proofs say

`experiments/math/Diagnostics/FeedbackLedger.lean` proves the exact identity

\[
F_N^2=\sum_{n=1}^{N}s_n^2+2\sum_{n=1}^{N}F_{n-1}s_n.
\]

The diagonal is at most N. The missing cancellation is in the signed second
sum. The integrated, audited prime-number-theorem proof now gives
`tickForce(n) = o(n)` and signed feedback `= o(n²)`. This now also holds for
each fixed Dirichlet-character-weighted force and its signed correlation,
without an averaging or independence assumption; no uniform-in-modulus claim
is made. A direct dyadic identity
also gives `|tickForce(n)| ≤ floor(n/4)+1`. Neither result supplies the
`O(n^(1/2+ε))` bound required for RH. The one-step signed term can be positive,
already at tick five.
The original RH and GRH proof attempts discharge all exponents `ε ≥ 1/2`;
their remaining goals explicitly restrict `ε` to `0 < ε < 1/2` and positive
horizons. These are unresolved steps inside the original proofs.
A separate proof shows that coherent unit increments satisfy the same
algebraic ledger while accumulating linearly. The ledger alone is therefore
not the required cancellation theorem.

The actual harmonic sums `Σ tickSpin(k)/k` are also proved bounded by one
and convergent to zero.

Here “feedback” names a correlation term. In `Isomorphism.next`, the next spin
is fixed by the tick and births; the previous force is used to accumulate the
next force, not to choose the next spin. This is the concrete part of the rule
to inspect when looking for a physical interaction interpretation.
`IsomorphismPhaseBlindness` now proves this across different characters:
equal-length reachable histories have identical time/spin/force lists and
next arithmetic updates, even when their stored phases differ. This identifies
an unused feedback channel in the current constructor. It does not apply to
character-weighted sums or other observables that explicitly read the phase.

`experiments/math/Diagnostics/StructuralDiagnostics.lean` proves that all spin coordinates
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

The full run validates the physics catalogue, freshly scores the current
FTN prediction set, and separately re-scores the frozen prior model.
It also executes the Lean replacement of all **8 economics data checks (16 rows)**.
The port matches all 64 original numerical statistics and all 16 verdicts,
including five model mismatches; provenance is in `experiments/economics/Lean/data-migration.json`.
The strict gate still has no accepted FTN-derived physical or economic
predictions. Its status is **missing interpretation**. Specific failures of
the old model are recorded separately and are not refutations of FTN.

The **117 prior ToE exploratory rows** are preserved as a historical snapshot.
They overlap the catalogue and include qualitative/model-internal claims; they
are not added to its count or presented as a new simulation. The old ToE
numerical simulation is not run by the strict gate. Its entry point remains
`experiments/physics/ToE/src/suite/run.py` and requires Python 3.12, NumPy and SciPy.

`inventions/checker/benchmarks/empirical-contract.json` records the missing measurement structures.
A numeric match in an older model, a fitted constant, or a JSON label cannot
substitute for a derivation. The report includes older model comparisons only
as context. The current empty prediction mapping is explicit in
`inventions/checker/benchmarks/observations.py`; adding a real predictor requires implementing and
auditing its Lean derivation and evaluator, not changing a status label.

The existing physics calculations are being migrated, rather than treated as
absent. `experiments/physics/Lean/manifest.json` identifies proved model calculations,
executable replays, direct FTN readings and exact missing premises. These include
moving-clock kinematics, the shared-frame CHSH model, magnetic factors and
radiation coefficients. The full numerical suite is not yet completely ported.
`inventions/checker/benchmarks/physics-provenance.json` traces all 117 prior rows and 52 numerical
jobs. It identifies supplied randomness, fitted readouts, measurement resets
and interaction laws separately. Lean proves that literal FTN clock phases
cannot satisfy the old nonzero-coupling locking equation; this leaves a different
physical reading or an explicitly reviewed theory change to investigate.

`experiments/physics/Lean/particle-fit-manifest.json` extends the checked radial operator
with fresh heavy-pair, heavy-light, rotating-light and baryon fits and all
78 original spectrum outputs. The equations, training choices and bounds are
retained; the alternative optimizer reports its stopping diagnostics, including
`converged=false` for the rotating fits. Exact proofs show that the old
reading identifies proton with neutron and rho with omega, so fitting cannot
recover those splittings. The mass scale, Hamiltonian and spin labels remain
supplied. The separate size-dependent fit in `hadrons.py` is still unported.

`experiments/physics/Lean/particle-algebra-manifest.json` replaces sampled algebra checks
with exact norm, cross-product, colour-twist and fermion-operator proofs.
FTN clock composition permits every slot count; triality alone does not choose
the antisymmetric colour representation. Within the old weak-decay model and
its supplied channels/coupling, the recorded W interval selects three colours.
Selecting that physical representation from `Isomorphism` remains the gap.

`experiments/physics/Lean/nuclear-fit-manifest.json` records the original liquid-drop fit,
its holdouts and explicitly excluded light-nucleus extrapolations. Exact
normal-equation theorems accompany the numerical fit; the binding law and
coefficients are not derived from FTN.

`experiments/physics/Lean/cosmology-manifest.json` and
`experiments/physics/Lean/cosmology-background-manifest.json` cover the original coasting
calculation and the full matter/radiation/vacuum background integration.
The supplied total-matter-plus-constant-vacuum case fits the recorded global
targets much better than visible matter alone. The old coasting CMB and
light-element disagreements remain. Exact proofs distinguish conserved energy
from the separately selected zero-energy/flatness condition, and show that an
age-varying vacuum term injects energy. A logarithmic reading of FTN clocks
gives inverse-age frequency, but physical time, cosmic contents and the
expansion law still require derivation. Numerical parity checks do not certify
integration or optimization error bounds.

`experiments/physics/Lean/gravity-observation-manifest.json` executes the preserved
strong-field clock/shadow and scalar orbital-decay comparisons. Exact proofs
identify two gaps in the old arguments: matching weak-field coefficients
does not select the full strong-field law, and a static force factor does not
select the finite-frequency radiation response. The conditional optical
capture minimum is proved exactly. Physical parameters, timing calibrations
and the interaction law remain inputs; no new evolution simulation is added.

`experiments/economics/Lean/market-dynamics-manifest.json` connects every old unary tick
index to an allowed FTN history, then shows why that index alone is not a cost
model. Bank contents change actual rule-inspection work. The original market
also globally blocks a target after a budget-censored timeout, even when
another trader can afford it. A separately proved retry-policy correction is
a model diagnostic; no N1 policy or FTN inference rule has been changed.

`experiments/economics/Lean/market-operational-manifest.json` adds an executable ordinary
first-order checker, accepted-proof soundness and conservative reuse of checked
receipts. Exact selected source-operation counts agree with the original
kernel; receipt reuse reduces the demonstrated count from seven to one.
FTN supplies a history of that work length. Recovering and evolving the proof
machine's state from FTN itself remains open, as do the full kernel/scheduler
and interpretations of hardware time, prices and economic observations.

## Layout and preservation

```text
inventions/n/NOTATION.md         canonical working syntax
inventions/n/GIST.md             one-page guide to that syntax
inventions/n/EXAMPLES.md         arithmetic-through-PDE acceptance examples
inventions/n/NOTATION-HISTORY.md archived notation and time-based model
inventions/n/bend/Canonical.bend      canonical UTF-8 parser and JSON IR emitter
inventions/n/canonical/              explicit mathematical translation and checks
n                           native Bend command line
n.py                        compatibility and research tools
FTN.lean                    retained implementation's proof model
experiments/math/                       targets, proved bridges and diagnostics
inventions/checker/benchmarks/                 registry, provenance and observation gate
inventions/checker/third_party/hodge/          pinned mathematical prerequisites for Hodge
experiments/physics/{ToE,SM,GR,Cosmology,scorer}/
experiments/economics/{FTE,GE,GameTheory,AssetPricing,SocialChoice}/
inventions/legacy-checker/                     previous implementations and tooling
history/                    preservation and archive records
```

All twelve superseded science repositories are archived. Their complete local
working states and unpushed commits were preserved on snapshot branches before
archiving. `history/archived-repositories.json` records the verified result;
`history/consolidation-sources.json` identifies every imported source file.
On 2026-11-15, Pedro requested cleanup of the Near folder. The twelve retired
local checkouts were moved intact to `~/.Trash/Near-retired-20261116-014223/`.
Its `relocation.json` records the original paths, commits and local changes.
The active checkouts in Near are FTN and hypertui.
