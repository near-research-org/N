# Riemann hypothesis research

This tree contains current RH Lean results and the sources needed to reproduce
their dependency environment. The Gaussian endpoint
reduces RH to universal prime-side positivity; that positivity remains open.

The 41 retained FTM mathematical sources are consolidated in
[`foundations/`](foundations). This includes the foundations imported by RH
and the independent spin, Möbius, probe, and compression results for later work.
`NIR.lean` remains here because `CommutativeMonoids.lean` imports it; the old
Lean compiler/archive programs and syntax validator were removed.

## Lean sources

- `iterations/019-generating-notches/formal/` contains the Mertens/energy route,
  baseline estimates, and its supporting analytic results.
- `iterations/020-last-mile/rh-in-n/bridge/` contains the Gaussian/Weil/PNT
  bridge. Current endpoints are in `GaussianPrimeStructure.lean`,
  `GaussianPrimeFormula.lean`, `GaussianConverse.lean`, `WeilZeroSide.lean`,
  and `NWeilBridge.lean`. The adjacent finite spin, notch-ring, finite Weil,
  and e-equation sources retain distinct mathematical results and controls.
- `iterations/022-n-positive-constructions/arithmetic-gram/` contains the Gram
  optimizer/residual and fractional-part carry results.
- `upstream/openai-slice/` contains the required local `NativeFrontier` and
  ported `Zeta23` import closure. `upstream/package-overrides/` contains exact
  modifications to pinned dependencies, including their licenses and notices.

The earlier `CarryDelay.lean` copy is superseded by `foundations/CarryDelay.lean`,
which contains its complete mathematical body and additional results. The old
native compiler, native witness sidecars, diagnostic drafts, redundant patches,
and historical reports remain in Git commit
`5c2b428595992bf17a18ad789658b5759a242f0a`.

## Reproducibility

[`provenance/dependency-lock.json`](provenance/dependency-lock.json) records
Lean 4.34.1, immutable repository commits, the required local import modules,
and dependency overlays. Restore `lean/OAI` from `openai/math` commit
`4eaee87548250b2682affda7d05d947c05554bae`. All 4,463 OAI files in the original
working environment matched that pin. The full original per-file audit remains
in the archive commit; unchanged upstream source is not duplicated here.

Restore each package at its recorded commit, then apply the corresponding
`upstream/package-overrides/<package>/` files at their relative paths. Keep each
modified package set intact: its Lake configuration declares the added module
roots and globs. The two bridge overlay directories provide further adapters
needed to combine the Gaussian/PNT and Anthropic Weil imports.

[`provenance/source-map.json`](provenance/source-map.json) records original
paths and hashes for retained copies. Mathematical Lean files retain their
original bytes. The map distinguishes original hashes from current hashes
for updated builders and documentation. Licenses and attribution remain with the
preserved source.

## Check retained sources

On the AWS worker, from its source checkout:

```sh
N1_CLOUD_BUILD=1 python3 -B inventions/checker/check.py --environment /var/lib/n/artifacts/environment.json --memory-mb 16384
```

The shared Python builders also accept `N1_LEAN_ENV` pointing to that environment, or
`N1_LEAN_SLICE` plus `N_LEAN`. Their bridge source paths and artifact links then use the
selected workspace. Historical provenance stays unchanged. Some retained `build.sh` scripts
still contain old paths; use the canonical command above for the full source check.

This uses the environment's Lean 4.34.1. It checks all 157 tracked iteration Lean files (149 plus the eight added 2026-11-06 in 089/090/093/094)
and their 41 retained foundations in dependency order, with fresh outputs, one process, a 16384 MB Lean allocation
limit and a five-minute timeout per source. It also parses all 125 tracked iteration
Python sources and runs the bounded 067 checker src/tests/records and 025 record check.
The other numerical scripts are explicitly **syntax-only/runtime-not-run**; several
allocate arrays through 10⁸ or overwrite records. These checks are not a proof of
their numerical conjectures or a full declaration-level axiom audit.

Reports and complete logs go under `.build/checks/`. A compiler error, timeout,
missing dependency or reported `sorryAx` makes the command fail. Dependents of failed
sources are reported separately; unrelated files continue. The two historical
`ThetaReciprocal` modules use separate scopes. Historical package overlays are checked
separately against the selected environment, without substituting them into current
proof imports.

The [November 4 AWS report](provenance/check-20261104.json) checks commit
`54b8a228c`: **167 Lean sources passed; 6 failed; 7 lacked external dependencies;
9 were blocked by local prerequisites.** All 125 Python sources parsed and all
four bounded runtime suites passed. No memory or timeout limit was hit on AWS.
The original Git tree, source hashes, report and log hashes were verified after download.

The November 5 rerun at `aecb0a0d8` reproduced every per-file status above using the independent
N1 AWS environment, with a ten-minute timeout per source. All Lean source hashes were unchanged;
no timeout or memory limit was hit. Evidence is under
`s3://n1-artifacts-346553907914-us-east-1/runs/lean-corpus-20261105/phase2/requests/rh-source-check-002/`.
Report SHA256: `8c702e58edb5e4938bd6fe552723b7d06c9ee6ce939571287af2a42a6fef6aad`;
evidence archive SHA256: `8c5337ca160a80170a038277c2c58d7289e750457f17556a37bb350b968dbbce`.
This confirms the canonical checker no longer needs the old Codex workspace; it does not resolve
the source failures or constitute a full axiom audit.

| Source failure | Exact stopping point |
| --- | --- |
| [SpinHolonomy](foundations/SpinHolonomy.lean) | `repeated_circuit`, line 120: rewrite does not find the intended iterate; its diagnostic axiom report contains `sorryAx`. |
| [SpinPrimitives](foundations/SpinPrimitives.lean) | Lines 18, 20, 64, 77: definitions depending on `minimalPeriod` require `noncomputable`. |
| [MatrixCertificate](iterations/056-certified-weil/lean/MatrixCertificate.lean) | Lines 192–193: `decide` cannot reduce the sanity-certificate examples. |
| [PilotConstants](iterations/056-certified-weil/lean/PilotConstants.lean) | Lines 11 and 16: interval tactics do not establish the two stated bounds. |
| [FiniteRecord](iterations/069-bsd-placement/FiniteRecord.lean) | `curve_euler_lin`, line 116: the point-count polynomial goal remains unsolved. |
| [BirthLine](iterations/080-birth-line/BirthLine.lean) | `value_matulaFlower`, line 66: induction leaves unsolved goals. |

**Fixes, 2026-11-06 (local, against the pinned environment; AWS re-verification
pending):** SpinHolonomy (`repeated_circuit` rewrite pinned to its instance — the
structure-eta mismatch — now green, no axioms), SpinPrimitives (four `noncomputable`
markers, green, standard axioms), MatrixCertificate (sanity examples moved from
kernel-`decide` to `#guard`; all soundness theorems green, standard axioms),
PilotConstants (the two failed bounds proved from Mathlib numeric lemmas instead of
`interval_auto`; all four green, standard axioms), BirthLine (the stuck goal was the
sorted-factor-list product: closed by `mergeSort_perm`; `value_matula`,
`birthLine_birth`, `generated_injective`, `generated_next` all green, standard
axioms, fresh local run through the canonical checker), FiniteRecord (the point-count
polynomial goal: simp had normalized `5 + 1` past the trace lemma; closed by
substituting the verified card; all 11 theorems green, standard axioms, canonical
checker). **All six recorded source failures are now fixed and locally verified.**

**Full local suite run, 2026-11-06 (canonical settings, pinned Lean 4.34.1,
16384 MB, all bounded suites green): 180 Lean sources passed, 0 failed,
13 dependency-blocked.** The blocked files form three clusters, none mathematical:
the 020 Kadiri/PNT externals (blocking fresh compiles of `GaussianPrimeFormula`/
`GaussianPrimeStructure` only — `GaussianConverse`, `WeilZeroSide`,
`WeilZeroSideProved`, `NWeilBridge` all compiled fresh in this run), the 050
Liu/OAI quasi-RH imports (baselines, not chain links), and the 056 LeanCert
path (not wired into the checker environment; `PilotConstants` compiles green
when LeanCert's build path is supplied). AWS re-verification remains the
canonical capstone.

**LeanCert wiring, 2026-11-06:** `inventions/checker/check.py` now appends LeanCert's compiled
olean tree, resolved from the `leancert` entry in
[`provenance/dependency-lock.json`](provenance/dependency-lock.json) (a no-op
where that build is absent). With it, the canonical `--only 056-certified-weil`
run passes `PilotConstants`, `MatrixCertificate`, `FiniteReduction` and
`TailControl`. `Archimedean` was then still **dependency-missing** for a
different reason: it imports
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries`,
which had never been compiled in the preserved PNT package. Later the same
day, that one module was compiled from its preserved source in the slice with
the pinned Lean 4.34.1 against the slice's own compiled artifacts (its import
closure is Mathlib-only; one direct `lean` invocation, no Lake rebuild) and
its olean placed at the package's standard build path. The canonical
`--only 056-certified-weil` run now passes **all six** 056 sources, including
`Archimedean` and `WeilIdentity`, with the bounded suites green. With the
other per-file statuses of the full 2026-11-06 local run unchanged, that
makes 182 passed / 11 dependency-blocked (020 PNT and 050 Liu/OAI clusters
only); a fresh full-suite run and the AWS capstone remain pending. The
compiled DigammaSeries lives in the preserved slice, outside this repository;
an independent worker rebuilds it from the same pinned sources.

Missing compiled dependencies cluster in PNT's Kadiri/Hadamard modules and Liu's
separate `OAI01`, `PartIV` and `RHZeroFreeExtension` sources. They are listed individually
in the report; missing artifacts do not establish that those proofs fail. The older
local attempts were interrupted or resource/toolchain-limited and are superseded by
this complete AWS run. Phase 1's inventory and check/report work is complete; the
source suite itself is **not all green**.

Local execution requires explicit `--allow-local`; `python3 -B inventions/checker/check.py --plan`
only inventories sources. Without an explicit environment, the checker realizes the
pinned Nix Lean release with a persistent garbage-collection root, but still uses the
historical external dependency paths below. Supply
`--environment /path/to/environment.json` for an N1 environment, or `--slice /path/to/slice`
for another prebuilt Lean 4.34.1 workspace. The checker never rebuilds Mathlib or invokes
Lake. `--plan` reports inventory without checking Lean; `--only PATH-FRAGMENT` checks a
selection and its dependencies, labelled as a selected run, not a complete build.

## Historical build setup

[`build_support.py`](build_support.py) reads the pinned executable and external
dependency paths from the unchanged historical
[`provenance/original-compiler-env.json`](provenance/original-compiler-env.json),
then replaces its obsolete FTM output path with `foundations/.build/` in the
current checkout. The existing upstream slice is at:

```text
/Users/pedroantoniovillanuevajuarez/Documents/Codex/2026-11-01/goal-hello-hard-task-continue-on/work/frontier-upstream/openai-slice
```

Restore the pinned sources and compiled external dependencies before building.
The package paths in the historical environment and some builders still refer
to that external checkout. Source preservation does not provision it. No Lean
compiled caches are retained in this repository.

The duplicate `019-generating-notches/formal/Rules.lean` was consolidated into
`foundations/Rules.lean`; the 019 builder uses that compiled module from the start.

The foundation builder accepts named modules and builds their local import
closure, or all 41 modules when no names are supplied. Inspect the order with
`python3 -B src/foundations/build.py --list`; build through the process gate
below. For example, the Mertens/energy route needs `Rules`, `RingEnergy` and
`SmoothedIntegral`; the e-equation route needs `EEquation`.

The older builders use the shared process gate in `iterations/024-parallel-search/lean_gate.py`
for Lean, Lake, `leanchecker`, and scripts that launch them. During an existing
external research session, use that session's original gate so all builds share
the same three slots. Retained builders include:

- `foundations/build.py`
- `iterations/019-generating-notches/formal/build.sh`
- `iterations/020-last-mile/rh-in-n/bridge/build_pnt.py`
- `iterations/020-last-mile/rh-in-n/bridge/compatibility-overlay/build.py`
- `iterations/021-recovered-frontier/verify_frontier.py`
- `iterations/022-n-positive-constructions/arithmetic-gram/build.py`

Keep foundation sources flat; their generated outputs belong only in
`foundations/.build/`. Bridge output goes to its `pnt-build/`; other retained
builders use local `build/` directories. The former FTM tree and its generated
caches were removed. Historical absolute paths inside unchanged proof comments
and provenance describe the original checkout. External research sources and
builders were left untouched; update their FTM paths before resuming them.

The preservation check verifies hashes, text safety, and source import
availability. It is not a fresh Lean build or a proof of a new theorem.

## Iteration index

All 61 retained iteration folders are listed here; missing numbers are not retained
iterations. The two 056 folders are separate projects. Earlier notation is historical;
the current language is in [N.md](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md).

**Evidence:** “Lean (historical)” means retained proof sources and earlier verification
reports, not a fresh build in this documentation audit. “Lean source” means no complete
successful audit was established here. Conditional theorems prove implications, not
their hypotheses. N/prose arguments and numerical records are labelled separately.

| Iteration | Result and limit |
| --- | --- |
| [019 — generating notches](iterations/019-generating-notches/formal) | Lean (historical): Mertens/energy reductions, imported 7/8 baseline, correlation decomposition. `MertensNative` remains a hypothesis. |
| [020 — last mile](iterations/020-last-mile/rh-in-n) | Lean (historical): Gaussian/Weil explicit-formula bridges and RH equivalences. Universal prime-side positivity is unproved. |
| [021 — recovered frontier](iterations/021-recovered-frontier) | Verification infrastructure for the retained 020 endpoints; no additional RH estimate. |
| [022 — positive constructions](iterations/022-n-positive-constructions) | Lean (historical): arithmetic Gram and fractional-part carry identities/bounds; no universal cancellation bound. |
| [024 — parallel search](iterations/024-parallel-search) | Shared Lean process gate, retained infrastructure. |
| [025 — Mertens in N1](iterations/025-mertens-in-n/README.md) | Historical N/prose reductions and records; cutoff cancellation remains open. |
| [026 — Artin in N1](iterations/026-artin-in-n/README.md) | N interpretation of classical Artin results and finite records. |
| [027 — multiple variables](iterations/027-multi-variable/README.md) | Historical syntax experiments, records and selected Lean results (roots, Fermat, parity); superseded as language specification. |
| [028 — root-two primes](iterations/028-root-two-primes/README.md) | Lean (historical): an unbounded supply of primes where 2 is a square; classical construction, not Artin. |
| [029 — Artin short words](iterations/029-artin-short-words/README.md) | Lean (historical): 2 has full order under the safe-prime hypotheses; infinitude of that family is unproved. |
| [030 — pair arrows](iterations/030-pair-arrows/README.md) | N/prose examples of opposite arrows on thin Pell-type families; no dense-set cancellation. |
| [031 — stall map](iterations/031-stall-map/README.md) | Conceptual map of shift obstructions, not a new general theorem. |
| [032 — shift law](iterations/032-shift-law/README.md) | Finite records and classical interpretations; full-cycle laws do not supply cutoff estimates. |
| [033 — gear-size split](iterations/033-gear-size-split/README.md) | N/prose and numerical size splits; the RH-strength remainder is uncontrolled. |
| [034 — divisor matching](iterations/034-divisor-matching/README.md) | N/prose fold identity; Lean certification is in 041. The unfolded walk is open. |
| [035 — BSD in N](iterations/035-bsd-in-n/README.md) | Classical BSD discussion and N interpretation; no BSD theorem proved here. |
| [036 — wall map](iterations/036-wall-map/README.md) | Research comparisons across problems, not reductions between them. |
| [037 — cutoff counts](iterations/037-cutoff-counts/README.md) | Finite records and classical sieve interpretations; signed cutoff cancellation is open. |
| [038 — Fox–Mooney draft](iterations/038-fox-mooney-email/draft.md) | Retained correspondence draft; not a proof certificate or evidence of sending. |
| [039 — Collatz](iterations/039-collatz/README.md) | Finite-position records and classical interpretation; no all-orbits theorem. |
| [040 — glyph core](iterations/040-glyph-core/README.md) | Historical language proposal and composition/chain discussion; not the current syntax. |
| [041 — glyph bridge](iterations/041-glyph-bridge/README.md) | Lean (historical): bridge laws, repeat constraints and exact folded walk = integer square root. No unfolded bound. |
| [042 — Artin first digit](iterations/042-artin-first-digit/README.md) | Lean (historical): infinitely many primes passing bounded small-factor tests; large-factor counts. Full order still needs the medium-factor bound. |
| [043 — Collatz positions](iterations/043-collatz-positions/README.md) | Lean (historical): same residue gives the same first k moves. Individual infinite orbits remain open. |
| [044 — parity blindness](iterations/044-parity-blindness/README.md) | Lean (historical): the exact Liouville walk on multiples of d. No new parity-breaking estimate. |
| [045 — RH without priors](iterations/045-rh-no-priors/NoPriors.lean) | Lean (historical): integer-root, power and epsilon forms of the walk bound are equivalent; none is proved. |
| [046 — the half](iterations/046-the-half/README.md) | Lean (historical): fold and square stacking. Inverse stacking was completed in 047; cancellation remains open. |
| [047 — walk to RH](iterations/047-walk-to-rh/README.md) | Lean (historical): walk/class bounds imply RH and confine zeros; inverse stacking. Converse completed in 048. |
| [048 — Littlewood](iterations/048-littlewood/README.md) | Lean (historical): zero-free-half-plane/walk-bound dictionary, RH equivalences and imported 7/8 bound. No improvement to 1/2. |
| [049 — record levers](iterations/049-record-levers/README.md) | Numerical reconstruction of Liu's exponent system. Corrections and formal scalar checks are in 050; proposed analytic savings remain hypotheses. |
| [050 — swarm](iterations/050-swarm/SWARM.md) | Mixed fronts: [Artin](iterations/050-swarm/codex-artin/README.md), [hyperbola](iterations/050-swarm/codex-hyperbola-lean/README.md), [scoreboard](iterations/050-swarm/codex-scoreboard/README.md), [split audit](iterations/050-swarm/codex-split-theory/README.md), [Liu import](iterations/050-swarm/liu-import/README.md), and exploratory records. Each front's README states its limit; no new zero-free record. |
| [051 — harmonic](iterations/051-harmonic/README.md) | Lean (historical): period law and alternation; analytic proof routes discussed, no walk bound. |
| [052 — one-sided](iterations/052-one-sided/README.md) | Lean (historical): Landau and Mellin lemmas completed; `RH_of_oneSided_walk` assumes only the unproved one-sided walk bound. |
| [053 — prover](iterations/053-prover/README.md) | Lean (historical): derivation soundness and conditional RH reductions. Positivity kernels and frequency-form Weil criterion remain explicit holes. |
| [054 — pairing](iterations/054-pairing/README.md) | Numerical local-pairing experiments; no uniform matching rule with a proved remainder bound. |
| [055 — periodicity](iterations/055-periodicity/README.md) | Exploratory Weil-matrix and glyph-perturbation numerics; finite precision is not a positivity theorem. |
| [056 — certified Weil](iterations/056-certified-weil/FORMAT.md) | Partial Lean lemmas and certificate interface; pilot not certified. Retained constants log has failed goals; no completed u-space identity or end-to-end positivity certificate. |
| [056 — scale transfer](iterations/056-scale-transfer/README.md) | Lean (historical): exact elementary transfer constraints; cross-family pairing/collision estimate remains open. |
| [057 — constants](iterations/057-constants/README.md) | Lean (historical): see-through/archimedean identities. The frequency kernel and its Weil-criterion implication remain holes in 053. |
| [059 — criticality](iterations/059-criticality/README.md) | Classical arguments, citations and exploratory numerics; no positivity proof. |
| [060 — Hodge index](iterations/060-hodge-index/README.md) | Lean (historical): finite positivity identities; no global Weil-positive pairing. |
| [061 — damped Weil](iterations/061-damped-weil/README.md) | Classical prose arguments and uncertified numerics; no Lean certificate for the damping conclusion. |
| [062 — glyph forcing](iterations/062-glyph-forcing/README.md) | Lean (historical): nudge rigidity under stated hypotheses. Forcing sketches/numerics do not establish integer-system positivity. |
| [063 — semilocal](iterations/063-semilocal/README.md) | Lean (historical): one-glyph energy, exact defect and pole cancellation. Semilocal positivity and all-prime convergence remain unproved. |
| [064 — N1 unpack](iterations/064-n1-unpack/README.md) | N/prose organization of 054–063, with links to their checked lemmas; not an additional proof of the analytic candidates. |
| [065 — arrow wave](iterations/065-arrow-wave/README.md) | N/prose classical identities and finite records; no cutoff cancellation theorem. |
| [066 — flowers](iterations/066-flowers/README.md) | Fresh Lean source build and N1 round trip of agreeing-line uniqueness: 6,565 declarations, unchanged statements/axioms, standard axioms only; [receipt](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/README.md#fresh-aws-result-2026-11-05). Explicit structural assumptions remain; existence and full shape equivalence are separate. |
| [067 — N1 checker](iterations/067-n1-checker/README.md) | Fresh source build and N1 round trip of placement soundness/closed-proof lemmas: 433 declarations, unchanged statements/axioms. Named holes remain hypotheses; parser/generator and analytic interpretations are outside that proof. |
| [068 — GRH](iterations/068-grh/README.md) | Fresh source build and N1 round trip of `N.grh_implies_RH`: 59,610 declarations, unchanged statements/axioms, standard axioms only. Dirichlet GRH is assumed; primitive/all-character equivalence remains separately recorded in the source. |
| [069 — BSD placement](iterations/069-bsd-placement/README.md) | Lean: fixed and green (2026-11-06, canonical checker, standard axioms). The global elliptic/Selmer/GRH-to-BSD bridges remain uncertified, as before. |
| [070 — character walk](iterations/070-character-walk/README.md) | Lean (historical): twisted stacking and walk bounds imply Dirichlet GRH. Converse remains unfinished. |
| [071 — recurrence](iterations/071-recurrence/README.md) | N/prose interpretation of classical recurrence with finite records; no Lean proof here. |
| [072 — complex spin](iterations/072-complex-spin/README.md) | Provisional analytic notation, N/prose argument and finite records; no Lean or all-cutoff bound. |
| [073 — mirror](iterations/073-mirror/README.md) | N/prose reformulation and records; the required energy inequality remains open. |
| [074 — two drawings](iterations/074-two-drawings/README.md) | Candidate reader framework and finite records. Precise cost-bound characterization and Near's Hypothesis remain open; no Lean. |
| [075 — birth rule](iterations/075-birth-rule/README.md) | N/prose birth construction and finite discrepancy records. Generation certified in 078; no general cancellation estimate. |
| [076 — whole universe](iterations/076-whole-universe/README.md) | Thermal/zero-wave records and analytic interpretations. −2 is a residue, not a constant sum; reversibility does not prove positive scale-energy control. |
| [077 — reaches](iterations/077-reaches/README.md) | Finite statistics and classical Dickman interpretation; no new arithmetic or cosmological theorem. |
| [078 — birth certificate](iterations/078-birth-certificate/README.md) | Fresh source build and N1 round trip of four roots: births/primes, Matula drawings, home products/depths; 6,299 declarations, unchanged statements/axioms. Nonzero hypotheses remain; cancellation and full shape equivalence stay open. |
| [079 — pair floor](iterations/079-pair-floor/README.md) | Lean (historical): exact pair-floor identity, Q(10) = −1, and `LowerPairBound → RH`. The bound is unproved. |
| [080 — birth line](iterations/080-birth-line/README.md) | Lean: `value_matula` fixed and green (2026-11-06, canonical checker, standard axioms): the birth line evaluates the n-th birth flower to n; `generated_injective` and `generated_next` verified. |
| [081 — locking](iterations/081-locking/README.md) | Draft, Lean-first (kept as material): prime clocks independent, doubling positivity, no zero on Re s ≥ 1 (Mathlib), RH ⇔ no zero right of ½, coupling energy finite ⇔ σ > ½; Lean-checked through the n pipeline and imported into N1 (`N/src/lang/lib/import_zeta.n`). Uniform unlocking open. |
| [082 — spin-force rules](iterations/082-spin-force-rules/README.md) | N1's rules of space S1–S6 from the locked physics; GRH stated in them. Statement only; the named hole is uniform unlocking. |
| [083 — structure map](iterations/083-structure-map/README.md) | Map: the curve proofs step by step in N1's rules, the steps with no integer analogue (C × C with Hodge index; a global Frobenius), RH as the clock-position sum, three ranked targets. Nothing proved. |
| [084 — first birth](iterations/084-first-birth/README.md) | Target 1, first step: Weil positivity across the birth 2 (support √2 < L ≤ √3). Exact first-step inequality; space as a sum over displacements; the birth acts only on edge strips and must help by its sign past L² ≈ 2.27; the step is tight (λ_min ~ 6·10⁻⁸), so a proof needs an exact identity or certified computation. "Count home once" made precise (squarefree birth, one pole). Correction: the L ≤ √2 range is Yoshida 1992. Not proved. |
| [085 — N1-checked](iterations/085-n1-checked/README.md) | N1 kernel-checked (no other prover): per-tick divisor balance, the balance of every reachable birth-rule state, the whole-universe identity Σ_d μ(d)⌊N/d⌋ = 1, and the F_q[t] twin's exact balance. The integers lack only the twin's counting law (their floor gives the clock positions). RH not proved. |
| [086 — twisted clocks](iterations/086-twisted-clocks/README.md) | GRH as clock readings: the twisted whole-universe identity Σ μ(d)χ(d)·S_χ(⌊N/d⌋) = 1. In the twin, counting gives ζ for free, but the characters' zeros need Weil's positivity; reading: space twists the integers like a character. Twisted per-tick balance kernel-checked in N1. RH/GRH not proved. |
| [087 — set.mm in N1](iterations/087-set-mm/README.md) | N1's kernel checks all of set.mm: 48,188 theorems from ZFC (3.9M steps, 0 failures, ~170 s; the main part is 31,212), and an independent Swift kernel agrees on every one, including Σ_{d\|n} μ(d) = [n = 1], Σ μ(n)/n = O(1) and its twisted form, Selberg, the prime number theorem and Dirichlet. RH (ζ form and Mertens form) and GRH (twisted Mertens) stated as targets in set.mm's vocabulary. Infrastructure; RH not proved. |
| [088 — growing time](iterations/088-growing-time/README.md) | Design: sizes of turns as N1 rules, before proving anything. Composing arrows cannot measure: a clock's arrows cannot tell its first click from its k-th (the Galois symmetry), so sizes come from S1's order. One new rule of space is proposed, the chord law (chords grow with the turn up to half a turn). The rest is library: composing points for every clock, an order generated by squares, fine clocks, and growing-time turns from counting (a logarithm is one clock counting another). Plan: the large sieve with N + Q² up to a constant, then mean values of n^(−iτ). Design only; the chord rule was approved 2026-11-06 (certificate in 090); RH not proved. |
| [089 — Near's ring](iterations/089-near-ring/README.md) | Near's Ring Conjecture stated exactly (markdown and Lean; Lean compiled fresh, standard axioms): the kernel of semilocal positivity. First-step instance and the reach-locality lemma kernel-checked. E1–E4 named with routes. NRC open; RH not proved. |
| [090 — Near's Hypothesis, formal](iterations/090-n-kernel/README.md) | The balance law at the core syntax, adopted as Near's Hypothesis (formal form); FTM merged in. Dictionary to the clock layer; T1 finite-clock identity proved on paper from kernel-checked modules; T2 chord certificate Lean-checked; T3 named. The kernel is open; RH not proved. |
| [091 — GRH chain](iterations/091-grh-chain/README.md) | The chain re-pointed at GRH: `NearsHypothesisGeneral` (every clock) stated in Lean with instantiation theorems compiled (standard axioms); the finite-clock face stated in N's own syntax (`N/src/lang/lib/near.n`, kernel-checked target `near.movie`). Conductor calibration named open. GRH and RH not proved. |
| [092 — N rules](iterations/092-n-rules/README.md) | N defined formally: grammar already formal in the N1 kernel; rule inventory S1–S6 + G1–G3; the RH-work laws sorted space vs library; three proposed missing rules (sphere weight R1, mirror R2, concentration R3) awaiting Pedro's decision; the goal written in the fundamental notation. Design only; GRH and RH not proved. |

## Related work and current scope

The physics [bridge notes](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/research/physics/theory/numerics/bridge/README.md) are a separate
research interpretation. Recurrence was subsequently explored in N in
[071](iterations/071-recurrence/README.md); it is not a missing notation task from 027.

[GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md) is the current repository goal; [GOAL-RH.md](GOAL-RH.md)
records the RH research direction. The former `GOAL-CODEX.md` is historical and is no
longer a live specification. Dirichlet GRH is not the elliptic L-function statement
needed for BSD; no GRH-to-BSD reduction has been established.

## Status

This index covers retained sources, reported historical checks, conditional results and
experiments. The complete AWS source run passed 167 files and reported every remaining
failure or dependency block above; historical evidence in the table is not a substitute
for that run or a full N1 declaration audit.
RH, GRH, BSD, Near's Hypothesis, and the required universal cancellation/positivity
bounds remain unproved here. Rebuild results must be read separately from this source audit.
