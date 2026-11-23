# Goal (Codex, physics thread): the big N checker

Read first: [AGENTS.md](../../../AGENTS.md), [WHY.md](https://github.com/near-research-org/FTE/blob/main/src/WHY.md),
[ToE/src/THEORY.md](https://github.com/near-research-org/ToE/blob/main/src/THEORY.md) and
[ToE/src/suite/RESULTS.md](https://github.com/near-research-org/ToE/blob/main/src/suite/RESULTS.md).
Repository: `near-research-org/fundamental-theory-of-n` (private), branch `main`.

**Who works where.**

| who | goal | folder |
| --- | --- | --- |
| Codex, N1 thread | [GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md) | the rest of the repository |
| Claude | the theory and its predictions | `ToE/src/` (do not edit) |
| **this thread** | this goal | **`n/experiments/physics/scorer/` only** |

## What it is

It holds three things:
- **the theory of everything, written in N1;**
- **the observations;**
- **a scorer that checks one against the other.**

**Where it lives.** It is part of N: this repository, and the same Terranix infrastructure on AWS
for heavy runs.

**Nothing waits.** It does not wait for anything: the Lean pipeline in GOAL.md is for importing
mathematics and is not needed here.

**The theory is not in N1 yet.** Today it is in `ToE/src/THEORY.md` and the Python
suite. Claude writes it into N1 as its rules settle; until then the scorer reads
`ToE/src/predictions.json`.

## Why

There is no Lean for physics. A theory of everything has to clear five bars:
1. its mathematics is consistent (that is N1's job);
2. it matches every established measurement within its errors;
3. it recovers the established theories where they have been tested;
4. it uses fewer inputs than what it replaces;
5. it predicts something new that is then confirmed.

The checker automates 2, 3 and 4. It must be able to score any theory: ours, and the reference
(the Standard Model + general relativity + standard cosmology), on the same list.

## What to build

### 1. The catalogue: every observation a theory of everything must explain

Every observation can't be listed, but physics comes in layers. A theory that reproduces each
established layer where it has been tested gets everything built on it for free. So the
catalogue has three parts, 300–500 entries in all:
- **A. The fundamental numbers.**
  - **The Standard Model's ~26 parameters:** quark and lepton masses, couplings, CKM and PMNS
    mixing angles and phases, the Higgs mass and vacuum value, the strong CP angle.
  - **Standard cosmology's ~6:** Ω_b h², Ω_c h², H₀ or θ*, τ, A_s, n_s, and Λ.
  - **G, and the measured particle properties derived from them:** masses, widths, lifetimes,
    magnetic moments, charge radii.
- **B. The precision tests of fundamental physics.**
  - **Atomic:** g − 2 of the electron and the muon; hydrogen 1S–2S, the Lamb shift and the
    hyperfine splitting; the proton and deuteron radii.
  - **Electroweak precision observables:** M_W, M_Z, sin²θ_W, the Z widths.
  - **CKM unitarity; neutrino oscillation splittings and angles; neutron lifetime; proton decay
    limits; electric dipole moments.**
  - **Gravity:** perihelion, light bending, Shapiro delay, Gravity Probe B, binary pulsars (the
    Hulse–Taylor orbital decay; the Double Pulsar's tests), LIGO/Virgo (GW170817's speed, the
    inspiral phase), the EHT shadows, GRAVITY's S2 star, the equivalence principle
    (MICROSCOPE).
  - **Cosmology:**
    - the CMB: temperature, blackbody, acoustic peaks via θ* and the likelihoods;
    - the expansion: BAO (DESI), supernovae (Pantheon+; Claude's copy is in
      `ToE/src/suite/data/`), H₀ (SH0ES);
    - the early universe: the light elements (Y_p, D/H, Li-7), T(z);
    - structure: σ₈ / S₈, cluster masses, the Bullet Cluster, galaxy rotation (SPARC).
- **C. One or more representative tests per established layer,** showing the theory recovers it:
  - Newtonian mechanics;
  - special relativity: time dilation, the muon lifetime;
  - quantum mechanics;
  - thermodynamics and statistical mechanics: the blackbody law, the Stefan–Boltzmann law;
  - QED;
  - QCD: hadron spectrum, Regge lines, α_s running;
  - nuclear physics: binding energies (AME2020), the deuteron;
  - atomic and chemical structure: ionization energies.

**Each entry has:**
- a stable `id`;
- `area` and `part` (A, B or C);
- `quantity`, `value`, `uncertainty` (statistical and systematic where given), `units`;
- `source`: citation and year;
- `tests`: what it tests, in one line;
- `reference`: the Standard Model / GR / ΛCDM prediction, with its uncertainty and source;
- `correlated_with`: other ids, where entries share data.

**Sources.**
- **Particles.** The PDG through its Python API (`pdg` package) wherever possible; CODATA 2022;
  FLAG for lattice inputs.
- **Neutrinos and mixing.** NuFIT; CKMfitter / UTfit.
- **Cosmology.** Planck 2018 with ACT/SPT; DESI DR1/DR2.
- **Nuclei.** AME2020.
- **Gravity and pulsars.** Kramer et al. 2021 (Double Pulsar); Weisberg & Huang (Hulse–Taylor);
  the GW catalogues; EHT papers.
- **No made-up numbers.** Every value cites its source.

### 2. The harness

- **Inputs.** It reads the catalogue and a predictions file.
- **Claude's predictions** are in `ToE/src/predictions.json` (Claude will produce it once
  the ids exist). Each entry is keyed by catalogue id:

  ```json
  {"<id>": {"value": 0.0, "uncertainty": null, "status": "derived | input | open", "note": "..."}}
  ```

  `input` means the theory needed this number put in. `open` means the theory has no rule for it
  yet.
- **Scoring:**
  - a pull for each entry: (prediction − measurement) / combined uncertainty;
  - χ² for each area and in total, using full likelihoods where independent errors would
    mislead (CMB, BAO, supernova covariance);
  - a count of inputs;
  - coverage: the share of entries that are derived;
  - a verdict per entry, in the same five verdicts the suite uses: pass, pass with input,
    partial, fail, open.
- **The reference** is scored on the same catalogue, side by side.
- **Output.** A JSON report and a page in the style of the scorecard
  (`ToE/src/suite/standard_model.html`), listing every gap.

### 3. Compute

- **Most of it runs locally:** gathering data, scoring and reports.
- **Cosmology done properly is heavy:** CAMB or CLASS with the Planck, DESI and Pantheon+
  likelihoods through Cobaya, plus Markov chain Monte Carlo. It runs on AWS through the Terranix
  infrastructure exposed by the [root flake](../../../../flake.nix); coordinate with the N1 thread before changing shared files. Record
  each run's cost and runtime.

## Order

1. **Catalogue part A** and the harness, scoring the reference. Show this to Pedro early.
2. **Part B.**
3. **Part C.**
4. **Cosmology likelihoods on AWS.**
5. **Score Claude's `predictions.json`** as it grows. Report the gaps to Claude, through
   `n/experiments/physics/scorer/GAPS.md`.

## Done means

- **The catalogue** has at least 300 entries, each with its source and uncertainty.
- **The reference** is scored, and its known tensions show: H₀, the muon g − 2 history, lithium-7,
  S₈.
- **The harness** scores any `predictions.json` and writes the report page.
- **`n/experiments/physics/scorer/README.md`** says how to run everything with one command.

## Rules

- **No claims about which theory is right.** The checker only measures.
- **Report tensions honestly,** including the reference's own.
- **Stay in `n/experiments/physics/scorer/`.** Do not edit `ToE/src/` or N1 files. Coordinate on shared
  infrastructure.
- **Shelve, don't delete.** Post nothing externally. Commit and push to `main` as you go.
