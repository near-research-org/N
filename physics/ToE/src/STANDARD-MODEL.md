# The Standard Model through the lock

The target table. Every particle, with what is measured, and what the lock (THEORY.md §3.5)
says about it. Started 2026-11-04 with the leptons and the photon, the particles closest to
locked spins.

## The lock's vocabulary

| lock | particle property | status |
| --- | --- | --- |
| locked: no wobble, moves at c | massless | the photon passes (helicity ±1, never 0) |
| the wobble loop, held by the pull of everything else | rest mass, spin, internal clock | g = 2 if the pull does not fall with distance (below) |
| the hand of the lock | chirality (the weak force is left-only) | put in, not derived |
| the reversed hand | antiparticle | put in |
| several wobble modes | neutrino oscillation | open |
| what charge is | electric charge, colour | open |

## Result: the electron's g (`suite/g_factor.py`)

**Setup.**
- At rest, the charge moves at c around its wobble loop. A central pull V ∝ rⁿ holds it.
- The spin is fixed at ħ/2 and the rest energy at mc².

**What the loop must do.**
- Moving at c, the motion balances the pull when pc = nV.
- So mc² = pc(1 + 1/n), the radius is R = (ħ/2)/p, and the magnetic moment is ecR/2.

**The result:**

  g = (n + 1)/n

| shape of the pull | n | g |
| --- | --- | --- |
| does not fall with distance (constant force) | 1 | **2** |
| harmonic | 2 | 1.5 |
| rigid ring (the naive loop) | ∞ | 1 |

**Checked numerically.** It comes out exactly, for circular loops at n = 0.5, 1, 2, 4, 16.

**What this means:**
- **g = 2 comes out of the lock exactly when the wobble is held by a constant force.** That is
  the same shape as confinement between quarks: a force that stops falling.
- **The same g for every charged lepton,** whatever its mass. Measured: electron 2.0023193,
  muon 2.0023318.
- **With n = 1, the loop is fixed.**
  - its radius is ħ/mc, the reduced Compton wavelength;
  - it turns at mc²/ħ, de Broglie's internal clock;
  - half the rest energy is motion and half is the pull.
- **A wobble on top of the loop raises g above 2.** That is the same direction as the measured
  anomaly, 0.00116: a 5% radial wobble gives 2.0016. This is not derived. The anomaly's size
  needs a rule for the wobble.

**Not yet:**
- **Why the holding pull is constant.**
- **What sets its strength.** Each particle's strength is m²c³/(2ħ), so mass and pull strength
  are the same unknown.
- **Why spin is ½ for matter and 1 for the photon.**

## Results, continued (`suite/particles.py`)

**Spin.**
- **The rule.** A loop at c whose energy is E = ħ × (its turn rate) carries angular momentum
  equal to the share of its energy that circulates. For V ∝ rⁿ:

    spin = n/(n + 1) ħ,  and so  g = 1/spin.

| loop | share circulating | spin | measured |
| --- | --- | --- | --- |
| all pull, no motion (n → 0) | 0 | 0 | Higgs: 0 |
| constant pull (n = 1) | ½ | ½, with g = 2 | electron, muon: ½, g = 2.0023 |
| all motion, no pull (locked) | 1 | 1 | photon, gluon: 1, massless |

- **One assumption gives both.** The constant pull that gives g = 2 also gives spin ½. Spin and g
  are no longer separate inputs: g × spin = 1 for every single loop.
- **W and Z do not fit a single loop.** They have spin 1 and mass, and the W's g is about 2
  (κ_γ = 0.98 ± 0.04). Spin 1 needs all the energy to circulate, which leaves no rest mass. So a
  W or Z must be a locked spin plus a spin-0 part. That is the shape of the Higgs mechanism, where
  a massive vector boson is a massless one plus a scalar. Open.

**Neutrino oscillation.**
- **The lock's reading.** Each wobble mode has an internal clock, at mc²/ħ at rest. Two modes
  beat.
- **The rule needed.** Read at the same detection event, the phase difference is
  Δm²c⁴L/(2ħcE). The first maximum of the 2.5×10⁻³ eV² splitting is then at 496 km/GeV. T2K was
  built at the maximum: 295 km / 0.6 GeV = 492.
- **The wrong rule.** Reading each clock along its own path gives 248, which is wrong. So the lock
  needs this rule: clocks are compared at the same event.
- **Put in.** The Δm² values and the mixing angles.

**Positronium.**
- **What the lock gives.** Two back-to-back locked spins carry J_z ∈ {−2, 0, 2} along their line.
  Spin-0 para-positronium may go to 2 photons.
- **What it doesn't yet forbid.** Spin-1 ortho-positronium never goes to 2 photons (it makes 3,
  in 142 ns). Forbidding it needs exchange symmetry (Landau–Yang), which the lock does not have
  yet. Partial.

**Mesons (the first strong-force number).**
- **The data.** Spin against mass² lies on straight lines (Regge): slope 0.83 GeV⁻² for the ρ
  family and 0.94 for the a family, average 0.88.
- **The lock's reading.** Two quarks at c, joined by a constant pull, rotating. This gives
  straight lines automatically. The slope depends on what the pull does:

| the pull | slope, with σ = 0.18 GeV² from the quark potential |
| --- | --- |
| at rest between the quarks | 1/(8σ) = 0.69 |
| moving with the pair (the relativistic string) | 1/(2πσ) = **0.88** |
| a single loop around a centre | 1/(4σ) = 1.39 |

- **What it means.** The pull has to move with the quarks. In Pedro's words, the pull spins too.
- **Already known.** This is the relativistic string model of mesons. What is new is that it is
  the same constant pull that gives the electron g = 2 and spin ½. Its strength σ is still put in.

## The table

Measured values: Particle Data Group 2024; neutrino splittings from NuFIT. Charge is in units of
the proton's.

### Bosons

| particle | spin | charge | mass | lock | status |
| --- | --- | --- | --- | --- | --- |
| photon γ | 1 | 0 | < 10⁻¹⁸ eV | locked | helicity passes; spin 1 passes (all motion) |
| gluon g (8) | 1 | 0, colour | 0 | locked | spin 1 passes; colour open |
| W± | 1 | ±1 | 80.37 GeV | not a single loop: locked spin + spin-0 part? | open |
| Z | 1 | 0 | 91.19 GeV | same as W | open |
| Higgs H | 0 | 0 | 125.2 GeV | all pull, no circulation | spin 0 passes; mass open |

### Leptons

| particle | spin | charge | mass | lock | status |
| --- | --- | --- | --- | --- | --- |
| electron e⁻ | ½ | −1 | 0.51100 MeV | wobble loop, constant pull, left-handed lock | spin ½ and g = 2 pass together; helicity −v/c passes; mass open |
| muon μ⁻ | ½ | −1 | 105.658 MeV | same loop, heavier | g = 2 passes; mass ratio 206.77 open |
| tau τ⁻ | ½ | −1 | 1776.9 MeV | same loop, heavier | mass ratio 3477 open |
| neutrinos ν_e, ν_μ, ν_τ | ½ | 0 | < 0.45 eV (KATRIN); splittings 7.4×10⁻⁵ and 2.5×10⁻³ eV² | almost locked, left | helicity −1 passes; oscillation passes as beating clocks (values put in) |
| antiparticles | ½ | opposite | same | reversed hand | antineutrinos right-handed: put in |

### Quarks (next, with confinement)

| particle | spin | charge | mass |
| --- | --- | --- | --- |
| up u | ½ | +⅔ | 2.16 MeV |
| down d | ½ | −⅓ | 4.70 MeV |
| strange s | ½ | −⅓ | 93.5 MeV |
| charm c | ½ | +⅔ | 1.273 GeV |
| bottom b | ½ | −⅓ | 4.183 GeV |
| top t | ½ | +⅔ | 172.6 GeV |

## Next targets, in order

1. **Why the holding pull is constant,** from the theory itself. It now carries g = 2, spin ½
   and the Regge slope.
2. **Its strength.**
   - **Leptons.** Each lepton's own strength is m²c³/(2ħ), so the three lepton masses are three
     strengths.
   - **Quarks.** σ = 0.18 GeV².
   - **The question.** What relates them.
3. **Charge.**
   - **The pattern.** −1, ⅔, −⅓, and colour.
   - **The lock's reading.** Nothing in the lock says what charge is yet.
4. **W, Z and the Higgs as locked spin plus spin-0 parts.**
   - **The test.** Masses 80.37, 91.19 and 125.2 GeV, and the W's g ≈ 2.
5. **Exchange symmetry.** Needed for ortho-positronium, and for the Pauli principle.

## From quarks up (`suite/subatomic.py`, 2026-11-04)

| test | ours | measured | verdict |
| --- | --- | --- | --- |
| baryon Regge slopes (N, Δ) | 0.88 | 0.99, 0.92 | pass* |
| proton mass (string at spin ½) | 0.752 GeV | 0.938 GeV | partial: the zero-point offset is missing |
| proton size | quarks 0.33 fm out | 0.841 fm | fail |
| p, n magnetism (quarks as g = 2 lock loops) | 3.00, −2.00 μ_N | 2.793, −1.913 | pass* |
| charmonium 2S − 1S (1/r + constant pull, whole turns) | 702 MeV | 589 MeV | partial |
| τ lifetime from μ by 1/m⁵ | 1633 fs | 1629 fs | pass*: the weak rule must be short-range, one strength |
| hydrogen: Bohr levels; fine structure from moving clocks | −13.61 eV; 10.950 GHz | −13.6 eV; 10.969 GHz | pass* |
| Lamb shift | none | 1.058 GHz | fail |
| proton decay | stable | > 2.4×10³⁴ yr | pass |

**Open, with no rule yet:**
- colour and gluons;
- asymptotic freedom;
- quark charges;
- the pion;
- the weak strength, W and Z, the mixing angle;
- neutron decay;
- α = 1/137 and the strengths of the forces.

## The proton (`suite/proton.py`)

- **Mass.** Three quarks at c, each on one arm of a Y of pulls that rotate with them, with total
  spin ½: 0.921 GeV (measured 0.938). Only σ is put in.
- **The Y's Regge slope is wrong.** The Y gives 0.59 GeV⁻²; the nucleon line is 0.99, and the
  quark + diquark string's 0.88 fits it. The ground state looks like a Y; excited states look
  like a quark + diquark.
- **Size.** Each quark is a lock loop of radius ħ/(m_q c) = 0.63 fm with m_q = m_p/3. In a quark +
  diquark placed by mass:
  - **the neutron's charge radius² comes out negative,** −d²/9, because its d quark sits farther
    out than the light diquark. That is the measured sign;
  - **the neutron's measured −0.116 fm² fixes d = 1.02 fm;**
  - **the proton's radius then follows:** 0.864 fm against 0.8409 measured. Points on a string
    gave 0.33 fm.
- **Open.** A rotating quark–diquark string with the proton's energy is only 0.66 fm long, not
  1.02.

**Closing the loop** (`suite/proton2.py`).
- **The quark mass is no longer put in.** Each quark's mass is its share of the Y: 307 MeV. Its
  loop radius is 0.643 fm.
- **The proton's radius:** 0.873 fm with d from the neutron, or 0.746 fm with nothing fitted.
- **n − p.**
  - **Electricity.** Quark charges spread over their loops (a loop pointing every way averages to
    a shell) make the proton heavier by 1.01 MeV. Lattice QCD + QED gives 0.58 ± 0.16 MeV.
  - **The total.** With the measured d − u quark mass difference (2.54 MeV, taken one-for-one),
    m_n − m_p = 1.53 MeV against 1.293.

**One geometry** (`suite/proton3.py`, quark + diquark with loop-shell quarks).
- **A lead, with no fitting.** The quark–diquark separation is d = (a quark's loop radius) +
  (the Y's side) = 0.643 + 0.371 = 1.014 fm. That gives a proton radius of 0.869 fm (0.8409) and
  a neutron r² of −0.1142 fm² (−0.1161). It needs a reason: the odd quark sitting just outside the
  diquark's loop.
- **Electricity** makes the proton heavier by 0.82 MeV, against lattice 0.58 ± 0.16. The compact Y
  gave 1.01.
- **The rest of n − p.** 1.293 + 0.82 = 2.11 MeV must come from d − u; the lattice gives 1.87.

## Quark masses from the mesons (`suite/quarks.py`)

- **The model.** A quark and an antiquark sit at the ends of the rotating constant pull, each end
  with a mass, moving below c. Fitted to the leading spin-vs-mass lines of 26 mesons across
  every flavour, with σ, one offset and four masses: rms 49 MeV.

| quark | from mesons | running mass | constituent / pole |
| --- | --- | --- | --- |
| u, d | 0.277 GeV | 0.002–0.005 | ~0.31–0.34 |
| s | 0.395 | 0.093 | ~0.48–0.50 |
| c | 1.519 | 1.273 | 1.67 |
| b | 4.754 | 4.183 | 4.78 |

- **What comes out are inside masses.** Light quarks gain about 0.27–0.30 GeV from the pull. The
  proton's Y share was 0.31 GeV. One gain shared by every flavour does not fit (rms 158 MeV),
  because heavy quarks gain less.
- **Antiquarks** are the reversed hand. This is put in.
