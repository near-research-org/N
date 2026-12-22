# Standard Model Walkthrough Reference (Double-Simplex Map)

This note documents the *Quanta Magazine* / Chris Quigg **Double-Simplex** map of the Standard Model so we can walk through it one layer at a time and understand every piece before formalizing it in N.

## Verified References

- **Quanta Magazine (Chris Quigg's Double-Simplex Map):** https://www.quantamagazine.org/a-new-map-of-the-standard-model-of-particle-physics-20201022/
- **Classic 17-Particle Chart (SVG):** https://upload.wikimedia.org/wikipedia/commons/0/00/Standard_Model_of_Elementary_Particles.svg
- **Particles + Antiparticles + Quark Colors (SVG):** https://commons.wikimedia.org/wiki/File:Standard_Model_of_Elementary_Particles_Anti.svg
- **Interaction Graph (which bosons couple to which particles, SVG):** https://commons.wikimedia.org/wiki/File:Elementary_particle_interactions.svg
- **Full Mathematical Field Content Table (color, weak isospin, hypercharge, electric charge, chirality):** https://en.wikipedia.org/wiki/Standard_Model_(mathematical_formulation)#Field_content_in_detail
- **CERN Overview:** https://home.cern/science/physics/standard-model
- **Particle Data Group (official measured masses, charges, spins, couplings):** https://pdg.lbl.gov/

## Why the Double-Simplex Map Matters

The flat 17-box chart hides three critical facts:
1. Every quark comes in 3 colors (`r`, `g`, `b`), and the gluon is really 8 color-anticolor states.
2. Nature treats left-handed (`↺`) and right-handed (`↻`) particles differently under the weak force.
3. Mass is not an isolated box; it comes from the Higgs field bridging left-handed and right-handed states.

Quigg's map looks crowded at first only because it draws all 3 generations (the 3 identical balls in each row) and every force line at once. Strip out the 3-generation repetition and the skeleton is one clean geometric object.

## Layer-by-Layer Walkthrough Order

### 1. Two Mirror Tetrahedra (Chirality: Left `↺` vs Right `↻`)
- Left side of the graphic: **Left-handed particles (`↺`)**, arranged as a 4-corner tetrahedron.
- Right side of the graphic: **Right-handed particles (`↻`)**, the mirror tetrahedron.
- Antiparticles sit in the exact `N.Counter`-inverted mirror (flipping charge, color, and handedness together).

### 2. Four Corners of Each Tetrahedron (3 Quark Colors + 1 Lepton Corner)
- Three corners are **Red, Green, and Blue quarks**, linked by the purple triangle representing the **Strong force ($SU(3)$, 8 gluons)**.
- The fourth corner is **Leptons** (colorless: charged leptons `e, μ, τ` on top, neutral neutrinos `ν_e, ν_μ, ν_τ` on bottom).
- Inside each bubble, the 3 balls in a row are the 3 generations (`u/c/t`, `d/s/b`, `e/μ/τ`, `ν_e/ν_μ/ν_τ`). They share the exact same discrete quantum numbers and differ only in mass.

### 3. The Center Bridge (Higgs Boson `H` at `─ and ∅`)
- Dead center sits the **Higgs boson (`H`)**, a spin-0, charge-0, colorless, self-dual scalar (`H̄ = H`).
- The yellow dotted lines connect each left-handed bubble (`↺`) across the Higgs (`∅`) to its right-handed mirror (`↻`).
- Bouncing back and forth between left and right across the Higgs vacuum (`↺ → ∅ → ↻ → ∅`) is the physical origin of rest mass.
- Notice the dark neutrino balls on the left have no right-handed partner in the minimal Standard Model, so no Higgs bridge and zero mass (neutrino oscillation experiments later proved tiny nonzero masses, which sit just beyond the minimal chart).

### 4. The Left-Only Asymmetry (Weak Charged Force: $W^+$, $W^-$)
- Inside every left-handed bubble, vertical orange bars connect the top row to the bottom row (up-type quarks ↔ down-type quarks, charged leptons ↔ neutrinos).
- Those bars are the **charged Weak bosons ($W^+$, $W^-$)**, which are `N.Counter` duals of each other.
- Notice there are **no** vertical orange bars on the right-handed side: the charged weak force couples strictly to left-handed particles (and right-handed antiparticles).

### 5. Neutral Force Carriers (Photon `γ` and $Z^0$)
- **White wavy lines (Electromagnetic / Photon `γ`):** couple to electric charge `q`, skipping the dark neutral neutrinos. The photon itself is electrically neutral and colorless.
- **Orange wavy lines (Weak Neutral / $Z^0$):** couple to both left-handed and right-handed fermions, including the neutral neutrinos.
- Electric charge combines weak isospin ($T_3$) and weak hypercharge ($Y$) via $Q = T_3 + Y/2$.

### 6. Empirical Numbers (Save for Last)
Once every discrete structure and interaction rule above is clear, only the measured rates/ratios remain:
- **Fine-structure constant ($\alpha \approx 1/137.036$ at low energy, running to $\sim 1/128$ at $m_Z$):** probability/coupling strength of emitting or absorbing a photon.
- **Strong coupling ($\alpha_s$) and Weinberg mixing angle ($\theta_W$):** coupling strength of QCD and mixing between $U(1)_Y$ and $SU(2)_L$.
- **Particle masses in MeV / GeV:** tick-rate ratios against the Higgs vacuum expectation value ($v \approx 246\text{ GeV}$) or Planck mass ($m_P \approx 1.22 \times 10^{19}\text{ GeV}$), with $m_H \approx 125.1\text{ GeV}$ set by Higgs self-coupling ($m_H = \sqrt{2\lambda}\, v$).

## Current State in `StandardModel/`

- `Constants.lean` combines `Charge as q` and `Helicity as χ` in `Spin as σ`. Two spins form `Field as ℱ₂²`. The same file defines Planck units (`ℓ`, `t`, `c`, `ℏ` / `h`, `E`, `p`, `m`).
- `Higgs.lean` defines `Higgs as ℋ` with one free Time and one free Memory slot. Its stationary self-dual state `H` is `─ and ∅`.
- `Photon.lean` checks the propagation cycle and `r + r̄ → ─ and ∅` cancellation for `Photon as γ₂²`. The subscript counts two Time slots and the superscript counts two Memory slots.

## Open Design Questions for Next Walkthrough

1. **Color (`𝒞³`) vs `Spin` phase names:** real QCD needs 3 independent color axes (`Red`, `Green`, `Blue`) so each color has its own distinct `N.Counter` anticolor (`r̄`, `ḡ`, `b̄`) rather than collapsing `r̄ = b` and `ḡ = g` on a single trit. Decide whether to rename `Spin`'s 4 wave phases (`r, g, b, w`) before adding quarks and gluons.
2. **Conserved-charge fermions:** how to represent `Electron` (`e`), `Neutrino` (`ν`), and `e + ē → γ` annihilation cleanly without a degenerate pinned-field workaround blocking `Pair`.
3. **Left-only Weak doublets:** how to model `(ν_L, e_L)` and `(u_L, d_L)` so $W^\pm$ acts only on `↺` states.
4. **Mass as Higgs coupling:** how to express the `↺ → H(∅) → ↻` bounce cleanly on top of `Higgs.lean` and `Constants.lean`.
