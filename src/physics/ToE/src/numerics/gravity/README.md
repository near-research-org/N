# Gravity benchmark (from the 18 October 2026 Claude thread)

The tests from the earlier theory of everything, kept here as the gravity benchmark. Source
thread `90414221-5b43-5915-9ef9-226e00bfce34`; the scripts and excerpts are archived in
`near-research-org/theory-of-everything` (`context/files/workspace-2026-10-18/artifacts/claude-gravity`).

**Pedro's rule.** One instantaneous pull between every pair, using relative velocity only:

  pull = G·mᵢ·mⱼ/r² × (1 + 3w²/c² − 6ẇᵣ²/c²)

| test | Pedro's rule |
| --- | --- |
| 1–6: Mercury, light bending, Cassini delay, Icarus, binary, Moon (`tests1to6.py`) | pass |
| 8: Gravity Probe B geodetic tilt (`tests8to11.py`) | pass |
| 7: frame dragging (`test7_frame_dragging.py`) | **0.7500× Einstein** |
| 9: Double Pulsar spin turn | 0.86× (mass factor 3mA + 3mB where Einstein has 3mA + 4mB) |
| 11: Hulse–Taylor orbit shrinking | fails: no energy is carried away |

## The missing quarter is the coupling of the two motions (`test7_spin_coupling.py`)

Einstein's equations for moving bodies (Einstein–Infeld–Hoffmann) contain one piece that relative
velocity cannot express. It is a direct coupling of the two bodies' own motions:

  L_spin = −(G·m₁·m₂ / (2 r c²)) · [v₁·v₂ + (n·v₁)(n·v₂)]

In electromagnetism the same form is the Darwin interaction, the magnetic coupling of two moving
charges. If motion is spin, it is two spins acting on each other.

- **Frame dragging becomes exact.** Pedro's rule plus this term, with the coefficient read off
  Einstein's equations and nothing fitted, gives **1.0000× Einstein**: 37.102 against 37.103
  mas/yr in the same code, up from 0.7500×.
- **Tests 1–6 and 8 are untouched.** The term vanishes when the source is at rest.

**Still to check:**
- **Test 9, the Double Pulsar.** It has the same signature (the partner's motion, 3mB instead of
  4mB), so the same term should close it. That needs a simulation with both bodies moving.
- **Test 5 with this term.** Two moving bodies now feel it.
- **Test 11, orbit shrinking.** Instantaneous forces carry no energy away. This is the next
  block for an instantaneous theory.

## Test 11 again: what orbit shrinking needs (`test11_arrow.py`, `test11_arrow.txt`)

- **(a) Pedro's rule is time-reversible.** Run 20 orbits forward, flip the velocities, and it
  returns to the start within 1.6e-08. Every term is even in velocity, including the motion
  coupling v₁·v₂. A shrinking orbit run backward would grow, so no force of this kind can shrink
  orbits.
- **(b) An instantaneous term that is odd in time does it.** This is the 2.5PN radiation
  reaction (Damour–Deruelle), which depends only on present positions and velocities. Added to
  Pedro's rule, it matches Peters–Mathews, including the eccentricity dependence. The term was
  scaled up to show in 10 orbits; the ratios converge to 1 as c grows:

  | e | 0.0 | 0.3 | 0.6 |
  | --- | --- | --- | --- |
  | c = 30 | 1.022 | 1.021 | 1.039 |
  | c = 60 | 1.006 | 1.004 | 1.010 |

So "instantaneous" is not the obstacle for orbit shrinking. The obstacle is time symmetry: the
theory needs a term odd in time, with strength G/(5c⁵) × (quadrupole)⁽⁵⁾.

**Why the arrow is hard to get from "the pull of the whole universe."**
- Free distant particles respond in phase, so they absorb nothing.
- A medium absorbs according to its own density and spectrum.
- The measured drain is the same for every binary, from hours (Hulse–Taylor, the Double Pulsar)
  to milliseconds (LIGO inspirals). It always goes as ω⁶|Q(ω)|²·G/(5c⁵), with no density in it.
