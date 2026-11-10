# The theory, written mathematically

Status, 2026-11-04. Every piece is labelled with where it comes from:
- **[Pedro]**: stated by Pedro;
- **[derived]**: follows from Pedro's statements, with the derivation given;
- **[borrowed]**: taken from known physics because it is needed, not yet derived here;
- **[open]**: no rule yet.

Measurements are checked in [suite/](suite/): `uv run --with numpy python -B suite/run.py`
writes [suite/RESULTS.md](suite/RESULTS.md).

## 1. Objects

- **Time.** Universal ticks on a ring (all gears; no beginning or end), with two true directions,
  ticking (+1) and growing (×); home (all gears aligned) is the Big Bang. See MODEL.md §1 (locked).
  [Pedro]
- **Space.** ℝ³ for now. [Pedro: infinite, prime-like; the shape is open]
- **Particles.** Infinitely many, labelled i ∈ ℕ, with no large-scale thinning. Each has a
  position xᵢ(t) and a strength mᵢ for gravity, or qᵢ for electricity. [Pedro; what charge is,
  is open]
- **Motion is spin.** A particle's motion vᵢ = ẋᵢ is its spin. Its magnitude is the speed and
  its direction is the axis. [Pedro]
- **Notation.** For a pair i, j:
  - rᵢⱼ = |xᵢ − xⱼ| and n = (xᵢ − xⱼ)/rᵢⱼ;
  - w = vᵢ − vⱼ is the relative motion, and w_r = n·w.
- **Constants.** G and c. c is a parameter so far. [Pedro: c comes from the pull of the whole
  universe; open]

## 2. The force

There is one force, and it acts instantaneously between every pair. [Pedro] It has three parts.

**(a) The pull.** [Pedro, from the October theory]

  F^pull_{i←j} = −G mᵢ mⱼ n / r² · (1 + 3w²/c² − 6w_r²/c²)

It depends only on relative motion, so it is the same in every uniformly moving frame.

**(b) The spin term.** [derived, 003] Two motions act on each other through their projections,
onto each other and onto the line between them. The interaction is

  L^spin_{ij} = −(G mᵢ mⱼ / (2 r c²)) [vᵢ·vⱼ + (n·vᵢ)(n·vⱼ)]

The force comes from the Euler–Lagrange equations. On particle i it is
vᵢ × (∇ × Aⱼ) − ∂Aⱼ/∂t, with Aⱼ(x) = −(G mⱼ / (2c² r)) [vⱼ + n(n·vⱼ)].

**(c) The speed term.** [borrowed; Pedro's speed limit] Inertia grows with speed. For two bodies
in their centre-of-mass frame this is

  L^speed = −3η μ v⁴ / (8c²),  with η = m₁m₂/M², μ = m₁m₂/M, v = |v₁ − v₂|.

This is the part of Σ mᵢvᵢ⁴/(8c²) that relative motion cannot express. Its N-body form is open
(§5, O3).

**(d) The arrow rule: spin with spin.** [Pedro, 2026-11-04; written by Claude]
- **The rule.** A particle's own spin (a full frame of several axes) pushes or pulls another
  depending on whether its arrow points toward or away, like a magnet. It is not a single
  projection.
- **The lowest rotation-invariant form** that keeps toward and away for both arrows:

    U^arrow_{ij} = κ [sᵢ·sⱼ − 3(sᵢ·n)(sⱼ·n)] / r³

- **What it does** (`suite/magnet.py`):
  - an arrow pointing at you pulls, pointing away pushes; side by side, parallel arrows push;
  - spins pointing every which way average to zero, so orbits feel nothing;
  - it is the shape of the nuclear tensor force, and it makes the deuteron prolate, as measured.
- **Open.** Its strength for each force, and whether a frame's other axes add further terms.

**Motion.** With ℒ = Σᵢ ½mᵢvᵢ² + Σ_{i<j} L^spin_{ij} + L^speed,

  d/dt (∂ℒ/∂vᵢ) − ∂ℒ/∂xᵢ = Σ_{j≠i} F^pull_{i←j}.

## 3. What follows

**3.1 Where the ½ comes from.** [derived, 003; Darwin 1920]
- **Statement.** Take a point motion v δ³(x) and keep only its turning (divergence-free) part,
  J_T. That part fills all of space: (2/3) v δ³(x) at the point, plus (3n(n·v) − v)/(4π|x|³)
  everywhere else. Then

    ∫ J_T(y) / |x − y| d³y = ½ (v + n(n·v)) / |x|.

- **Consequence.** The ½ and the equal weight of the two projections come from summing the
  projection over infinite 3D space. No delay and no c go into it. Checked numerically: 0.500000
  across the motion, 1.000000 along it.

**3.2 The spin term has the same shape for every force.** [derived]
- **Statement.** For both gravity (U = −Gmᵢmⱼ/r) and electricity (U = kqᵢqⱼ/r),

    U^spin = −U · [vᵢ·vⱼ + (n·vᵢ)(n·vⱼ)] / (2c²).

  The spin part always opposes the static part. Parallel motions push apart for gravity and pull
  together for like charges (Ampère).
- **Checked.** With this term and no speed factor, Ampère's force between wires comes out at
  1.000×.
- **The difference between the two forces.** Gravity's speed factor in (a) must not apply to
  electricity: with it, the wire force is 3×. A reading: mass counts motion, charge does not.

**3.3 Time symmetry forbids shrinking orbits.** [derived, elementary]
- **Statement.** Every term in §2 is unchanged under v → −v. So if x(t) is a solution, x(−t) is
  one too.
- **Consequence.** No family of orbits can shrink. A shrinking orbit run backward would grow,
  and mirroring it gives an orbit of the same family. Checked: 20 orbits forward, velocities
  flipped, back to the start within 1.6e-08.

**3.4 The spin law (quantum, single spin).** [derived, numerics 001–002; proof sketch]
- **The sum.** S_σ(t) = Σ_p p^(−σ) e^(−it log p), normalized by (½ Σ_p p^(−2σ))^(1/2).
- **The model.** Take two such sums over disjoint sets of primes, A and B, and let
  X = Re Ŝ_A / |Ŝ_B|. Read V = cos α · a + sin α · X · e with cot α = √2. The probability that
  V points along an axis at angle θ tends to cos²(θ/2) as the primes run out.
- **Exact only for σ ≤ ½.** It uses only three facts:
  - the log p are independent (Kronecker–Weyl);
  - Σ p^(−2σ) diverges, which holds only for σ ≤ ½ (Lindeberg central limit theorem);
  - a ratio of two Gaussians gives Student t with 2 degrees of freedom.
- **It does not use RH.** Numerically the error is 0.32% at primes ≤ 10⁵.

## 3.5 The lock (Pedro's compass picture, formalized as a candidate, `suite/lock.py`)

[Pedro, informal: quantum chunks are spins locking; past a threshold the spin locks like a
compass and wobbles. Formalized here by Claude as a candidate.]

- **At every instant a particle moves at c, along its spin direction ŝ(t).** Motion is spin.
- **The spin direction wobbles in the pull of everything else.** The observed velocity is the
  average, v = c⟨ŝ⟩, so v ≤ c automatically. This is Pedro's speed limit.
- **Locked:** no wobble left, ŝ constant, moving at c. That is a photon.
- **Handedness.** The spin's own sense is locked to the instantaneous motion with one hand. This
  is chirality: in Dirac's theory the spin along the instantaneous velocity cα is 3γ⁵.

**Consequences:**
- **Helicity.** The measured helicity is the average of the locked spin, −⟨ŝ⟩·v̂ = −v/c
  exactly, and ±1 when locked (no 0 state).
  - **Measured:** beta electrons −v/c; photons ±1 only; neutrinos −1.
  - **The force alone cannot do this.** It is mirror-blind, but "motion is spin" with a fixed
    sense identifies a polar vector (motion) with an axial one (spin). That identification is
    what is not mirror-symmetric.
- **Wu's asymmetry.** Left electrons and right antineutrinos carry Co-60's angular momentum, so
  electrons leave against the nuclear spin: A = −1, as measured.
- **Moving clocks.** A clock is the wobble loop. With drift v the loop speed is √(c² − v²), so a
  loop of fixed length turns slower by exactly √(1 − v²/c²). The muon at γ = 29.3 lives 64.4 μs;
  measured 64.378 μs.
  - **Since 2026-11-06 this is not a premise.** It follows from N's F2a, a clock is a circle (a
    theorem from S1 + F1 + S3), and F1, the composed length kept at c. Constant |v + u| at every
    phase forces the drift to be orthogonal to the loop's plane, so |u| = √(c² − v²). Paper
    derivation; see force/README.md.
- **Chunking.** A compass driven by a turning neighbour locks to whole-number turn rates on finite
  ranges of the drive (Adler/Shapiro): 0, 1 and 2 in the toy.

**Not yet:**
- **Why the hand is left.** It is put in.
- **Clocks in a pull.** The rule for how the pull changes the loop is missing.
- **Exact quanta.** Between plateaus the toy's turn rate is not a whole number, and the toy needs
  damping, which is the arrow again (O1).
- **Whether locking picks atomic levels dynamically.** The lock condition matches de Broglie's: a
  whole number of internal turns per orbit gives Bohr's levels. Whether it happens dynamically
  is untested.

## 4. Where it stands

[suite/RESULTS.md](suite/RESULTS.md) has the full table. In short:

| | |
| --- | --- |
| **passes** | Mercury, Icarus, light bending, Shapiro delay, the Moon's twist, GP-B geodetic tilt, frame dragging, the Double Pulsar spin turn (1.012× Einstein), the single-spin law, photon helicity, moving clocks (muon) |
| **passes with a borrowed or postulated piece** | binary periastron for every mass ratio (the speed term); Ampère's force (the speed factor must be gravity-only); Wu's asymmetry and beta helicity (the lock's left sense) |
| **partial** | chunking from locking (whole-number plateaus, but not everywhere); the spin structure of the nuclear force |
| **fails** | orbit shrinking; GW170817 (arrival and strength); galaxy rotation; radio emission; weak range; confinement |
| **no rule yet** | clocks in a pull; c; two linked spins; discrete spectra; particles changing kind |

## 5. Open slots, each with what measurement demands

- **O1. An arrow of time.**
  - **The demand.** A term odd under v → −v.
  - **For gravity.** It must reproduce the 2.5PN radiation reaction. Its energy drain is
    (G/5c⁵) ⟨d³Q/dt³ · d³Q/dt³⟩, with Q the quadrupole, and it is the same for every binary,
    from hours to milliseconds.
  - **For electricity.** The Larmor drain 2kq²a²/(3c³).
  - **Shown so far.** An instantaneous term of this kind works (gravity test 11, again).
- **O2. What a detector records travels at c.** [Pedro, 2026-11-04: the force is
  instantaneous; signals are carried by locked spins moving at c, as light is. This passes
  GW170817 (arrival with the light, 1/R falloff). The instantaneous part is still there, but at
  40 Mpc it is about 10⁻⁹⁶, unmeasurable. Still missing: the emission rule, which is also O1.]
  - **The evidence.** GW170817: gravity arrived 1.7 s before the light after 130 million years,
    with a 1/distance falloff.
  - **The one known structure that reconciles this with an instantaneous force.** In Coulomb
    gauge electromagnetism, the instantaneous pull and the instantaneous spread of the turning
    part (§3.1) cancel in every measurement.
- **O3. The speed term for N bodies.** Inertia grows with speed, from the universe's pull. Its
  two-body form is fixed by periastron (§2c). The three-body form is needed to close the last 1%
  of the Double Pulsar.
- **O4. c from the pull of the whole universe.** [Pedro, 2026-11-05: the whole universe's pull
  acts on each spin like a field on a compass. It turns the spin and does not drag the particle;
  that common turning is why every lock moves at the same speed c.]
  - **The value of c is a choice of units.** What the rule predicts is a relation: c² ~ the
    universe's potential, so G·ρ·age² ≈ 1/(2π). It needs ρ = 1.3×10⁻²⁶ kg/m³, against the critical
    density 0.85×10⁻²⁶: within 1.5×.
  - **Consequence.** The far universe orients spins rather than pulling matter as a whole, which
    fits the result that no well-behaved sum of attractions makes acceleration. So the late
    acceleration (Λ) must come from something other than the universe's pull.
- **O4b′. c and gravity are the outward and inward averages of the spin force** [Pedro,
  2026-11-05].
  - **c** is the average pull to the edge of the universe; gravity is the average pull to what is
    closest, composed with one's own spins.
  - **Mach relation.** c² ≈ G·M_universe/R_reach, within 1.5×.
  - **Gravity counts near spins.** That is why it need not drift as the universe grows.
- **O4c. Gravity is the spin force** [Pedro, 2026-11-05]. Gravity is not about matter: it is the spin
  force acting on spin energy (mass is spin). The late push is the same force pushing.
  - **The constraint from data** (`suite/push_structure.py`). The push per volume must stay nearly
    constant as space grows (aⁿ with n ≈ −0.25 to 0).
  - **What is ruled out.** Spins that thin out as particles spread (a⁻³), or that push each other in
    pairs (≈ a⁻⁶).
  - **What remains.** Either new pushing spins keep appearing as space grows, or each spin's push
    grows with space.
- **O4 (earlier notes).** Constraint (004): summing the pull the ζ way
  throws away the growing part and keeps only a local remainder (c² ≈ 10⁻³⁷). So if c comes from
  the universe's pull, it is the growing part, which needs a size, a cutoff L. With L from Λ and
  the critical density, 2πGρL² ≈ c², which is an identity of standard cosmology. The bridge to RH
  is in `numerics/bridge/`: RH ⇔ the pull of a prime universe is finite for every exponent above
  ½.
- **O4b. How the universe changes in time** (`suite/cosmology.py`).
  - **The candidate (birth rule).** The universe counts from home (the Big Bang; MODEL.md §1), the newest period equals the
    age, and every period stretches with the age: 1 + z = t₀/t_e, a coasting universe.
  - **What passes:**
    - Olbers;
    - the finite total pull;
    - T₀(1+z), supernova time dilation;
    - the age (13.9 Gyr);
    - a₀ = cH₀/2π.
  - **Supernova distances are partial.** Pantheon+ gives χ² 773 against 681 for the standard
    model with dark energy, and 1331 for matter only. That uses diagonal errors.
  - **What fails:**
    - the CMB peak, ℓ ≈ 2–38 against 220;
    - deuterium.
  - **What the CMB demands.** Recombination at 0.38 Myr, not 12.7 Myr. That means stretching like
    age^(2/3) on average since recombination (the matter era), not age¹.
  - **A lead.** In the birth rule, a tick's fate is decided only by centers with period ≤ √(age):
    the sieve's reach grows like age^(½), which is the radiation era's law.
  - **Two reaches** (`suite/cosmology2.py`). Early, every period stretches with the sieve's reach,
    a ∝ t^(½); late, with the newest period, a ∝ t.
    - **The switch is set by the light elements.** One switch time, set so that T = 0.08 MeV at
      180 s, gives z = 47.
    - **What it predicts, with nothing else adjusted.** The CMB is released at 556 kyr (measured
      380) and the first peak is at ℓ ≈ 298 (measured 220). Coasting alone gave 12.7 Myr and
      ℓ ≈ 2–38.
    - **Not derived yet:** the switch, and the CMB's peak heights (where dark matter enters).
  - **FIT, not a prediction** (`suite/cosmology_fit.py`, Pedro asked: fit first to see the
    direction).
    - **The setup.** Piecewise stretching. Early a ∝ t^(½) is kept, the middle exponent and late
      exponent are free, and so are the two switch redshifts.
    - **The data.** Pantheon+, light-element timing, CMB release, acoustic scale, and an age of at
      least 13.5 Gyr.
    - **Free fit.** Switch at z = 3016, middle t^0.639, switch at z = 0.93, late t^1.12. SN χ² is
      731; light elements at 213 s; CMB at 422 kyr; ℓ_A = 303; age 15.3 Gyr. Total misfit 739.
    - **Middle fixed at Golomb–Dickman, 0.624:** misfit 760, with SN χ² 721.
    - **Middle fixed at ⅔:** misfit 771.
    - **The direction.** Three eras. The first switch lands where the standard model's radiation
      to matter switch is (z ≈ 3400). The middle exponent sits between 0.624 and ⅔. The late era
      accelerates slightly: exponent above 1, faster than the newest period.
    - **All three exponents from the birth rule** (½, 0.624, 1), only the two switches fitted.
      - **Where the switches land.** z = 3844 and z = 2.78.
      - **What comes out.** Light elements at 225 s; CMB released at 420 kyr; ℓ_A = 305 (first
        peak ≈ 223); age 13.86 Gyr.
      - **The cost.** Supernovae stay at χ² 773 (coasting). Total misfit 784.
      - **What it says.** The birth rule's own exponents get the early universe and the age
        right; the first switch lands near the standard radiation-to-matter one (3400). Only the
        late era wants a little more than age¹.
  - **The lock's two kinds as contents** (`suite/lock_cosmology.py`).
    - **Radiation and matter.** Locked spins are radiation: their periods stretch, so their
      energy density goes as a⁻⁴. Wobbling spins are matter: their rest energy is held fixed, so
      their density goes as a⁻³.
    - **Friedmann from Pedro's pull.** The pull's speed factor, averaged over light moving every
      way, is exactly 2 (1.9999 numerically). That is GR's ρ + 3p = 2ρ. So the pull plus the lock
      gives Friedmann's acceleration equation.
    - **The standard history follows.** With unseen matter (ω_m = 0.143) and a constant Λ put in,
      it reproduces the standard model: switch at z = 3416, light elements at 205 s, CMB at
      371 kyr, ℓ_A = 301.9, age 13.78 Gyr, H₀ = 67.5, SN χ² = 685.
    - **Without unseen matter,** the switch is at z = 534.
    - **A Λ tied to the age diverges** at home.
  - **An observation, possibly numerology.** At a typical tick, the largest center coming home has
    period about age^0.624 (the Golomb–Dickman constant). The matter era stretches as age^(⅔). So
    the birth rule has three natural reaches, age^(½), age^0.624 and age¹. The standard cosmic
    eras have age^(½) (radiation), age^(⅔) (matter) and, today, H₀t₀ ≈ 1.
- **O5. Clocks.**
  - **The evidence.** Higher clocks run faster: GPS gains a net 38.6 μs/day, and atomic clocks
    33 cm apart differ.
  - **A candidate.** A clock is a spin whose rate the pull changes.
- **O6. Galaxy rotation.** It needs extra pull that grows with distance, or extra mass.
- **O7. Two linked spins.** The model must reach CHSH 2√2 through the instantaneous force,
  without signalling. Bell caps any local version at 2.
- **O8. Discreteness.** Atomic spectra need discrete energies.
- **O9. The weak and strong forces.** Their measurements demand:
  - **handedness.** A term that tells left from right, such as a spin–motion product with odd
    parity. Dot products cannot.
  - **length scales.** About 2.5 × 10⁻¹⁸ m for the weak force and about 1 fm for the strong.
    A power law has none.
  - **confinement.** A force that stops falling.
  - **particle kinds.** Something that lets particles change kind.

  One thing already matches: the nuclear force's spin dependence uses the same two projections
  as §2b (σ₁·σ₂ and (σ₁·n)(σ₂·n)).
