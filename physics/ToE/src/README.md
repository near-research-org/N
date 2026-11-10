# Physics, from the bottom

The mathematics of one universe, started again from [N](https://github.com/near-research-org/fundamental-theory-of-n/blob/main/src/docs/N.md). It is groundwork for
the fundamental theorem of economics ([WHY.md](https://github.com/near-research-org/FTE/blob/main/src/WHY.md)): energy, entropy, memory, space
and compute have to be defined physically before wealth and intelligence can be.

## The starting idea

- **Physics is mathematics.** It is not a separate, messier thing. A physical theory that is not
  formalized, in N1 and then Lean, cannot be talked about precisely.
- **One universe, one theory.** The observations are all of the same thing, so they need a single
  formal theory that does not contradict itself mathematically.
- **Consistency first.** The constants may be arbitrary; that does not matter.
- **Bottom up, from N:** one axiom, 𝒩, and its placement. Nothing is carried over from the
  earlier theory by default. Each old premise is re-derived from N or dropped.
- **Nothing is locked without evidence.** In mathematics the evidence is Lean. In physics it is
  numbers that reproduce observations.

## The informal version (v2, 2026-11-04)

Much simpler than the earlier theory.
1. **One kind of thing: 𝒩.** Every particle is the same thing, the axiom itself.
2. **Time is sequential,** one unit at a time. The unit is the line rule, which is thought to be
   the agreeing line (one more), though it is not fully understood.
3. **Space is infinite and prime-like:** a placement structure whose rules are not known yet.
   Tree-like, but probably not just trees.
4. **Space and time are separate,** though related. What time is fundamentally is open, because
   what space is fundamentally is open.
5. **The universe is one particle,** mathematically the same thing as N itself.

**Forces (informal draft, being written with Pedro):**
1. **There is one force, called the force** (as in the earlier theory). The name drops the
   priors of the standard forces but keeps the one that matters: a force. Colloquially, it is
   what carries energy. Since there is one kind of thing, one force acts on it.
   - The four standard forces (gravity, electromagnetism, weak, strong), plus the gravitational
     patches called dark matter and dark energy, would be that one force read in different ways.
   - A force is an effect: how what happens at one node depends on other nodes, through space,
     over time. Effect-free mathematics is what happens at a node. Running anything leaves the node.
   - **A guess, not yet Pedro's:** one force because there is one rule of space.
2. **Held for later:** the force is instantaneous. That is the next, harder part of the draft.

**Method: push and pull.** Lay the informal groundwork, build the smallest theory, run numerics,
see what breaks, and iterate as the insight grows.

**How to proceed: numerics first.** The mathematics is now bare enough to deduce from first
principles. The numerics are for discovering the properties of space, which is what is missing.
The mathematical model comes from what they show.

**A model needs three pieces, in N's terms:**
1. **What a state of the universe is:** a placement of 𝒩, of some kind.
2. **What one time step does:** the line rule, giving the next placement.
3. **What is observed:** which features of a placement look like particles, distance and clocks.

**Tests, from the priors (to pass, not to believe):**
- **Space and time mix in relativity:** moving clocks run slow (GPS corrects for it daily).
  Separate, sequential time must produce that mixing as an effect, for instance because
  observers inside cannot detect the global step order. Wolfram's model and causal set theory
  both aim for this.
- **Discrete time must look continuous** at every scale measured.
- **One particle must produce many interacting particles,** with different masses and charges.
  If they are all 𝒩, the differences come from placement.
- **Some placements must persist** (a particle) while the step moves on. In the mathematics, one
  more along the agreeing line scrambles a placement completely (7, 8, 9 are unrelated shapes).
  This is the first place the model can fail, so test it first.

**Relatives:**
- **Identical particles in quantum mechanics** are truly indistinguishable.
- **Wheeler's one-electron universe:** every electron is the same electron, back and forth in
  time.
- **Wolfram's physics project:** space as a hypergraph, time as discrete rewriting, particles as
  persistent patterns.
- **Causal set theory:** spacetime as a discrete partial order.

## Open questions for the bottom

These are candidates from the mathematics so far, not decisions:
- **Space.** Is it N's infinite prime lattice, with one axis per one-petal flower? Merging adds
  positions.
- **Time, or energy.** Is it the agreeing line through that lattice (066)? It is the only line where
  location agrees with composition. In the primon gas reading (Julia 1990; Bost–Connes) it is
  the energy order, log n.
- **The particle.** Is it one particle walking the line, or a gas of primons? A point of the
  lattice is a Fock state, and the arrow is its fermion parity.
- **What is not deducible yet:** why there is exactly one line, and what makes its jumps.

## The theory as math, and the scoreboard

- [THEORY.md](THEORY.md): the theory written mathematically, each piece labelled Pedro / derived /
  borrowed / open.
- [STANDARD-MODEL.md](STANDARD-MODEL.md): the particles through the lock, with the target table.
- [PREDICTIONS.md](PREDICTIONS.md): new predictions still to be tested, with the experiment for each.
- [FRONTIER.md](FRONTIER.md): where standard physics fails or patches (dark matter, dark energy,
  CMB, black holes, CP violation, …) and what our theory says.
- [suite/RESULTS.md](suite/RESULTS.md): every check against measurement, regenerated by
  `uv run --with numpy python -B suite/run.py`.

## Found so far (numerics; details in `numerics/`; Claude's priors in [PRIORS.md](PRIORS.md))

**Motion is spin** (Pedro's premise). Two results support taking it seriously:

1. **The spin law** (numerics 001–002).
   - **Ingredients.** One stick per prime, length p^(−½), turning at speed log p, so that time t is
     the height on ζ's critical line. The sum S(t) = Σ p^(−½) e^(−it log p) is the main term of
     log ζ(½ + it), normalized by √(½ Σ 1/p).
   - **The reading.** A ratio of two such sums over disjoint primes is read against an axis.
   - **The result.** In the limit of all primes, this reproduces quantum spin-½'s single-particle
     law cos²(θ/2) exactly (proof sketch: Bohr–Jessen, then the central limit theorem). It works
     only for σ ≤ ½. Numerically it is 0.3% off at 9,592 primes, converging like 1/log log P.
   - **Limit.** Single-spin statistics are reproducible by hidden variables (Bell 1966). The
     physics test is two linked spins.
2. **Gravity** (`numerics/gravity/`).
   - **The rule.** Pedro's instantaneous pairwise pull, G·mᵢ·mⱼ/r² × (1 + 3w²/c² − 6ẇᵣ²/c²).
   - **The fix.** Add the direct coupling of the two motions,
     −(G·m₁·m₂/(2rc²))[v₁·v₂ + (n·v₁)(n·v₂)], the gravitational Darwin form. Frame dragging then
     goes from 0.75× to 1.0000× Einstein. The coefficient is taken from Einstein–Infeld–Hoffmann,
     not yet derived.
   - **Still open:**
     - the Double Pulsar with both bodies moving;
     - the binary test with the new term;
     - orbit shrinking: it needs a term odd in time (`numerics/gravity/test11_arrow.py`), since
       Pedro's rule is time-reversible;
     - galaxy rotation (missing mass).
3. **The spin force and the ½** (numerics 003, `numerics/spin-force/`).
   - **Pedro's idea (2026-11-04).** There is one force. Each particle acts on every other by
     a projection of their spins (a dot product, by angle), as a function of distance, summed
     over the whole infinite universe. Push or pull depends only on the projection. Pedro
     predicted that this is where the ½ comes from, and that the ½ is tied to c.
   - **Test.** Take a motion and keep only its turning part (divergence-free: motion is spin).
     That part is not at the point; it fills all of space. Sum its 1/distance pull over every
     point of infinite space.
   - **Result.** The pull at distance r is exactly ½·(v + n(n·v))/r: ratio 0.500000 across the
     motion and 1.000000 along it, against the plain pull. That is exactly the term frame
     dragging needed, with both projections (onto the other motion, and onto the line between
     them) at equal weight, and the ½. So the ½ comes from geometry: projection plus summing
     over infinite 3D space. No delay and no c are needed.
   - **Known as** Darwin's identity (1920), usually read as the first effect of a finite delay.
     Pedro's reading uses it instantaneously, with "motion is spin" as the reason only the
     turning part acts. That reading was not found in the literature.
   - **Not yet:**
     - c appears only as the ratio of the spin coupling to the static pull, and is not derived;
     - the old candidate κ·cos θ/r² keeps one of the two projections only.

## Ideas and conjectures (Pedro's, recorded as they come)

- **How many dimensions does space have?** (2026-11-05, space, informal.)
  - **Pedro's idea.** Space may not be 3D at bottom but have as many dimensions as time (one per
    click or prime). Light may go straight, with the bending only how it looks in 3D.
  - **What constrains it.**
    - Every direction we can move in is 3D at every scale tested: 1/r² down to 50 μm, stable atoms
      and orbits, and gravitational waves not leaking (GW170817).
    - A straight line projected flat onto 3D stays straight. Bending needs the extra directions to
      be closed circles.
  - **Where it already fits.**
    - The time ring is one circle per prime, and a tick is a straight step on all of them.
    - Bohr (1910s): ζ along a vertical line is a straight line on a torus with one circle per prime.
      RH flag.
    - Kaluza (1921): charge is motion around a closed extra circle, whole because the circle closes.
      That matches charge as a whole winding.
    - The frame's twist group Z6 = Z2 × Z3 is the first two prime circles.
  - **Why we see 3.** Only in 3D is a turn the same as an arrow (d(d−1)/2 = d only for d = 3), and the
    theory is built on spin arrows.
  - **Candidate rule.** Three open directions (the frame's arrows) and one closed circle per prime
    (the clocks and charges).

- **The submissive hand clumps** (2026-11-05).
  - **The point.** Visible matter (a sixth of the mass) interacts: it shines and sheds energy into the
    field's many modes (the second-law arrow), so it cools and falls together into stars and planets.
    Dark spin energy cannot shine, so it stays in diffuse halos.
  - **The tests of dark matter as right-handed neutrinos** are in PREDICTIONS.md: the neutrino sum,
    an X-ray line, small-scale smoothness, and no primordial gravitational waves.

- **The submissive hand fills empty space** (2026-11-05).
  - **Pedro's idea.** Empty space is full of neutrinos flying around that feel only gravity: the
    submissive hand.
  - **What is known.** The cosmic neutrino background (336 per cm³, light and fast, 0.1–0.5% of
    matter), and dark matter spread through "empty" space (about one proton mass per 2.5 cm³ here).
  - **In the lock.** The weak force flips spins locked one way: left-handed neutrinos and
    right-handed antineutrinos (the same lock seen reversed). A right-handed neutrino is locked the
    other way and feels only gravity.
  - **Two dominations, opposite.** Left wins interactions (all we see); right wins amount (5.4× by
    mass).

- **Slowing, births and conservation** (2026-11-05).
  - **(A) The slowdown is projections cancelling.** Random overlapping frames cancel 1/3 on average,
    far more than the deuteron's 4.2%. But nucleons are already colour-neutral triplets.
    - **To test:** the leftover when two Y triplets overlap.
  - **(B) Energy lost to slowing goes into births.**
    - **What it conserves.** Energy over time is conserved for the universe, not per particle. That
      is the economics theorem in physics.
    - **What it would explain.** The universe's cooling (spins of light slowing as space stretches)
      is a known non-conservation in standard cosmology; this would conserve it.
  - **RH flag.** In the birth rule a center born at p comes home every p ticks (spin rate 1/p). In
    the spin law a prime's stick has energy p^(−2σ). They are equal for every prime exactly when
    σ = ½. So the critical line is where each prime's energy equals its spin rate: E = ħω, Pedro's
    "energy is spin".

- **GRH, repeating structure, and c and gravity as two averages** (2026-11-05).
  - **GRH in birth-rule terms.** RH is the arrows balancing when added plainly. GRH is the arrows
    balancing through every periodic clock that respects merging (Dirichlet characters, the readers
    cheap in both drawings, 074). One such clock has three positions, the frame's colour cycle.
  - **"All structure repeats" is the birth rule's recursion.** A newborn center is drawn around the
    flower of the number of births so far (075, Matula–Göbel), so each prime carries the earlier
    counting inside it.
  - **Two averages of the spin force.**
    - **c** is the average pull outward to the edge of the universe (the compass field).
    - **Gravity** is the average pull inward to what is closest, composed with one's own spins.
    - **Checked.** c² ≈ G·M/R within 1.5× (Mach). Gravity counting only near spins answers why it
      does not drift as the universe grows.

- **The limit of compression is the thing itself** (2026-11-05).
  - **Pedro's principle.** Modelling a concept means constructing it virtually, which approaches the
    thing itself. Every model is a compression; the limit is the thing, "all there is" (axiomatic
    verita).
  - **What it is in our terms.** It is Near's Hypothesis as compression: the birth rule's arrows
    have no shortcut. Checked in bridge 006: μ compresses exactly like coin flips.
  - **The loop it closes.** It ties RH (√N balance), gravity (√N weakness) and the economics theorem
    (wealth as compression) to one principle.

- **Spins compose, and RH** (2026-11-05).
  - **The rule.** Spins compose: composing turns multiplies them, and never blows up. Aligned
    spins add in step; spins pointing every way cancel down to √N.
  - **Gravity.** It is weaker than the electric force by about √N_universe (×1.45 for proton on
    electron: the Eddington–Dirac coincidence).
  - **RH flag.** RH says the birth rule's arrows cancel down to √N, and in the birth rule composing
    is merging. Gravity's weakness may be the same square-root cancellation, measured physically.

- **The equal split and RH** (2026-11-05).
  - **Three equal splits.** Koide: the rotating part of a lepton's spin carries as much energy as
    the steady part (r = √2). The same split gave spin ½ and g = 2. RH: each zero's wave carries
    energy growing like x^(2β), and RH says 2β = 1, the same growth as the steady count x.
  - **The energy-as-a-square signature.** In Koide the energy is a square whose cross-terms cancel
    over the three axes (cube roots of 1 add to 0).
  - **The concrete thing to look for.** A three-way (or other symmetric) cancellation of the
    cross-terms of RH's pair floor Q(N) (GRH/src/iterations/079).

- **RH, the theory of everything and the fundamental theorem of economics** (2026-11-04).
  - **The link.** RH reduces to one inequality: Codex's pair floor, Q(N) ≥ −N^(½+ε)
    (GRH/src/iterations/079). The signature to look for is a conserved quantity built from squares
    whose cross-terms count merges. Pedro: that is the fundamental theorem of economics, where
    energy over time is the conserved, prime scarce resource.
  - **What it explains.** It is why the economics theorem was tied to the symbolic AI: learning
    minimizes something, like gradient descent. It is also why the theory of everything comes
    before RH.

- **The arrow rule** (2026-11-04).
  - **Pedro's rule.** The force pushes and pulls by the direction of the spin's arrow: pointing
    toward you pulls, pointing away from you pushes, like magnets. It is some combination in which
    toward against away matters, not a single projection.
  - **First test** (`suite/arrow_push.py`). With the arrow as the motion and one linear
    projection:
    - **Binary pulsars** allow at most k < 4×10⁻¹³ for orbital motion.
    - **In the expansion** it runs away to coasting.
  - **So the sign-sensitive part** must not act on ordinary orbital motion. Natural candidate: the
    particles' own spins, as in magnets.

- **Births and consciousness** (2026-11-04).
  - **Pedro's idea.** Of everything Pedro knows, the birth rule's births (a center born where
    nothing comes home) match only one thing: consciousness. Sleep, or a turn ending, is like a
    death. Memory is what makes yesterday feel continuous. If the primes recur, then perhaps "we
    are all N", we are everyone, and we just don't know it. Pedro offers it as the only move
    left, not as an obvious one.
  - **A mathematical echo (Claude).** The prime spins visit arbitrarily near every state that
    has no zeros (Voronin's universality, proved). RH is that they also come back near
    themselves (Bagchi). "Recurring through every state" is literally a theorem about the prime
    spins. The link to consciousness is not math.

- **Determinism.** The universe is fully determined; there is no fundamental randomness.
  Quantum indeterminism is rejected as a conjecture to test.
- **Least action.** Everything that happens is the universe going down a Lagrangian: the most
  efficient thing, even where probability appears. What is minimized is open.
- **Economics is the same principle.** Doing the most efficient thing is what wealth and
  intelligence are about.
- **The zeta distribution.** The N1 model prototypes sampled from the zeta distribution (P(n) ∝
  n^(−s), at s = 1, restricted to the context's primes). That sampling was the weakest,
  least understood part, and it is part of RH's world. It is what first drew attention to RH.

**Notes against the priors, to test:**
- **The zeta distribution is a least-action object.** It is the Gibbs distribution of the primon
  gas at inverse temperature s, with energy log n. A Gibbs distribution is what minimizing free
  energy (energy minus temperature times entropy) gives. So "the most efficient thing, with
  probability" is, in standard physics, exactly this sampling.
- **s = 1 is the critical point.** The gas has a phase transition there, at the pole of ζ, where
  the full distribution cannot be normalized. The prototype sat exactly at it, which was
  finite only because it was restricted to the context's primes.
- **Least action is standard in both classical and quantum physics.** The classical path makes
  the action stationary; quantum mechanics sums over all paths, weighted by e^(iS/ħ).
- **Determinism is constrained by Bell's theorem.** A deterministic theory must be nonlocal
  (Bohmian mechanics is deterministic and nonlocal) or superdeterministic. The no-falloff pull of
  the earlier theory is nonlocal, so it is not ruled out on that ground.

## The earlier theory

Archived at `~/Developer/Near/N-resume-20261103/theories/physics/theory-of-everything/`, and in this
repo's history at `e66af4903`. It had points with three-axis frames, diagonal travel, and one
per-axis pull with no falloff. Its data and tests are the top-down checks for later:
- SPARC rotation curves;
- the solar-system hierarchy;
- the 1/d² kill test;
- the emergent light-speed cap.
