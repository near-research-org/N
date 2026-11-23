# The model, simplified

Pedro, 2026-11-05: three components, taken in order. **Time** first, then **space** (particle
positions), then **force** (the most complex, last). THEORY.md and the suite remain the long
working record; this document is the simplified model they should follow from.

## 1. Time (locked: Pedro's intent, 2026-11-05)

- **The unit is the tick.** A tick is +1, and ticks are universal: time itself never dilates. What
  runs slow is a clock, a spin loop (THEORY.md 3.5).
- **Time is a ring, with no beginning and no end** [Pedro].
  - **The birth rule's form.** Every center is a gear with its own period. Any finite set of gears
    cycles exactly: the gears up to 7 realign every 210 ticks.
  - **All of them together** form one compact ring that closes on itself: the profinite integers
    Ẑ, time read as every gear's position at once. Ticking (+1) never runs off an edge.
- **Recursion** [Pedro: "this universe is a petal, and so is every other, and so is the universe
  containing itself"]. The whole ring splits exactly into one petal ring per prime (Chinese
  remainder theorem), and each splits the same way.
- **The universe never started.**
  - **One special point.** It is home, where every gear is aligned. The birth rule's "first tick" is
    where counting starts, at home, not the start of time.
  - **Births are measured from home.**
- **Recurrence.** Finite sets of gears repeat exactly. The whole never repeats exactly, but returns
  arbitrarily close infinitely often. This is the recurrence of GRH/src/iterations/071.
- **Where RH lives.** RH is a statement about the balance at home: the one point of the ring
  where everything is aligned.

- **It is isomorphic axiomata.** Each petal ring is a smaller copy of the whole, and the whole
  contains itself (N.md: 𝒩 is its own isomorph).
- **Home is the Big Bang** [Pedro]: the petal we are on began there.
- **The ring involves every prime** [Pedro].
  - **Every finite level cycles exactly:** gears up to 7 every 210 ticks, up to 13 every 30,030, up
    to 29 every 6.5×10⁹, up to 229 about every 10⁹⁹.
  - **The whole never closes exactly.** Exact alignment of all gears happens only at home.
  - **Any chosen level of detail returns forever.** So the universe cycles at every level one can
    name, never at all at once.
- **The clock.**
  - **The age.** The standard model gets the age (13.8 Gyr) by running the expansion back,
    checked by the oldest stars, stellar radioactive dating and white-dwarf cooling.
  - **Temperature.** Early on, temperature is the clock.
  - **In the model** temperature is the average spin rate of light (locked spins), slowing as the
    universe ages.
- **The arrow of time is the drift away from home.** Every tick since the Big Bang carries the gears
  further out of step: the second law, and the cooling. No extra rule is needed.
- **There is one "now" for the whole universe.** Ticks are global and the force is instantaneous.
  What relativity sees as clocks disagreeing is clocks (spin loops) running slower, not time.
- **The open piece: two readings of time.**
  - **Ticks:** counting, +1; gear p comes home every p ticks.
  - **Turning:** the phase clock; prime p's stick turns at speed log p. This is RH's time τ and every
    particle's de Broglie clock.
  - **They are the two drawings,** counting and merging. RH lives where they meet (076: carry the
    balance from tick-time to scale-time). The sequential part of RH is how turning time is made of
    ticks.
- **Time is energy** [Pedro]: the conserved energy is the rate of the unit of time, which cannot be
  destroyed.
  - **Noether's theorem.** Energy is what time's sameness conserves, and with E = ħω energy is a rate.
  - **The conserved rates in tick time** are the gears' fractions a/q.
  - **In turning time** they are the heights of ζ's zeros (Hilbert–Pólya).
  - **RH flag.** "The energy of time cannot be destroyed", in turning time, is RH (076: the walk is
    conservative in scale-time).
- **Time has two true directions** [Pedro, 2026-11-05: "growing is a way of time"].
  - **Ticking (+1):** counting, the ring turning.
  - **Growing (×):** composing, things coming together. In the universe this looks gravity-like; in
    mathematics it is how theorems connect.
  - **In the model,** growing is a true time, so energy is conserved along it (Noether). Conserved
    energy in growing (turning) time is RH (076), so the model asserts RH.
  - **In mathematics,** the birth rule is defined by ticking alone, and growing is not an exact symmetry
    of it on its face (a special start, 1; births do not map to births under scaling). The precise
    statement: **RH ⇔ the birth rule is consistent with growing being a true time.** RH is the
    condition for the two times to coexist.
- **Time relative to the observer** [Pedro]. Each natural n is a petal with its own clock (it comes
  home every n ticks): clocks differ by size, time does not, and space is untouched. Animals follow
  this (Kleiber: metabolic clocks slow as mass^(−1/4)).
  - **The tension.** In tick time bigger is slower (1/n). In turning time and in the mass rule
    bigger is faster (log p; mass is spin rate).
  - **Reading.** The tick clock counts how often you come home; the turning clock measures how much
    you have grown.
- **Tick length is force-derived** [Pedro]: the rate of births is the rate of energy loss, so it is
  set by the force. Deferred to section 3.
- **Open: how long a tick is.** If one tick were the Planck time, the age is about 10⁶¹ ticks.
  Then every gear up to about 140 has realigned at least once since home, and larger ones not
  yet.

### What locking time implies for the rest

1. **Cosmic expansion is growing time.**
   - **What expansion is.** The universe growing in scale is the second true direction of time
     itself, not an effect of the force.
   - **What the eras measure.** The eras' laws measured in the suite are the conversion rate
     between the two times, d(log size)/d(log age): ½ early, about 0.63 in the middle, about 1.1
     late (FIT, `suite/cosmology_fit.py`).
   - **So cosmology meets RH.** The expansion history and RH's scale-transfer (counting into
     growing) are the same question.
2. **The ring is mirror-symmetric around home.** Tick −n has every gear at minus its position at
   tick n, so the universe before the Big Bang is our mirror image.
   - **A known proposal with the same structure:** the CPT-symmetric universe (Boyle, Finn and Turok,
     2018).
   - **What it predicts:**
     - dark matter is a right-handed neutrino, which is our reversed-hand dark spin;
     - the lightest neutrino is massless, and the sum is 58.7 meV. Ours is 0.36 meV and 59.1 meV,
       the same within any planned measurement.
   - **Matter and antimatter.** Our side's hand is the first spin after home; the mirror side has
     the reversed hand. The whole is balanced, with matter on our half.
3. **Births are first homecomings.** Every gear exists on the ring always; "born at p" is the first
   tick after home where gear p comes home alone. Nothing appears from nowhere, and there is no
   center in space.
4. **The arrow points away from home on both sides,** as the second law requires. Finite petals
   (orbits, spins) repeat exactly; the infinite whole never does. That matches `suite/arrow.py`:
   few field modes return their energy, many never do.
5. **Temperature measures growing time; age measures ticking.** Light's average spin falls as the
   universe grows (T ∝ 1/size), so the CMB's temperature is a clock of growing time. The relation
   between temperature and age is the expansion law.
6. **Gears not yet home are the CMB's largest scales.** Modes too slow to have completed a cycle
   since home are frozen. The acoustic peaks are a census of which modes had completed half a
   cycle, one, one and a half, by the CMB's release.
7. **Light keeps its energy globally** [Pedro]: the spin force slows the photon locally, and nothing
   is lost overall. Energy conservation along ticking (Noether) holds, and births need not absorb
   anything.
8. **The mirror and analytic continuation** [Pedro]. The prime sum converges only on one side
   (σ > 1), the forward half. Analytic continuation reads the same universe on the mirror side, through
   ζ's mirror s ↔ 1 − s. The critical line ½ is the mirror plane where the halves meet, like home on
   the ring; RH puts every zero on it.
9. **Why only left-handed neutrinos are seen.** A neutrino feels only the weak force (and gravity),
   and the weak force touches only left-handed neutrinos (and right-handed antineutrinos, which reactors
   detect). A right-handed neutrino feels only gravity: undetectable, "sterile". That is why it is a dark
   matter candidate, our spin outside the left lock. In the mirror half the domination is reversed.

**Inconsistencies this fixes.**
- **THEORY.md said "time t ∈ ℝ".** It is ticks on a ring with two directions.
- **"A first tick"** (THEORY O4b, FRONTIER) is home, not a start.
- **"Finite contents" was never finite space.** What is finite is the reach of influence since home
  (c × age).

10. **Particles differ by their time circles** [Pedro, 2026-11-05]. The infinitely many dimensions
    are time's: one circle per prime. Every particle is a point in space. What makes them differ is
    which time circles they wind around, and how. In standard physics a charge is a phase, and a
    phase is a clock, so the charges are clocks too. This follows from the ring as locked; time does
    not change.

**Deferred to space and force** [Pedro]. In tick time bigger is slower (gear n every n ticks); in
growing time and the mass rule bigger is faster (log p; mass is spin rate).

**Scored against the checker** (2026-11-05). Every observation that tests time alone passes: T(z),
moving clocks (Ives–Stilwell), the number of neutrino kinds. Observations that mix time with motion
or a pull (the fast muons, the Double Pulsar's clocks) wait on space and force, so time stays
locked as it is.

**Clocks in a pull: derived** (2026-11-05, suite/clocks_pull.py).
- **The weight of a held loop.** A loop is motion at c, which weighs 2× its energy like light,
  minus its hold's tension, which weighs −1×. For anything static and held together the pressures
  cancel (von Laue), so the loop weighs exactly its energy, whatever it is made of. That is the
  equivalence principle (MICROSCOPE).
- **The clock.** Lowering it takes out work equal to its energy times the pull's share. Since time
  is energy, the clock seen from above runs slower by that share (Einstein 1911).
- **The numbers.** GPS +38.5 μs/day (+38.6 built in), Pound–Rebka, and the Double Pulsar's
  Einstein delay all pass.
- **What it rests on.** The pull weighs ρ + 3p, which is shown for light and assumed for the hold's
  tension.
- **Rulers.** They then shrink by the same share. Below is the earlier statement of the gap.

**Clocks in a pull: the first question of space (earlier).**
- **The split.** Light passing a mass slows by twice the pull's strength (2Φ, the factor 2 in light
  bending and the Shapiro delay). A clock is a loop, and its rate is loop speed ÷ loop size. If the loop
  shrinks by Φ as well, the clock slows by 2Φ − Φ = Φ, which is gravitational redshift. Measured, for
  GPS: +45.7 μs/day from height, minus 7.2 for speed, giving +38.5 μs/day.
- **The rule needed.** So light's slowing splits equally: half shows as clocks (time), half as rulers
  (space). Why a loop shrinks by exactly Φ in a pull is a rule of space.
- **RH flag.** This is another equal split, between the two sides of one slowing, like the critical
  line's ½.

## 2. Space (locked: Pedro's intent, 2026-11-05)

**Locked.**
- **Directions.** Three open directions: the turning parts of the quaternions.
- **No origin.** Each observer is their own centre.
- **Size.** Infinite, with every force's reach bounded by time.
- **Points.** A point is an arrow and holds nothing.
- **Things never hit.** Fermions exclude (no repeated petals), and close spins slow and push.
- **One flower.** Everything is one flower; births are new leaves on it.
- **Home was everywhere at once,** so the start was even.
- **The infinitely many dimensions are time's prime circles,** not space's.
- **The maths:** [space/](space/README.md), Lean-checked.

**Notes and tests** (2026-11-05).

**Pedro's summary, as it stands.**
- **Size.** Space has three directions, no origin, and is infinite: measured flat to 0.2%, so it
  is consistent with infinite.
- **The origin.** Each observer is their own centre. Their horizon is centred on them.
- **Reach.** A force's reach is bounded by time: nothing is felt from beyond c × age.
- **Born bounded.** What is bounded is how things are born and composed, in time (the hierarchy's
  room runs out after four levels).
- **One particle?** Everything is one flower: every tick's flower is built from the lone first centre,
  and every petal is a copy of an earlier flower. So all electrons being identical is expected
  (compare Wheeler's one-electron universe).
- **Births** are new leaves on existing flowers: new things sprout from what is already there.
- **Points.** A point is an arrow, the spins' components, and holds nothing. No region is empty of
  jiggle and dark spins.
- **Sharing a place.** Two of the same fermion never share a state, because repeated petals are
  excluded (μ = 0: Pauli). Bosons can pile up. Things do not hit: nothing passes between them, and
  close spins slow and push (the spin force). An s-state electron sits on the proton without hitting it.
- **Smallest length and time.** Planck: 1.6e-35 m and 5.4e-44 s, from G, ħ and c. The hierarchy
  puts the proton's loop at exactly √(2¹²⁷ + 136) ≈ 2^63.5 Planck lengths. How long a tick is
  stays open.
- **The even start and its ripples** [Pedro: why 1 in 100,000?].
  - **In the standard model** the ripple size is put in (A_s, one of six inputs).
  - **In ours.** Home is every clock aligned, everywhere at once, so the start is even because
    everything began at home. The ripples are how far it had drifted by the CMB's release.
  - **The horizon puzzle.** Regions that never touched have the same temperature. Here that needs no
    contact: the link is in time, as for linked spins.
  - **Same at every size** (suite/ripples.py, RH flag). The births' sign wobble M(x)/√x has equal
    power at every size up to 10⁸: fitted tilt −0.005, scatter about ±0.05. The CMB ripples are
    nearly equal at every size too (tilt −0.035 ± 0.004). Equal power at every size is the √N law,
    i.e. RH.
- **How long a tick is** (suite/tick.py).
  - **What can be measured.** Only ratios, since every clock is a loop.
  - **The age in ticks.** Planck 2^202.3; proton loop 2^138.8; electron loop 2^127.99, which is
    2^128 to 0.7%.
  - **Not evidence.** The age grows, three units were tried, and Dicke's argument (we exist while
    stars burn) already puts the age near this size. Still open.
- **The age in electron ticks** (suite/age128.py).
  - **2^128 alone.** 2^128 electron ticks = 13.889 Gyr against 13.787 ± 0.020 (+0.74%, 5σ; reached in
    102 Myr). Some particle's tick lands that close to a power of 2 about 24% of the time across 13
    candidates, so this alone is not evidence.
  - **The cleaner form.** age = 2 × electron tick × gravity's weakness (ħc/G m_p²) = 13.822 Gyr
    (+0.25%, 1.7σ). With the standard expansion shape it gives H0 = 67.28 (Planck 67.36 ± 0.54;
    SH0ES 73.0). It sides with Planck in the Hubble tension.
  - **The catch.** It can hold only now. If it always held, G would fall by 7e-11 a year, and the
    Moon's orbit allows < 1e-13. So it is either a coincidence of "now", or "now" is special. Open.
- **The reach and the ripples' tilt** (suite/ripples_reach.py). Within the deciding reach the
  wobble's tilt is −0.001 ± 0.015 (plain: −0.005 ± 0.014). The reach adds a fading correction, not a
  steady tilt. The CMB's −0.035 is 2σ away. Not matched.
- **Why 3, and colour's 8** (suite/algebra.py: theorems checked to 1e-13).
  - **The clean number systems.** Only systems of size 1, 2, 4, 8 keep lengths when multiplying, and
    cross products exist only in 3 and 7 directions.
  - **Space.** The quaternions' symmetries are exactly turning in 3D.
  - **Colour.** The octonions' symmetries that keep one unit fixed are 8, acting on the other six as
    3 complex directions: SU(3).
  - **The weak count.** Keeping a quaternion part fixed leaves 3.
  - **Cross products and force** (suite/cross.py). The turning parts of forces need an axis at right
    angles to two directions: magnetism (v × B), spin precession, frame dragging. A blind search from
    random starts finds a cross product only in 3 and 7 directions (mismatch 1e-15), and none in
    2, 4, 5, 6 or 8.
    - **Space.** Turning forces as arrows need the 3.
    - **Colour.** The 7 is the octonions'; colour's 8 keep it with one direction fixed.
    - **The dot product.** The magnet rule's projections use it, and it exists in any number of
      directions; the cross product is what picks 3.
  - **Status.** Not a coincidence but theorems. Why nature uses them is still put in.
- **Three open directions, from the first prime.**
  - **The idea.** A spin ½ (the 2-circle) can point anywhere on a sphere. The directions it can point
    in form exactly 3D space: 2² − 1 = 3. Space is what the simplest spin can point at, like von
    Weizsäcker's "ur" alternatives (1950s).
  - **The same count for the next primes.** p² − 1 gives 8 for the 3-circle (the 8 gluons) and 24 for
    the 5-circle (SU(5), grand unification).
  - **The 5-circle.** It is not seen: it would let quarks become leptons (proton decay). So it would
    have to be closed tight, at the scale where the forces' strengths nearly meet (~10¹⁶ GeV).
  - **Caution.** This is a pattern so far, not a derivation. In SU(5) the 5 is 3 + 2 (colour plus
    the weak pair), so the next prime may be a coincidence.
- **Strengths from the first prime** (combinatorial hierarchy, Parker-Rhodes and Bastin, 1961).
  - **The levels.** Start from 2 and repeat 2ⁿ − 1: 3, 7, 127, then 2¹²⁷ − 1. The hierarchy stops after
    four levels.
  - **The sums.** 3 + 7 + 127 = 137 (1/α = 137.036), and adding 2¹²⁷ − 1 gives 1.701e38
    (ħc/G m_p² = 1.693e38). Nothing is fitted.
  - **A fixed count for gravity.** It would hold G steady, which closes the drift worry.
  - **Status.** Long regarded as numerology for lack of a mechanism. Its first level is 2² − 1 = 3,
    the directions of space. Suite row; PARTIAL.
  - **The mechanism tried** (suite/hierarchy.py).
    - **Composing.** Spins compose by multiplying signs, which is adding mod 2. A closed set of spins
      gets an operator, and the operators are the next level's spins.
    - **Built explicitly.** Levels 3, 7 and 127 are each found in full. 2¹²⁷ − 1 has no room
      (65536), so it stops.
    - **The start.** Starting with 2 spins is forced: 1 never grows, and 3 or more stop after two levels.
    - **Look elsewhere.** It is 1 of 54 similar constructions to hit both numbers.
  - **The 0.036** (suite/alpha_correction.py).
    - **The 1989 fix.** Noyes and McGoveran's 137/(1 − 1/(30·127)) = 137.035967. That is 2 parts in
      10 million from the measured value, but 1000–3000σ off as an exact law.
    - **Look elsewhere.** It is the only one of 222 same-shape formulas to land that close; the chance
      is about 3%. Not evidence.
    - **The precision measurements.** The two recoil measurements of α (Cs 2018, Rb 2020) disagree by
      5.4σ, a gap 200× finer than the formula's miss.
    - **The right route.** An exact law must reach 10⁻¹⁰, so the 0.036 has to come from a mechanism,
      most likely the far universe's jiggle that already gives the Lamb shift (1%).
    - **Noted.** 1/α at the Z mass is 127.95, near the third level's 127.
- **The 5-circle as SU(5) fails** (suite/running.py). The measured strengths come closest at
  2.4e14 GeV, where the proton would decay in ~2e29 years against > 2.4e34. So the 5 in SU(5) is 3 + 2,
  and p² − 1 holds for 2 and 3 only.
- **Running strengths, checked** (suite/running.py, suite/patterns_check.py).
  - **137.** The electron's jiggle accounts for the 0.036 if 137 is the count at Q* = 1.429 m_e.
    - **√2 is out.** The next order can move Q* by about 0.6% at most, and √2 lies outside that band.
    - **Chance.** Three simple fractions land inside the band (10/7, 23/16, 27/19). This is what
      "easily by chance" means.
  - **127 is bookkeeping.** The two standard conventions put 1/α = 127 at 178 GeV and at 320 GeV
    respectively. Only the low-energy α is convention-free.
- **The hierarchy as an exact law fails without corrections.**
  - **G.** The hierarchy gives G 0.49% low, 216σ off. 137 is 1.7 million σ off.
  - **The corrections.** Both counts are bare numbers that need one: electricity +0.026%, gravity
    −0.49%, with opposite signs.
  - **The nucleon.** The hierarchy's nucleon is 936.0 MeV, and the proton is 2.28 MeV heavier.
  - **What would settle it.** Deriving those corrections; statistics cannot.
  - **First tries** (suite/corrections.py).
    - **Electricity.** If 137 is the bare count at the electron's own loop (m_e), the jiggle supplies
      53% of the 0.036. At pair creation (2 m_e) it supplies 171%. So it is the right size and kind,
      but no natural scale picks the exact amount yet.
    - **Gravity.** Random composition is far too small. Its −0.49% is exactly the proton weighing
      2.28 MeV more than the hierarchy's nucleon, so it reduces to the proton-mass blocker (inside
      hadrons).
- **The wider coincidence test** (suite/hierarchy2.py). Of 308 rules of the same kind, only
  2ⁿ − 1 from 2 hits both numbers.
  - **A priori odds.** About 1.6e-7 for one construction, and ~5e-5 across all 308.
  - **The mass.** The gravity number fits the proton (0.49%), the neutron (0.77%) and the atomic
    mass unit (0.96%): the nucleon scale, not one particle.
  - **The proton mass from G and 2 alone:** m_Planck/√(2¹²⁷ + 136) = 936.0 MeV (938.3).
  - **Lean.** hierarchy/Hierarchy.lean checks the counting: 2ⁿ − 1, levels 3, 7, 127, no room for
    2¹²⁷ − 1, and every start of 3 or more stopping at its second level.
- **The 2-circle's double duty.** Space's three directions and the weak force's three carriers both
  come from the 2-circle. Turning in space uses both hands; the weak flip uses only the left lock. So
  the two may be the two halves of the same 2-circle structure (left and right). Open.
- **Linked spins** (suite/chsh.py). One shared frame in one universal now gives S = 2√2 with no
  usable signal. Instructions carried on any number of circles stay ≤ 2. The link is in time, not
  space. Suite row PASS*, with the collapse step put in.
- **The number worlds are time's prime circles** [Pedro asked: other universes?].
  - **The theorem.** Each prime has its own complete arithmetic, the p-adic numbers (Ostrowski: those
    and the ordinary size are all the ways to measure numbers).
  - **Our ring.** The locked time ring is exactly their product: Ẑ = ∏ ℤ_p (Chinese remainder). So the
    other number worlds are not other universes but the prime circles of our own time, each with its
    tower p, p², p³…
  - **Space.** It is the ordinary size, the "prime at infinity".
  - **The adeles.** Time (all p) × space (the real line) is the adele ring, and Tate (1950) wrote ζ as
    one integral over it. The real factor is what makes ζ's mirror (s ↔ 1 − s) work. RH flag: RH
    concerns time's circles and space together, and GRH is the same with the circles twisted by a
    pattern mod q.
- **The observer** [Pedro]. A particle sees the directions its own arrows can point. That is the
  same statement as above, seen from inside. The hint that there is more than 3D: linked spins'
  correlations (CHSH, 2√2) cannot come from 3D alone.

## 3. Force (locked: Pedro's intent, 2026-11-05)

**Locked**, as Pedro stated it. The maths: [force/](force/README.md), Lean-checked.

**The force rule as a function of time (N 092/093, 2026-11-06).** Details in
[force/](force/README.md).
- **F1, conservation:** kernel-checked per finite clock.
- **F2a, a clock is a circle:** now a theorem from S1 + F1 + S3, no longer an axiom.
- **F2b:** the ambient 3 is the force's torque axis.
- **F3, no focusing:** a paper theorem for finite clocks. **Open for growing time,** as are the
  R-rules.
- **Effect on this model.** The lock's moving-clock premises ("a clock is the wobble loop", "a spin
  has unit size") now follow from F1 + F2a. No predicted number changes. The bound-state sector
  stays blocked on F3 and the R-rules.
1. **One force, the spin force.** Nothing makes gravity, charge, the strong force and the weak force
   different. They are the same arrows, projected (dot) and crossed (cross), seen in different
   settings.
2. **No pull between two things; a pull from everything.** The force on a spin is an integral over
   every spin within reach, the whole sphere (as in O4b′). c is its outward average to the edge, and
   gravity its inward average to what is closest. A "pair" force is only the part of that integral
   that two nearby things do not cancel.
3. **Instant, within reach of the edge.** Nothing travels at c to carry it. What detectors see at c
   is a particle (a locked spin), not the force.
4. **A spin is a vector of unit size, and it is momentum.** It is composed of spins on the
   quaternion axes, and it rolls. It does not need to feel its own force to move: rolling is what it
   is.
5. **Short range is a switch, not a fade.** Turn around in the force and it goes away: when arrows
   stop facing each other, the projection drops out. The weak and nuclear forces' short reach is
   that switch.
6. **Push and turn** are the projection and the cross product of the same arrows.

- **Clarified.** The 1/r² is the sphere's own geometry, part of the integral. The switch is locking.

**First tests of the statement** (suite/force_integral.py).
- **The whole sky.** Each spin's reach is centred on itself, so an even background cancels for
  every spin, not just one at a centre (net 3e-16). The outward average gives c² ≈ 2πGρ(c·age)²,
  ratio 0.68.
- **Clumps.** What is left between clumps falls as d^−1.997, Newton's 1/r². The spin term on top
  reproduces the gravity passes already in the suite.
- **The switch.** Two spins pull through their arrows' projection only while locked. Locking holds
  while the coupling, falling as 1/r³ (magnet rule), beats their rhythm difference (Adler). Past
  that the arrows turn against each other and the projection averages to exactly zero: a step.
  - **The jiggle.** It smooths the step into a tail, so the measured smooth pion tail of the nuclear
    force is not a contradiction. Its exact shape is not settled.
- **The W's reach as a locking distance fails** (suite/switch_ranges.py). With the couplings and mass
  differences the theory already has, the weak switch lands 17–29× too far out: it would need a 12 GeV
  rhythm difference, and none exists. The nuclear switch lands at 0.8–5 fm depending on which
  difference is used, bracketing the measured 1.4 fm. So the short-range mechanism stands, but the
  W/Z masses are not simply locking distances. Open.

**What locking time and space already implied** (2026-11-05, before Pedro's statement).

1. **One force: the spin force.**
   - **Projections** (dot products: the magnet rule, Pedro's pull's speed factor) work in any number
     of directions.
   - **Turning** (cross products: magnetism, precession, frame dragging) needs exactly 3 directions.
     The octonions' 7 is removed by associativity (N 092, F2b: the ambient 3 belongs to the force's
     torque axis, not to clocks).
   - **One product.** For two arrows the quaternion product carries both: ab = −a·b + a × b. The real
     part is the energy, the turning part the torque.
2. **Reach bounded by time; changes carried at c.** The kink between old and new arrows carries the
   radiated energy (suite/radiation.py).
   - **Charges.** This gives Larmor's 2/3 exactly.
   - **Gravity.** The carrier is locked spin, which pulls 2× (light), so the electric quadrupole's 1/180
     becomes 4/180 = 1/45, Einstein's. Hulse–Taylor 0.998 and the Double Pulsar 1.00004 (measured over
     derived).
   - **Reciprocity (pulls 2× → emits 2× in amplitude),** reduced on 2026-11-06 to F1 (conservation)
     plus the force's odd integrand (action = reaction). See [force/](force/README.md), "What
     changes", item 2.
     - **Still put in:** the static 2× pull carrying over to the oscillating coupling. This is the
       ρ + 3p premise already counted under "clocks".
3. **Everything weighs its energy, at every height.** Motion weighs 2 and the hold −1, which sums to 1
   (von Laue).
   - **Equivalence.** Every body falls the same (MICROSCOPE).
   - **Clocks** run at e^(Φ/c²), passing GPS and Pound–Rebka.
   - **Light's index** is e^(2GM/rc²) (suite/strongfield.py).
     - **Weak field.** Einstein to first order (β = γ = 1).
     - **Strong field.** The shadow is 1.046× Einstein's, and there is no horizon: clocks never stop.
4. **The forces as symmetries of the clean number systems** (suite/algebra.py).
   - **Space.** Turning is the quaternions' 3.
   - **Colour.** The octonions' 8 that keep time's unit fixed.
   - **The weak count.** 3 that keep a quaternion part fixed.
   - **Charge.** Time's turning clock (suite/charges.py). The 3 complex directions fixed by time's
     unit, filled like slots, give 1 + 3 + 3 + 1 states with charge = filled/3: ν 0, d̄ +⅓, u +⅔, e⁺ +1,
     and their mirror. That is one full generation with the right colours and u = +⅔, d = −⅓.
     **Put in:** charge as the clock's phase per filled slot.
5. **Strengths.** Spins composing with themselves (the hierarchy) give 137 and 2¹²⁷ + 136.
   - **A fixed count,** so G does not drift.
   - **Open:** why counts are inverse strengths, and the two small corrections.
6. **Dark spins.**
   - **Galaxies and clusters.** With them, galaxies rotate right (221/207/204 against 230/215/200)
     and clusters hold the cosmic mix (0.89).
   - **Put in:** the amount (5.36×) and the halo mass.

**Cleaned house** (suite).
- **The board.** Ideas the theory no longer uses are moved to "Tried and dropped" in RESULTS.md:
  - visible matter only;
  - a0 instead of dark spins;
  - the runaway push and arrow = motion;
  - Λ tied to the age;
  - the magnet rule alone;
  - the 5-circle as SU(5).
- **The current board:** no fails. 21 pass, 61 pass with an input, 15 partial, 16 open.
- **The checker:** 23 pass, 39 pass with an input, 15 partial, 19 fail (simplified calculations),
  277 not covered.
  - **The weak flip with its strength put in** passes the Z's invisible width (only the three
    left-handed neutrinos couple), the W width and the top quark's width.
  - **Fails, as approximations:** the Z's leptonic and hadronic widths (no electroweak loops) and the
    τ lifetime (307 vs 290 fs).
  - **Hadron masses** (suite/spectrum.py). Quark pairs under the pair pull + holding pull, as waves
    with the magnet rule's spin terms; baryons with the magnet rule. Strengths are fitted on a few per
    sector.
    - **Accuracy.** Predicted: heavy pairs 1.4%, heavy-light 1.7%, baryons 1.3% typical.
    - **The checker** marks them fail at PDG precision (≲1 MeV), so the size of each miss is the
      feedback.
  - **Nuclear binding** (suite/nuclei.py). Touching nucleons, with the charge term derived from
    r0 = 1.29 fm (0.670 vs fitted tables' 0.71) and four strengths fitted on 9 nuclei. 17 predicted
    to 0.5%. Below A = 12 it is open (the deuteron rule).
  - **Checker after these:** 23 pass, 38 pass with an input, 48 partial, 83 fail (approximations at
    full precision), 181 not covered.
  - **Rerun on 2026-11-06, after the update to N's force rule (F1/F2a/F3):**
    - **Identical:** 23 / 38 / 48 / 83 / 181, with no entry flipped. Coverage 0.322, 72 input
      rows and 74 declared inputs, all unchanged.
    - **Why.** The new theory turned premises into theorems (F2a) and reduced one (reciprocity).
      It gave no new number. The failing composite and bound-state rows wait on F3 for growing
      time and on the R-rules, which are open (suite/BLOCKERS.md).
    - **Hadron widths and lifetimes** (~52): need the decay rule.
    - **Ionization energies** (39): need a many-electron wave calculation.
    - **Pseudoscalars and axial light mesons:** need the hand's near-symmetry.
- **The full cosmology likelihood** (Codex's checker: Planck, DESI DR2, Pantheon+, run locally in
  44 s).
  - **The comparison.** At our H0 = 67.28, −2 ln L = 2449.7 against 2446.8 at the reference 67.36.
    Δ = 3.0, mostly DESI.
  - **The local value.** H0 = 73.04 with the rest fixed gives 6086. That is not a fair comparison,
    since the rest would refit, but it shows how strongly the CMB holds H0 near 67.
- **Open, by rule:**
  - the weak strength, W/Z masses and range;
  - α and the corrections;
  - asymptotic freedom;
  - g − 2;
  - nuclear binding;
  - the quark charges' assignment;
  - the dark spin amount;
  - matter over antimatter;
  - strong CP;
  - lithium;
  - the neutron's beam/bottle gap;
  - c from the whole universe;
  - the lepton base A² and phase 2/9.
