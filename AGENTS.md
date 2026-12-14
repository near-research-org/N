# Working on N

[Theory of N](foundation/ToN.lean) contains the definitions, constructions
and proofs in a single Lean file. Start with the current definitions when
interpreting an older result. The [Fundamental Theorem of N](foundation/ToN.lean#L10263)
proves the mathematical part. The [combined theorem](foundation/ToN.lean#L15789)
adds branch and motion results. The [observation theorem](foundation/ToN.lean#L20888)
states the assumptions on clocks and execution.
[ToN.foundation](foundation/ToN.lean#L46230) combines these results with
the stage verifier, compiled programs, Hurwitz representation and
[observational comparisons](#observational-comparisons).

## Verify changes

Run this command from the repository root with Lean 4.34.1.

```sh
lean -DwarningAsError=true foundation/ToN.lean
```

Inspect the `#print axioms` results for new dependencies. State the intended
property and the inputs it covers. Test against an independent expectation
and try an input that separates plausible alternatives.
[Execution can hide differences](foundation/ToN.lean#L19571).
Distinguish equality of stored trees, agreement on inputs and agreement
after evolution. Keep examples and proofs in Lean. Update the
[working checklist](#working-checklist) with the scope and evidence.
Separate necessity, sufficiency and minimality. State any assumptions
that remain, especially when proposing a physical interpretation.

The N examples below illustrate the notation of the earlier language.
Lean defines the constructions directly. Historical links may use older
names for the same operations.

## Five symbols and time

Start with [N.Timed.foundation](foundation/ToN.lean#L32883). Four operations
describe structure and one runs a stored construction on an input. Time
is a coordinate. Each [state](foundation/ToN.lean#L32503) has a unique
origin and age. A subsystem can begin at local time zero with a prepared
state of any age.

| Symbol | Working name | What it does |
|---|---|---|
| `⊥` | Negative leaf | Acting on a tree exchanges its signs and reverses its sequences. |
| `↑ A` | Lift | Wraps A in one layer. Acting with the result keeps that layer around the output. |
| `∥ A B` | Parallel | Keeps two branches. Both receive the same input when the pair acts. |
| `∘ A B` | Sequence | Stores two branches. When run, B acts first and A acts on its result. |
| `⊙ A X` | Interaction | Runs A on X. This is the operation called superposition. |

The same five-symbol body works throughout a history. Each input is
either a fixed sample or follows the common time from a prepared age.
In the older examples below, `τ A` denotes A one step later. The
[translation](foundation/ToN.lean#L32608) moves that step to the time
indices of the inputs. Stored time marks in the unfolded tree preserve
the order of preparation. The [photon](foundation/ToN.lean#L32807)
uses a fixed first sample for preparation and a live sample for travel.

For the [free photon's spatial reading](foundation/ToN.lean#L33648),
four structural operations suffice. The two branches use samples at
ages zero and one and the live time. Ordered multiplication reads each
stored sequence. This preserves the observed motion and fields.
Equality of the stored trees is a separate requirement.

The [viewer](tools/photon.mjs) starts with the structural seed, applies
[the ordered Hurwitz update](foundation/ToN.lean#L33029) to the pair
and advances the single site by half the difference of the doubled
coordinates. [The orbit proof](foundation/ToN.lean#L33497) relates these
updates to [move](foundation/ToN.lean#L31740). The original ToE describes
a particle as a point and motion as intrinsic to its heading
(`fb603f7:n/benchmarks/physics/ToE/src/MODEL.md`, lines 134–137 and
359–361). The paired readings share a site
(`004268b:ToN/physics/Waves.lean`, lines 716–722).

The website opens on one free photon. The two hands use XY and YX on
the same starting edge. The [ordered product](tools/photon.mjs)
determines the next prime. Its signed area with the current prime,
projected onto the displacement and divided by two, gives h. The
[canvas](renderer/src/photon.mjs) keeps the centre of a clear sphere on
the straight ray. By default the first two ordered primes set the phase origin and
handedness. The arrow shows the selected mode's fixed-site
phase on the moving marker. Its tip leaves a fading helix, empty at
tick zero. The glass radius equals the arrow length before projection.
Both scale with energy. Foreshortening can put the tip inside the
projected rim. This scaling does not define a physical interaction range. The single site is
the centre. Red through violet represents increasing relative energy.
This is a false-colour scale centred at one turn per tick.

Prepare photons in [Python](python/n.py) with `Photon.from_degrees`.
Pass `position` in Planck lengths, `hand`, angles in degrees and `E` in
Planck energies. The viewer displays those readings without editing them.
The default energy is 1 Planck energy. Play
starts the run. Pause allows Resume or Reset. Reset or Home restores
the prepared start. The
[Planck construction](foundation/ToN.lean#L31189) gives E_P = m_P c² = ℏ/t_P.
The archived [free ray](https://github.com/near-research-org/N/blob/004268b7c5b51f7174ab6e7424befe04effe3215/ToN/physics/Mass.lean#L171-L185)
has E = ck for every positive rational k in normalized units, with no upper
energy bound. For the same k the positive-frequency
[wave](https://github.com/near-research-org/N/blob/004268b7c5b51f7174ab6e7424befe04effe3215/ToN/physics/Waves.lean#L950-L969)
has ω = ck. With E = ℏω, an entry ε sets ε radians per tick and a
pitch of 2π/ε Planck lengths. [Agreement at every sample](foundation/ToN.lean#L41338)
with the original quarter-turn sequence is a special case. Changing
energy leaves the structural trace intact. [The travelling wave phase](foundation/ToN.lean#L41349)
is constant along the ray.
The site moves one Planck length per unit of local time. Pause preserves
the display fraction. Only whole ticks are N samples.

Click the title to switch between the free photon and `#scattering`.
The [head-on example](renderer/src/scattering.mjs) uses the existing
90° channel. Its pair-frame angle is a condition. The lab momenta
follow from the two energies. The collision viewer shows momentum
arrows and flight angles. The two colours distinguish the two rows
within each leg. They do not identify individual photons across contact.

`𝒩` marks inference in a declaration. A closed mint starts with its
name. Binding either kind takes no time
step. The [Compass of Time](foundation/ToN.lean#L12194) requires an advance to keep
settled questions settled. See [minting categories](#minting-categories)
and [selecting a root](#selecting-a-root) for binding and lookup.

## Working checklist

**Python playground.** Run `python3 python/demo.py` from the repository
root. It prints full-precision photon samples and writes an interactive
`python/photon.html` that works offline. The [local module](python/n.py)
uses the same Node code as the viewer. Generating HTML needs the renderer
dependencies (`npm ci --prefix renderer`). The demo takes Planck units
and includes the final time once. Run `python3 -m unittest discover -s python`
to check sampling and the embedded preparation.

**Angle addition.** Run `python3 python/add_angles.py` for the rotating
pointer example. It prints the viewer angles from `sample.angles` in
degrees and reads the signed bearing from the arrow modulo one turn.
The script writes `python/add_angles.html`. The Python tests cover
45° plus 60° and a wrap from 315° through zero.

**Two photons.** Run `python3 python/collision.py` to read the combined
normalized structural fields at contact and replay the existing
right-angle channel in `python/collision.html`. The SDK requires
opposite full-speed rays reaching the same site at the same interval.
The combined fields depend on both prepared phases. They do not select
the channel. Preserved hands in this channel are illustrative.
[The original ATLAS check](tools/scattering.test.mjs) tests the 2019
kinematic selection on the example and two negative controls.

The script also exports `python/reference.html` separately.
[The QED reference](python/qed.py) samples the conditional angle and
circular helicities using the massless fermion approximation in
[Bern et al., eq. 2.5](https://arxiv.org/pdf/hep-ph/0109079).
It treats hand as helicity relative to flight. Absolute optical phase has
no role in this circular state calculation. The seed fixes the draw.
The reference does not assign an event rate or predict optical phase.
Neither example models an experimental beam spectrum.

**Quaternion experiment.** [The product probe](python/product_probe.py)
runs the undoubled XY and YX updates on equal-length real endpoint pairs
with pure products. It imposes length preservation on the starting
pair. With k = |X|² = |Y|² and d = |Y−X| this gives (k−1)² + d² = 1.
Only k = 1 in this family is the current photon. Other seeds test the
update outside the photon validator. Their field density is k², with no
identification with the optical energy dial. Run
`python3 python/product_probe.py` to compare the three internal periods.

**Local photon time.** Elapsed Planck time is playback and sampling metadata
(`sample.t`). It starts at zero by default and stays outside the particle
readout. The SDK rate `sample.frame.t` is the cosine of the viewer's t
angle. 0° runs forward, 90° holds exactly and 180° runs backward through zero. Preparation stays in Python, including after Reset. No global simulation time is assigned. For example,
`photon(t=-0.5).sample(start=0.5, until=2)` travels from local time 0.5
to −0.5. This tests one isolated ray.

**Free photon readout.** The [viewer conversion](renderer/src/photon-angles.mjs)
uses a single equation row above the readings E, t, x, y, z. It shows
Q = E (cos t, cos x, cos y, cos z). One Planck energy displays as 1.
Python's `sample.Q` contains the signed phase rate E cos t
before applying handedness and the three optical arrow components.
Its spatial length is E. At E = π/2 the two rotation rates agree.
The x, y, z readings are the optical arrow's angles to
the positive axes before projection. Their squared cosines sum to one.
Exactly one initial spatial angle is 90°. The SDK validates this and
the direction length. Set `hand=-1` for XY or `hand=1` for YX.
Run `node --test tools/photon-angles.test.mjs`.

**Travel direction.** One zero in the prepared spatial vector identifies
the axis. For example, `photon(x=0, y=-1, z=-1)` travels along +x.
The [packed heading](foundation/ToN.lean#L38646) gives the signed axis
on each of the 24 frames. The [viewer](renderer/src/photon-basis.mjs)
uses the positive axis with signed local time, so the sign applies once.
It decodes the arms from the sum and difference and carries the original
photon orbit into the resulting frame. Smooth initial phases between
the corners stay in that plane. A crossing during playback does not
change the axis. Run `node --test tools/photon-basis.test.mjs` and
`python3 -m unittest discover -s python` for both product orders, the
original step, movement on all six signed axes and the SDK export.

**SDK frame.** `Photon.from_degrees(t=0, x=135, y=90, z=135, E=1)` prepares the original photon. Python's `sample.frame` retains t, x, y, z in raw units.
With the default preparation at whole ticks,
this is the [norm-three packed frame](foundation/ToN.lean#L38645) used by
[the particle table](foundation/ToN.lean#L38984). The default vector
(-1, 0, -1) has squared length two. The two nonzero starting components rotate in the transverse plane. It can leave the Hurwitz lattice. Python returns the oriented
reference edge as `q1` and `q2`.
`sample.arrow` is the optical tip relative to its center, in playground
units. It starts along the chosen vector with length E. It stays perpendicular to travel.
Playback extends the four-tick orbit by translation. Python's `until`
bounds only the numerical sample. The descriptor and `sample.energy`
retain the initial energy separately, since the
[frame admits multiple rates](foundation/table/PhotonChannels.lean#L93).
[The continuous extension](renderer/src/photon.mjs) assumes a uniform
quarter-turn per tick about the flight direction, with sign set by the
hand. Only whole ticks are stored N samples. The optical energy controls
the arrow separately. Open `#photon/0.5` to inspect the first half tick.
[Viewer tests](tools/photon-view.test.mjs) check both hands, edge lengths,
separation, displacement and agreement at each stored tick.

**Neutrinos in vacuum.** The physics scratchpad [ToE.lean](foundation/ToE.lean)
imports FTN. With the directory containing `FTN.olean` on `LEAN_PATH`, run
`node tools/neutrino-lean.mjs` to compare the six Hurwitz labels, mixing
matrices and mass inputs with the viewer. Run `node --test tools/neutrino.test.mjs`
for the electron survival formula, conjugate transitions, energy scaling
and the projected amplitudes. The viewer uses the archived CSD(3) branch
and relativistic vacuum propagation. The three needles display amplitude
magnitudes at a shared origin. Their squared weights give the detection
probabilities.

**Which properties determine N, and which follow once N is determined?**
The [finite case](foundation/ToN.lean#L6611) now has a complete answer within a
specified family of seven requirements. Three govern what an observer
can assert. Four govern how finite systems can change size. Together they
recover lossless decoding, even though none mentions a decoder.

An *observer* says what it can guarantee at each state. *Transport* is a
rule for moving from one state to another. We allow every predicate on
states as an observation. Two observers agree if they give the same
guarantees at every state.

**When is the checklist exhaustive?** Fix what counts as agreement and
exhibit one candidate that passes. Proving that all passing candidates
agree is [equivalent](foundation/ToN.lean#L4106) to proving that every property of
the example that respects that agreement carries over to every passing
candidate. For observers, the [exact test](foundation/ToN.lean#L4856) is whether all
allowed rules give the same reachable pairs of states.

**When is it minimal?** An *irredundant* selection fails if we remove
anything. A *shortest* selection uses the fewest entries among all
successful selections. A *least* selection is contained in every
successful selection. All three comparisons depend on what we count
as one entry.

| Property | Status | What it follows from or what remains to show |
| --- | --- | --- |
| [Soundness](foundation/ToN.lean#L4423) | Requirement | Every guarantee holds where it is given. |
| [Persistence](foundation/ToN.lean#L4424) | Requirement | Every guarantee survives each allowed move. |
| [Saturation](foundation/ToN.lean#L4792) | Requirement | Include every guarantee that any sound, persistent observer can give. |
| [Maximality](foundation/ToN.lean#L4795) | Equivalent | The three requirements together say that no sound, persistent observer can add a guarantee without giving one up. |
| [Existence and uniqueness](foundation/ToN.lean#L4453) | Derived | Fix transport. The three requirements guarantee a property exactly when it holds here and in every reachable state. This constructs one observer and determines all its answers. |
| [Observer minimality](foundation/ToN.lean#L4903) | Exact | Soundness and saturation are needed whenever a state exists. Persistence is needed exactly when some move changes state, even if reversible. |
| [Exhaustiveness](foundation/ToN.lean#L4856) | Equivalent | Given at least one allowed rule, all passing observers agree exactly when the rules agree on reachability. |
| [Uniqueness with unrestricted transport](foundation/ToN.lean#L4874) | Refuted | With two distinct states, allowing no moves and allowing every move give different guarantees. Both observers meet all three requirements. |
| [Expansion](foundation/ToN.lean#L6446) | Finite requirement | From size `n` it is possible to reach size `n+1`. The route may take several moves. |
| [Scaling](foundation/ToN.lean#L6447) | Finite requirement | Adjoining the same independent system of positive size to both sides preserves reachability. |
| [Cancellation](foundation/ToN.lean#L6448) | Finite requirement | If the enlarged comparison holds, it also holds after removing the common factor. |
| [Nontriviality](foundation/ToN.lean#L6449) | Finite requirement | At least one comparison between positive sizes must fail. |
| [Finite lossless representation](foundation/ToN.lean#L6480) | Equivalent | Together the four size rules are equivalent to allowing exactly those changes from A to B for which a partial decoder on B can recover every value of A. [Each rule is necessary](foundation/ToN.lean#L6527). |
| [Combined finite checklist](foundation/ToN.lean#L6638) | Minimal | [A solution exists](foundation/ToN.lean#L6604). Of 128 selections from the three observer and four size rules, only all seven force the correct guarantees for every finite size. [Their reachability is unique](foundation/ToN.lean#L6513). |
| [Infinite carriers](foundation/ToN.lean#L4537) | Open | A decoder [preserves all representable data](foundation/ToN.lean#L4555). What forces this comparison once states can be infinite? |
| [Strict growth](foundation/ToN.lean#L4665) | Derived | Under lossless representation, preserving every guarantee and gaining one is equivalent to B carrying A while A cannot carry B. |
| [Infinite extensibility](foundation/ToN.lean#L4678) | Derived | Add all predicates on A alongside A itself. [Diagonalization](foundation/ToN.lean#L4572) proves strict growth within the same universe. |
| [Universe lift](foundation/ToN.lean#L4702) | Derived | Pairing evidence with a type lets each inhabited side carry every type of the old universe. [No old type can do this](foundation/ToN.lean#L4602). An empty side stays empty. |
| [Erasure](foundation/ToN.lean#L6029) | Equivalent | A reading can be identified exactly when it agrees on all inputs merged into one output. [Constructing a total decoder](foundation/ToN.lean#L6049) also has to handle unused outputs. [Dropping a tag](foundation/ToN.lean#L5893) preserves the witness and loses the tag. |
| [Distinguishing states](foundation/ToN.lean#L6069) | Equivalent | Tests suffice for every projection exactly when they separate every pair. [Single-state tests](foundation/ToN.lean#L6096) may leave at most one state untested. |
| [Binary capacity](foundation/ToN.lean#L6202) | Exact | With unrestricted yes/no tests, `k` bits suffice for `n` states exactly when `n ≤ 2^k`. For six states the minimum falls from five single-state tests to three bits. |
| [Block size and bit rate](foundation/ToN.lean#L6300) | Derived | For blocks of length `q > 0`, `p` bits suffice exactly when `n^q ≤ 2^p`. These comparisons determine the worst-case rate log₂ n. [One block length and budget](foundation/ToN.lean#L6417) can test a given finite target against all source sizes. |
| [Reconstruction error](foundation/ToN.lean#L5956) | Derived | Under squared error, two merged readings `p, q` cost at least `(p − q)² / 2` in total. Their midpoint achieves the bound when it exists. |
| [Recovery of proportions](foundation/ToN.lean#L6001) | Derived | Merge two cells with positive masses `(p₁, p₂)` and `(q₁, q₂)` in two distributions. One split restores both exactly when `p₁q₂ = p₂q₁`. |
| [Relative entropy](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L418-L523) | Conditional | Given the [logarithm laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L238-L256), the archived proof derives the exact loss and a strict drop when the same cross products differ. |
| [Entropy of a merge](foundation/ToN.lean#L15570) | Exact for positive counts | For two pairs of counts `(m,n)` and `(a,b)`, merging the cells loses relative entropy exactly when `m b ≠ n a`. Comparing integer powers gives the strictness test without a logarithm. [Recovery](foundation/ToN.lean#L15593) is equivalent to a common split under the finite checklist. |
| [Gibbs inequality](foundation/ToN.lean#L15709) | Exact for finite positive counts | For histograms of equal total size, the likelihood under the observed proportions is maximal. Equality forces agreement in every cell. This recovers the [archived equality argument](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Time.lean#L397-L417). Deriving the choice of an entropy measure from the Compass alone remains open. |
| [Order of stages](foundation/ToN.lean#L4736) | Derived | Along a sequence that keeps every guarantee and gains one per step, permanent departure from stage `s` holds at `t` exactly when `s < t`. |
| [Elementary moves](foundation/ToN.lean#L5000) | Equivalent | With decidable equality an edge is forced exactly when its endpoints are distinct, reachable and have no third state between them. A [least set of moves](foundation/ToN.lean#L5017) exists precisely when these edges generate all reachability. |
| [One tick in N](foundation/ToN.lean#L5144) | Conditional | Allow all definable unary operations that preserve parallel and sequence. The moves `x → τ x` suffice to give the same guarantees, and every equivalent set of moves must include them. Under [broader growth rules](foundation/ToN.lean#L5158), advancing the root and advancing the leaves can both be irreducible. |
| [Settled questions](foundation/ToN.lean#L12194) | Equivalent | Let every leaf accept a common continuation, with its dual at negative leaves. A yes/no question is settled when all completions agree. Keeping every settled question settled is equivalent to narrowing the set of completions. |
| [Compass of Time](foundation/ToN.lean#L12232) | Exact in N | Among unary N expressions on arbitrary trees, the ones satisfying that law are exactly the powers of `τ`. The [only indivisible step](foundation/ToN.lean#L12248) is `τ`. This derives the [branch laws](foundation/ToN.lean#L12239) from an observation law. |
| [Strict advancement](foundation/ToN.lean#L14035) | Equivalent | On any orbit of `τ`, an FTN edge from `s` to `t` exists exactly when some bit open at `s` has settled by `t`. [Reflection](foundation/ToN.lean#L14045) still uses the original stage checks. |
| [Same futures](foundation/ToN.lean#L14101) | Exact | Two trees allow exactly the same completions iff they agree up to a simultaneous flip of the leaf signs. A [blank reference branch](foundation/ToN.lean#L14329) recovers the actual continuation, including its sign. |
| [Transport and advance](foundation/ToN.lean#L14115) | Exact | A map preserving the order of futures and advancing every input can only preserve the tree or flip all its signs. Every [fixed left action](foundation/ToN.lean#L14070) preserves and reflects the order. Only the [identity action](foundation/ToN.lean#L14131) also advances every input in the weak sense. |
| [Clock ambiguity](foundation/ToN.lean#L14614) | Two choices | A uniform right substitution producing one positive wire and an immediate successor at birth can insert a tick or a lift. [Exchanging them](foundation/ToN.lean#L14557) preserves the Compass. Only the tick is uniformly expressible on unknown N inputs. |
| [Recovering interaction](foundation/ToN.lean#L14392) | Conditional | A [shared continuation](foundation/ToN.lean#L14360) on sequence-free operators, an ordered law for composition and substitution of equal actions under lift, tick and parallel suffice. [Reversing sequences](foundation/ToN.lean#L14748) preserves the Compass and changes execution. |
| [One step in finite capacity](foundation/ToN.lean#L6499) | Derived | The least presentation of the four size rules has only `n → n+1`. The same [successor rule](foundation/ToN.lean#L5063) holds on the indices of any strict chain. |
| [Stable arithmetic](foundation/ToN.lean#L4804) | Derived | A state-independent truth is guaranteed everywhere. The fixed interpretation of arithmetic has this form. |
| [Staged judgments](foundation/ToN.lean#L4043) | Equivalent | For the earlier claim language, the [six requirements](foundation/ToN.lean#L3899) hold exactly when every judgment agrees with the reference. [Maximality with no self-certification](foundation/ToN.lean#L4073) gives the same answers. |
| [Staged minimality](foundation/ToN.lean#L4366) | Exact | Of [512 subsets of nine properties](foundation/ToN.lean#L4390), 36 suffice. The two irredundant selections are the old six and the [unique shortest four](foundation/ToN.lean#L4380). The four use soundness, persistence, no self-certification and [saturation over admissible rivals](foundation/ToN.lean#L4252). |
| [Consistency](foundation/ToN.lean#L3907) | Derived | In that language soundness excludes absurdity and `true = false` at every stage. |
| [Eventual completeness](foundation/ToN.lean#L4073) | Derived | In the same fragment, maximality under soundness, persistence and no self-certification gives eventual admission of each true claim. |
| [Self-certification](foundation/ToN.lean#L4000) | Conditional | Given persistence, no self-certification, growth at every step and stable arithmetic, a stage can certify exactly the earlier stages. [Matching this timing](foundation/ToN.lean#L4770) leaves the meaning of safety to be derived beyond the fragment. |
| [Non-explosion](foundation/ToN.lean#L3934) | Open | The fragment excludes at least one claim at every stage. How should derivations behave under contradictory premises? |
| [Structural forms and functors](foundation/ToN.lean#L693) | Conditional | Among the nine symbols, unique decomposition singles out the six forms. [Distribution over parallel branches](foundation/ToN.lean#L766) singles out the three operations. |
| [Five symbols and time](foundation/ToN.lean#L32883) | Irredundant with timed inputs | [One expression](foundation/ToN.lean#L32608) recovers every stage for all assignments. The [reverse direction](foundation/ToN.lean#L32738) characterizes free histories. The [seven-node probe](foundation/ToN.lean#L32670) requires every member of this particular five-symbol basis even with all reference samples supplied. |
| [Time as a coordinate](foundation/ToN.lean#L32531) | Exact on finite trees | The [unit conditions](foundation/ToN.lean#L32440) select the immediate continuation that keeps the blank wire's content. [Aging](foundation/ToN.lean#L32511) changes only the coordinate. A [frozen unknown input](foundation/ToN.lean#L32755) and arbitrary auxiliary readings independent of it cannot implement this change in general. |
| [Timed photon](foundation/ToN.lean#L32824) | Exact on the Studio orbit | The five-symbol body reproduces the complete stored tree at every stage. [Waiting alone](foundation/ToN.lean#L32832) after an entirely unmarked preparation never reaches this orbit. The [duration](foundation/ToN.lean#L32869) retains the existing Planck calibration. |
| [Photon viewer dynamics](tools/photon.test.mjs) | Both hands | The [Lean comparison](tools/check-lean.mjs) covers 24 starting frames × 2 orders × 4 updates, the two source histories at ticks 0–12, and all 21 structural readings of the Studio seed. The [projection tests](tools/photon-view.test.mjs) cover fixed and following cameras, both arcs, exact endpoints and intermediate playback. |
| [Two-photon overlap](foundation/ToN.lean#L46293) | Opposite normalized frames | The combined fields recover both transverse readings given the heading. Density and flux alone agree across the [16 possible ordered pairs](foundation/ToN.lean#L46313). |
| [Elastic example](foundation/ToN.lean#L46371) | Conditional on a right-angle outcome | Conjugation by 1 − k with division by two permutes all 24 frames. [The momentum identity](foundation/ToN.lean#L46394) holds for r² = ab. [Tests](tools/scattering.test.mjs) compare the default event with the [ATLAS kinematic selections](https://arxiv.org/pdf/1904.03536#page=3). The example leaves the distribution of outcomes unspecified. |
| [Free photon without interaction](foundation/ToN.lean#L33867) | Four operations suffice for the reading | For [all 24 unit frames at every tick](foundation/ToN.lean#L33878), the signed axes and site agree with the seed orbit, with density squared two and flux along the direction of travel. The [Studio reading](foundation/ToN.lean#L33896) agrees in both directions. With d = AB, the [prime turn](foundation/ToN.lean#L33778) from 1 − d sends A to −B while 1 + d sends it to B. This leaves minimality and general interaction open. |
| [Hurwitz unit births](foundation/ToN.lean#L33208) | Eight distinct readings | The existing Hurwitz meter realizes all eight partners of the unit reference individually. [Adjacent partners](foundation/ToN.lean#L33343) cannot both be added to that reference by successive births. [Joint intensity](foundation/ToN.lean#L33405) counts the common unit moves within these eight readings, plus one. On an edge [neither endpoint can disappear in one step](foundation/ToN.lean#L33419). |
| [Ordered interaction and the photon](foundation/ToN.lean#L33285) | Exact for the proposed common addition | Among arbitrary Hurwitz unit pairs, retaining both units through two updates by the shared product xy selects exactly the 24 oriented edges. The [two possible shared moves](foundation/ToN.lean#L33134) use xy and yx and give inverse turns. The xy order [reproduces the Studio reading at every tick](foundation/ToN.lean#L33550) under the existing transport law. [Conjugation by 1 − d](foundation/ToN.lean#L33575) realizes that turn with norm two and [units cannot](foundation/ToN.lean#L33606). A stationary turn is also permitted. What selects the common move and its order? |
| [Hurwitz arithmetic](foundation/ToN.lean#L39223) | Two starting values suffice and one cannot | With integer scalars, addition, negation, conjugation and multiplication, the old lift and time readings generate the order. [Three matter rows](foundation/ToN.lean#L39262) recover both. A [prefix encoding](foundation/ToN.lean#L36791) preserves arbitrary finite trees and their operations. The [unweighted reading](foundation/ToN.lean#L36779) conflates two colours. |
| [Matter spectrum](foundation/ToN.lean#L38870) | Three rows per sign under the minimum condition | Retain the unit weak-partner gap. The [least squared norm allowing two distinct states with the same signs and norm](foundation/ToN.lean#L37860) gives exactly three. [The inverse](foundation/ToN.lean#L38134) recovers the 48 original expressions. The selection principle and choice of oriented axes are explicit. |
| [Elementary modes](foundation/ToN.lean#L39146) | One reversible structural reading per catalogue entry | The [photon frame](foundation/ToN.lean#L38717) keeps its transverse vertex and a sign for the heading. The named electroweak and colour modes use [specified probes](foundation/ToN.lean#L38910). [W multiplication](foundation/ToN.lean#L37284) and [general colour addition](foundation/ToN.lean#L38326) cannot be represented faithfully by ordinary operations on one number. |
| [Free photon flight](foundation/ToN.lean#L40261) | All 24 unit frames and both senses | The first admissible continuation of a fixed reading gives an invariant sign. Under the existing transport equation, both preparations [force the same path](foundation/ToN.lean#L40250). The [two product orders](foundation/ToN.lean#L40403) recover the sign from consecutive displayed states. The [separate common-move proof](foundation/ToN.lean#L40330) assumes no immediate cancellation. |
| [Spin projection](foundation/ToN.lean#L41431) | Equivalence for normalized transverse integer quadratures | With Z = A + i A′ and H = i d×, eigenmodes correspond in both directions to N steps. [Every tick](foundation/ToN.lean#L41460) gives the same sign from the two primes and the eigenvalue. [Spatial inversion](foundation/ToN.lean#L40621) reverses it and time reversal preserves it. |
| [Polarization measurements](foundation/ToN.lean#L41512) | Ideal analyzer readouts under detector factorization | A raw prime gives the same response for both hands. A [quarter-wave plate](foundation/ToN.lean#L40979) with two diagonal analyzers distinguishes them. [Coherent addition](foundation/ToN.lean#L41640) yields the linear response at every tick. The coupling to laboratory instruments is a physical interpretation. |
| [Phase sampling](foundation/ToN.lean#L41338) | Signed integer rates in quarter-turns per tick | At a fixed site both axes agree exactly for rates congruent to the sign modulo four. [Along the ray](foundation/ToN.lean#L41349) the wave phase stays fixed. [Full-turn differences](foundation/ToN.lean#L41370) are invisible even on the whole integer grid. This does not select a unique optical frequency. |
| [Photon motion and energy](foundation/ToN.lean#L39540) | Free transport and mode phase | [Rescaling the field](foundation/ToN.lean#L39695) preserves the turn period and changes density quadratically. [Two mode frequencies](foundation/ToN.lean#L39706) fit the same initial pair and velocity. The [unwrapped phase increment](foundation/ToN.lean#L40055) recovers the frequency at a fixed site and vanishes on the ray in this family. Identifying the frame rotation rate with optical frequency or field density with total photon energy requires further work. |
| [Original alphabet minimality](foundation/ToN.lean#L1514) | Exact with unindexed inputs | Of 512 subsets of the nine symbols, 23 express all closed trees and 10 express every operation on unknown inputs. The latter have [two irredundant bases](foundation/ToN.lean#L1526). Only `⊥ ↑ ∥ ∘ τ ⊙` works in six symbols. |
| [Minimum under new mints](foundation/ToN.lean#L2045) | Exact | Even if each symbol names any composite N expression, generating every closed tree requires at least six distinct symbols. Three separate sources must introduce pile, parallel and tick. [Three more](foundation/ToN.lean#L2021) are needed to generate both signs and nested sequences without those features. [Both original bases attain six](foundation/ToN.lean#L2116). |
| [Minting categories](#minting-categories) | Supported | A closed declaration has zero open inputs. Use `𝒩` to leave categories or rules open. [Substitution](foundation/ToN.lean#L15830) preserves the chosen alphabet. Declaring a name takes no time step. |
| [Open mints and fixed actions](foundation/ToN.lean#L16676) | Separation proved | [`S ∥ g`](foundation/ToN.lean#L19602) is a fixed left action exactly when `g` is. For any unary rule `g`, two sequences distinguish `S ⊙ g` from every fixed left action. [One input cannot do this uniformly](foundation/ToN.lean#L16705). |
| [Scope of evolution](foundation/ToN.lean#L16763) | Exact for two groupings | Reassociating a sequence preserves its action through every global tick. [One local tick](foundation/ToN.lean#L16774) on the inner block distinguishes the groupings on every input. |
| [Root selection](#selecting-a-root) | Proved after binding | Each set of roots has a [least dependency closure](foundation/ToN.lean#L17345). [Combining requests](foundation/ToN.lean#L17356) takes the union of their slices. [Replay](foundation/ToN.lean#L17371) preserves every reachable result for fixed, acyclic recipes. |
| [Stable binding](#selecting-a-root) | Open | A new global name can change the parameter count of an existing rule. How can a reader expose that change or prevent it without requiring imports? |
| [Dependency order](foundation/ToN.lean#L17429) | Exact | A dependency graph admits a strict Compass assignment exactly when natural numbers can rank its edges. [Replay](foundation/ToN.lean#L17442) then gives the same answers for fixed recipes. |
| [Reversing evolution](foundation/ToN.lean#L17506) | Derived | Every finite tree has a unique origin and count of pure `τ` steps. [An external decoder exists](foundation/ToN.lean#L17559). A fixed unary expression in the current language cannot undo every tick. |
| [When pasts meet](foundation/ToN.lean#L17734) | Exact | Two incomparable Compass predecessors exist exactly when the result is a graft of a self-dual continuation onto a prefix with at least two leaves. |
| [What crosses a boundary](foundation/ToN.lean#L17284) | Separation proved | Every definable unary context preserves equality of the final actions of the two sequence groupings. Yet the stored groupings have [no common Compass future](foundation/ToN.lean#L17307). Keep the tree available. |
| [Elapsed time](foundation/ToN.lean#L16846) | Exact for calibrated translations | Within `Travel`, a move from X to Y obeys the Compass exactly when Y is X advanced by `height Y − height X`. For an [atomic move](foundation/ToN.lean#L16858), this determines the result even when two readings agree. |
| [The unit of time](foundation/ToN.lean#L30679) | Proved under the ToE time premises | The [least strict stage gap](foundation/ToN.lean#L30370) is one. [Loop equations](foundation/ToN.lean#L30491) give the unique positive solution of c⁵t² = ℏG. [Archived timing comparisons](foundation/ToN.lean#L30549) precede the proof. When [whole counts](foundation/ToN.lean#L30643) enumerate possible durations in order and the physical minimum is Planck time, [one τ has that duration](foundation/ToN.lean#L30708) from every starting tree. |
| [Light, distance and time](foundation/ToN.lean#L31189) | Constructed | At the ToE Planck mass the [loop radius](foundation/ToN.lean#L31117) is c times the inverse angular rate. Using that radius as the spatial Hurwitz unit, the [first light displacement](foundation/ToN.lean#L31165) attains the [spatial minimum](foundation/ToN.lean#L30925) in one Planck time from local zero. This uses the normalized flux path. The six signed axes attain the minimum, [i+j has squared norm two](foundation/ToN.lean#L30898), and the [doubled path](foundation/ToN.lean#L31081) fails the flux law. |
| [Spatial manifestation of a seed](foundation/ToN.lean#L31252) | Exact for the signed Studio frame | For a recurring, visible integer reading with a Flight trajectory, the [ordered axes return under translation](foundation/ToN.lean#L31364) exactly at multiples of four. [The first return](foundation/ToN.lean#L31382) translates four units while both trees grow. At unit amplitude, [the initial manifestation determines every later one](foundation/ToN.lean#L31762). The [viewer example](foundation/ToN.lean#L31776) separates the half-turn at two steps from the return at four. |
| [Direction and phase](foundation/ToN.lean#L31503) | Six cycles across readings | The [24 unit frames](foundation/ToN.lean#L31570) are [realized](foundation/ToN.lean#L31639) from the same Studio tree. [Four successive phases](foundation/ToN.lean#L31669) exhaust each direction. [Phase equivalence](foundation/ToN.lean#L31702) is equality of direction. With tick fixed to j, [purity at the next step and unit flux](foundation/ToN.lean#L31822) allow only ±j, and [both signs occur](foundation/ToN.lean#L31850). These counts concern spatial observations. They leave particle multiplicity open. |
| [Photon source and stored forms](foundation/ToN.lean#L31898) | Exact for the Studio orbit | Among the original six, a closed expression for any tick requires and can use just `⊥ ↑ ∥ τ ⊙`. The [stored forms](foundation/ToN.lean#L31964) are `⊤ ↑ → ∥`. For every step after initialization, [three expressions](foundation/ToN.lean#L32017) give the same tree with independently differing counts of τ and ⊙. No [observation of that tree](foundation/ToN.lean#L32034) can recover either count for all expanded expressions. |
| [Free photon at any tick](foundation/ToN.lean#L32067) | Sufficient spatial state | Under the unit Studio and Flight hypotheses, a site and two signed axes determine all subsequent sites, phases, densities and fluxes. The [equivalent description](foundation/ToN.lean#L32094) uses the site, direction and one signed transverse axis. [Opposite phases](foundation/ToN.lean#L32150) can agree on the full path, density and flux history. |
| [What the frame count measures](foundation/ToN.lean#L32212) | Exact for lossless labels | A complete frame at one site requires 24 distinguishable values across admitted readings or [four with direction supplied](foundation/ToN.lean#L32225). In the fixed i,j reading the [four ordered chain values](foundation/ToN.lean#L32264) change by a [permutation](foundation/ToN.lean#L32293) each step. These results give no separate positions to the arms and impose no count of fundamental constituents. |
| [Spatial reading and preparation](foundation/ToN.lean#L32324) | Exact for execution on ⊤ | Each directly readable tree is free of ∘. Exactly [two outer forms](foundation/ToN.lean#L32341), ∥ and ∘, can give any such frame after execution. Under Returns and SeesTurn, P and P ∘ ⊤ [agree at a fixed site](foundation/ToN.lean#L32386) exactly for delays divisible by four before execution. [One tick](foundation/ToN.lean#L32407) gives (i, −k) and (k, i) in the i,j reading. The site is supplied in both cases. No spatial extent is inferred. |
| [Time and ambiguity](foundation/ToN.lean#L17131) | Exact for globally causal unary readings | Two such readings agree at any one input exactly when they have the same duration. [Checking a single transition](foundation/ToN.lean#L17170) can leave incompatible outputs with equal height and tick count. |
| [Two observations](foundation/ToN.lean#L17046) | Exact on one orbit | Compare fixed N expressions at X and τ X. Equal unfolded outputs at both imply equality at every later point on that orbit. [Two calls on I](foundation/ToN.lean#L17063) suffice to compare the actions of globally evolving operators on all inputs. |
| [Any two times](foundation/ToN.lean#L19915) | Exact on one clock | For fixed expressions on affine input histories, agreement at any two distinct ticks implies agreement at every tick. [Actions](foundation/ToN.lean#L19932) can coincide [exactly once](foundation/ToN.lean#L19820). Equality of actions supplies no rule for physical contact. |
| [Size after one step](foundation/ToN.lean#L19781) | Sharp | If running `τ X` on `I` gives a tree with B edges, X has at most 2B − 2 edges. [Sequences of identities](foundation/ToN.lean#L19804) attain this for every B ≥ 1. This measures expanded trees. A natural-valued cost [additive under both parallel and interaction](foundation/ToN.lean#L19943) vanishes. A physical energy law remains open. |
| [Independent clocks](foundation/ToN.lean#L19350) | Exact for fixed expressions | Given `d` input trees, compare the full output at the starting point and after advancing each input once on its own. Those `d+1` comparisons determine agreement for all independent forward advances from that starting point. |
| [Comparing two rules](foundation/ToN.lean#L19430) | Sharp for two numeral inputs | On all pairs of numerals, the three comparisons at (0,0), (1,0) and (0,1) suffice. [Any two fixed pairs](foundation/ToN.lean#L19469) can miss a difference even when both rules use both inputs and always return numerals. |
| [Observing execution](foundation/ToN.lean#L19571) | Counterexample | Two different stored sequences [give the same result](#one-probe-with-two-readings) on every argument, even after any number of common forward steps. |
| Generic and dependent types | Open | Which generic rules follow from constraints on parameter roles? When can the permitted inputs or output type depend on the value of another input? Determine which dependencies require explicit evidence. |
| [A single addition test](foundation/ToN.lean#L19132) | Exact with both inputs active | For a fixed expression with a surviving path from each input, the full tree at (1,1) is the numeral two iff the expression adds every pair of naturals. [Ignoring an operand](foundation/ToN.lean#L19190) invalidates the test. |
| [Arithmetic on tick numerals](foundation/ToN.lean#L18887) | Exact | Fixed expressions on two categories realize exactly the functions `c + l·m + r·n` with natural coefficients. [Both paths active](foundation/ToN.lean#L19146) forces positive slopes. [Multiplying two unrestricted numeral inputs](foundation/ToN.lean#L18807) is impossible in this fragment. |
| [Unique readings](foundation/ToN.lean#L18205) | Exact after binding | Given a constant and a binary operation, all complete closed readings are unique iff any two distinct usable readings of one symbol eventually demand incompatible rule arities on the same token. [One declaration](foundation/ToN.lean#L17803) can still give distinct outputs. |
| [Parameter roles](foundation/ToN.lean#L15865) | Exact for two bodies | The body of `W` forces one binary rule and one category. [`exchange`](foundation/ToN.lean#L15879) admits exactly two assignments of arities. Infer roles from use and retain alternatives until the call supplies more information. |
| [Shared bindings](foundation/ToN.lean#L16350) | Derived | Within a use of a structural pattern, repeated occurrences of one parameter share a choice. Resolving copies independently adds outcomes whenever two distinct input trees are available and both positions are used. |
| [Output constraints](foundation/ToN.lean#L16329) | Exact for structural patterns | Given the pattern, a matching full output determines every input it uses. For `⊙`, [fixing the left side](foundation/ToN.lean#L12531) determines the right side from a matching output. [Recovering an unknown action](foundation/ToN.lean#L16237) has a different condition. |
| [Rule recovery](foundation/ToN.lean#L16612) | Exact within a fragment | Two chosen examples identify any structural assembly of [ten pieces](foundation/ToN.lean#L16496) and their duals. [One cannot suffice](foundation/ToN.lean#L16637). A [nested interaction](foundation/ToN.lean#L16661) agrees on both examples and disagrees elsewhere. |
| [Instruction boundaries](#instruction-boundary) | Exact for two readings | In the [sequence width model](foundation/ToN.lean#L17105), both old parses of `run word A B C D E` emit exactly when all five arguments are whole instruction blocks. |
| Input and output laws | Open | When can input roles, output shape and a temporal law determine a unique result while leaving the reading ambiguous? Identify where explicit premises are necessary, as in [addition on numeral chains](foundation/ToN.lean#L8464). |
| Rules as outputs | Open | Could `W +` itself yield the unary rule currently written as `𝒩 [2] x    W + x`? Specify how to distinguish a deliberately open result from a missing argument. |
| Comparing constructions | Planned | Show a distinguishing input when available. Report redundant constructions only with a stated equality and proof scope. [Equal immediate actions](foundation/ToN.lean#L14243) can diverge after evolution. |
| [The four shared forms](foundation/ToN.lean#L1711) | Exact | The two bases share `⊥ ↑ ∥ ∘`. Among the six source operations these are exactly the [constructors whose output has a fixed outer form](foundation/ToN.lean#L19685). The omitted forms `⊤ →` are precisely the possible outer forms of [trees that can be substituted at every leaf of an unknown input by a single N expression](foundation/ToN.lean#L1688). The only [shortest path](foundation/ToN.lean#L1736) keeping six of the nine symbols and all closed trees replaces `⊤` with `⊙` first, then `→` with `τ`. |
| [Connected constructions](foundation/ToN.lean#L19713) | After resolution | In a closed, acyclic graph of primitive applications with matching operands and a decreasing natural rank along dependencies, every vertex used by a selected output lies on a path from that output to an occurrence of `⊥`. Open parameters can provide additional endpoints. |
| [Four profiles](foundation/ToN.lean#L10774) | Conditional | A [yes/no test](foundation/ToN.lean#L10637) ignores evolution, takes OR under superposition and reads each fork from the two branch answers, with either positive answer visible. All such tests agree on two trees exactly when the trees agree on the presence of pile and parallel. [All four combinations occur](foundation/ToN.lean#L10708). |
| [Clock measurements](foundation/ToN.lean#L13973) | Exact | Run the tree on `⊤`. Compare ticking once at the root with ticking at every leaf. Does the order matter on any individual path? Are there more ticks overall at the leaves? These answers [detect pile and parallel](foundation/ToN.lean#L13932) and recover every presence test. |
| [Sequence test](foundation/ToN.lean#L14270) | Exact | Move a tick across execution on `⊤`. The count increases exactly when a sequence occurs somewhere. [All eight combinations](foundation/ToN.lean#L14277) of lift, parallel and sequence occur. The first two readings describe shell content. The third detects stored composition. |
| [The two leaves](foundation/ToN.lean#L14290) | Exact | The reversible actions that pass the sequence test without extra ticks come from exactly `⊤` and `⊥`. Only [the latter](foundation/ToN.lean#L14305) changes its argument for at least one input. |
| [Recovering the four profiles](foundation/ToN.lean#L15118) | Conditional | The [local observation laws](foundation/ToN.lean#L15017) recover the same four profiles without assuming an interaction operation in the tests. [A recoding](foundation/ToN.lean#L14995) preserves the Compass, both tick positions and every encoded history while changing the profile classification on other trees. |
| [Interaction on histories](foundation/ToN.lean#L15348) | Exact | On positive histories, preserving the starting history and both clock observations on each incoming shell forces concatenation. A [counterexample](foundation/ToN.lean#L15340) preserves the vacuum clock and all whole-history profiles while changing a new shell. |
| [Particle history](foundation/ToN.lean#L10815) | Construction | The [archived particle](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14) nests four kinds of shell above Birth. One encoding retains each shell and the terminal sign. [Evolution](foundation/ToN.lean#L10834) appends an empty shell. [Superposition](foundation/ToN.lean#L10850) concatenates histories. [The four profiles](foundation/ToN.lean#L10874) forget order and sign. The old names label whole shells. A shell can contain several structural forms. |
| [Sign and polarity](foundation/ToN.lean#L10958) | Exact | Of the involutions that preserve both branch operations and commute with every left action, only flipping every leaf sign moves anything. [Polarity](foundation/ToN.lean#L11434) also reverses sequences, so it cannot play the central sign on all trees. |
| [Naming the shells](foundation/ToN.lean#L11480) | Conditional | A [reading](foundation/ToN.lean#L11301) detects a vector and a spinor, separates all four profiles and respects the sign. [Both assignments](foundation/ToN.lean#L11387) work until we require recovery of [signed motion](foundation/ToN.lean#L11477) on chains. Then pile detects the spinor and parallel detects the vector. [Such a reading exists](foundation/ToN.lean#L11509). |
| [Coupled shell](foundation/ToN.lean#L11409) | Derived | The product of the vector and spinor is nonzero exactly when both features occur. It is perpendicular to the spinor, so it contributes zero to the instantaneous change of squared length. |
| [Shell vocabulary](foundation/ToN.lean#L11643) | Minimal | With empty input available, a snapshot needs two features. Given `τ` and `⊙`, [three constants suffice](foundation/ToN.lean#L11797) for all signed histories and [three are necessary](foundation/ToN.lean#L11774). With only `⊙`, [four suffice](foundation/ToN.lean#L11846) and [four are necessary](foundation/ToN.lean#L11875). |
| [Finished steps](foundation/ToN.lean#L11768) | Exact | If every constant must already be a finished history, `τ` and `⊙` require the negative empty history and a one-step history of each nonempty profile. Combining two finished steps cannot recover a single coupled step. |
| [One shell rule](foundation/ToN.lean#L12285) | Least | On histories with fixed sign, the settled-question order is exactly [prefix extension](foundation/ToN.lean#L12043). Every set of moves giving this order must allow each of the [four one-shell extensions](foundation/ToN.lean#L12118) from every prefix. [Without fresh input](foundation/ToN.lean#L13796), a uniformly causal N step can append only vacuum. |
| [Remaining choices](foundation/ToN.lean#L13768) | Exact | At a fixed horizon and sign, an allowed extension is elementary iff the optimal remaining budget falls by two bits. [Unknown sign](foundation/ToN.lean#L12464) costs one additional bit overall. [Depth alone](foundation/ToN.lean#L12122) cannot certify an extension. |
| [Profile erasure](foundation/ToN.lean#L12671) | Exact | A known left action [retains its full input](foundation/ToN.lean#L12531). Looking only at the two features can hide zero, one or two bits. [Two tests](foundation/ToN.lean#L12584) determine recoverability. [No single totally ordered scale](foundation/ToN.lean#L12592) can. |
| [A single construction rule](foundation/ToN.lean#L1805) | Scope | One rule applies a chosen operation to already constructed arguments. The [six-symbol minimum](foundation/ToN.lean#L2045) counts choices of operation. [Any finite set of fixed inputs](foundation/ToN.lean#L10918) still misses some N trees if we allow all nine operations except forming a new sequence. |
| [Recovering arguments](foundation/ToN.lean#L2166) | Incompatible | Even with arbitrary N mints, if every operation lets us recover all its arguments, no expression can implement `X ↦ ⊙ X ⊤`. That operation identifies `⊤` with `∘ ⊤ ⊤` but distinguishes `⊤` from `⊥`. |
| [One test tree](foundation/ToN.lean#L1549) | Shortest | Producing `→ ↑ ∥ ⊤ ∘ ⊤ ⊥` suffices to establish closed expressiveness. [Withhold the primitive →](foundation/ToN.lean#L1552) and the same test establishes uniform expressiveness. Seven nodes are minimal for [closed](foundation/ToN.lean#L1628) and [uniform](foundation/ToN.lean#L1658) tests. |
| [Parallel as a uniform Chu tensor](foundation/ToN.lean#L2930) | Refuted | This interpretation fails if it also preserves truth and polarity. |
| [Quaternionic dimension](foundation/ToN.lean#L8260) | Conditional | In the Cayley–Dickson tower with `4 ≠ 0`, only two of 64 subsets of the six signed tests isolate quaternions. Noncommutativity and associativity suffice. For octonions the minimal pair is nonassociativity and norm composition. What forces the tower? |
| [Norm composition](foundation/ToN.lean#L8132) | Exact | Under the scalar laws, squared norm is multiplicative precisely at levels 0–3 or when `4 = 0`. [Arithmetic modulo four](foundation/ToN.lean#L8178) realizes the latter case at every level. |
| [Hurwitz integers](foundation/ToN.lean#L9315) | Exact | For rational quaternions, test whether squared lengths at `q, q+1, q+i, q+j, q+k` are integers. Any four suffice, no three do. Six of 32 selections work. |
| [Hurwitz units](foundation/ToN.lean#L11100) | Exact | The 24 units form [12 antipodal pairs](foundation/ToN.lean#L11080), four integral and eight half-integral. [Even and odd functions](foundation/ToN.lean#L11166) each have one free integer per pair. Both use all 12 pairs. |
| [Cycling the axes](foundation/ToN.lean#L9055) | Derived | The [earlier characterization](foundation/ToN.lean#L8885) assumed a unit cycling the axes. The largest family passing the squared-length tests contains such a unit automatically. |
| [Geometry and time](foundation/ToN.lean#L8754) | Conditional | Quaternion coordinates split uniquely into a scalar and three vector components. [Order of interaction](foundation/ToN.lean#L10407) gives a transverse displacement for faithful readings of signed chains. Their physical interpretation remains open. |
| [Photon travel](foundation/ToN.lean#L27618) | Checked for paired turns | In the i,j reading, [the two constructions](foundation/ToN.lean#L20327) carry equal density in opposite directions. Studio counts [Planck times and lengths](foundation/ToN.lean#L31189) from local zero. The [grid tests](tools/grid.test.mjs) compare projected positions with integer lattice coordinates in both camera modes. The [transport tests](tools/transport.test.mjs) distinguish identical projected axes with different seeds. `node tools/check-lean.mjs` compares both traces with Lean for ticks 0–12. |
| [Two ends of a tick](foundation/ToN.lean#L11597) | Derived | The difference `Lq − qR` transforms consistently for all 24 Hurwitz units when a change of frame acts on the corresponding end. [Locking the axes together](foundation/ToN.lean#L11613) fails for a one-sided change by `i`. |
| [Archived Compass](foundation/ToN.lean#L11197) | Partial | The [geometric split](https://github.com/near-research-org/N/blob/b869902dd743bae57791d39a88183ceb8dfa7001/ToN/Kernel/Time.lean#L117-L119) follows from multiplication. The [archived inference rule](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/hurwitz_omega.bend#L2954-L2967) generalizes over instances. The [monotone potential](https://github.com/near-research-org/N/blob/2a693e0c80fbcd11593fd602998ec4fb11578f52/kernel/equidynamics.bend#L31-L45) was supplied separately. A [tick](foundation/ToN.lean#L11273) multiplies squared length by five in the current faithful example. |
| [Two clock positions](foundation/ToN.lean#L13003) | Conditional | Take composites of one-sided substitutions that preserve empty positive content at birth and have a positive tick count doubling on the second application. The only irreducible motions are root and leaf ticks. [Only the leaf tick](foundation/ToN.lean#L13734) preserves every settled question. |
| [Interaction law](foundation/ToN.lean#L13279) | Conditional | Integer bilinearity and covariance under all 24 Hurwitz units force `F(v,q) = (vq)c`. [A nonzero coefficient](foundation/ToN.lean#L13995) gives a response exactly when both clock tests fire. [Zero radial work](foundation/ToN.lean#L13310) is equivalent to compatibility with independent right multiplication. |
| [Energy direction](foundation/ToN.lean#L13412) | Underdetermined | Adding a drift compatible with both actions gives `−γq + c·vq` for scalar coefficients under right independence. [Every integer pair](foundation/ToN.lean#L13423) is possible. Symmetry leaves the sign of damping free. |
| [Losing the order](foundation/ToN.lean#L13535) | Exact | If the two tick results are averaged, their common squared length splits into squared length of the mean and squared half-difference. This loss is [positive exactly on paths with pile](foundation/ToN.lean#L13591). The discarded term is the [unique optimal drive](foundation/ToN.lean#L13671) for alignment gain minus squared effort. |
| [Reversal of signed chains](foundation/ToN.lean#L10476) | Derived | [Substitute the same single tick on opposite sides](foundation/ToN.lean#L1681) to get `→` and `τ`. Reversing the unary nodes while keeping the sign exchanges them and [reverses the order of superposition](foundation/ToN.lean#L10469). |
| [Mirror plane](foundation/ToN.lean#L10560) | Derived | For any faithful integer quaternion reading with letters A and B, reversal reflects across the plane normal to AB − BA in the vector part. [Palindromes lie exactly on the plane](foundation/ToN.lean#L10592). In the [current coordinates](foundation/ToN.lean#L10452) only the k component changes sign. |
| [Mirror on all trees](foundation/ToN.lean#L1744) | Refuted | Exchanging the ends cannot preserve parallel branching. Even without that condition, no bijection reverses [superposition](foundation/ToN.lean#L1756) or [structural substitution](foundation/ToN.lean#L1777) on all trees. |
| [Verifier agreement](foundation/ToN.lean#L9765) | Conditional | All [checked verifiers](foundation/ToN.lean#L9714) agree on the specified observations. The checks already require six codes, strict stage comparison and the quaternion operations. |
| [Closure under interaction](foundation/ToN.lean#L4544) | Partial | Decoders compose. Which other interactions must preserve the guarantees? |
| [Constructivity](foundation/ToN.lean#L42152) | Indexed | A program in N describes each observation of each claim. Inversion and replay use Lean. [No finite cutoff](foundation/ToN.lean#L42034) decides all Boolean predicates. |
| [Axiom dependencies](foundation/ToN.lean#L46230) | Checked | Lean reports no axiom dependencies for the audited results. Their explicit hypotheses still matter. |
| [Universality of the representation](foundation/ToN.lean#L42523) | Derived | For the given six constructors, every target algebra has a unique structure-preserving map from the generated image. The choice of encoding remains explicit. [All 84 valid modes](foundation/ToN.lean#L42569) have distinct readings and preparations. Modes include different frames of a single photon. |
| [Self-description](foundation/ToN.lean#L42152) | Exact for FTN.Stages | The indexed programs agree with derivability for all claims at all stages. A [single finite tree](foundation/ToN.lean#L42116) cannot preserve arbitrary predicate arguments. |
| [Computational universality](foundation/ToN.lean#L42464) | Simulation | Compiling a finite deterministic binary Turing table preserves and reflects every finite trace and halting on a two-sided tape. The evaluator uses structural observation and iteration. Popping the tape cannot be a bare finite expression. [Hurwitz traces](foundation/ToN.lean#L46189) agree at every step. |
| [Modified Hilbert II](foundation/ToN.lean#L41767) | Exact for FTN.Stages | Maximal judgments in the specified class agree exactly with the record verifier. The certificate of stage s becomes available precisely at later stages. This concerns the defined calculus, without a claim of same-stage self-certification or consistency of Lean. |
| [Theory of N](foundation/ToN.lean#L46230) | Combined | One verifier realizes the stated mathematical theory and [certifies the comparison ledger](foundation/ToN.lean#L46165). It rejects the claim that all archived predictions fit. |

## Observational comparisons

[Evidence.comparisons](foundation/ToN.lean#L46120) combines the archived
versions below. A correct calculation can report disagreement. The
inputs include quoted measurements, uncertainties, rounded model outputs
and parameter choices. Repeated targets and controls count separately.
The combined result excludes the energy derivation and mass gap.

- [November archive](foundation/ToN.lean#L45326), `fb603f7`. Among 373 entries,
  72 are inputs, 181 lack predictions and 120 are labelled derived. Of 112
  with errors, 21 lie within one quoted error, 23 within two, 29 within
  five and 83 beyond five. All four upper limits and three of four other
  intervals pass. Sgr A* falls outside its interval. [36 of 120](foundation/ToN.lean#L45997)
  pass at five errors or the quoted bounds. This count concerns that version.
- [Interval tests](foundation/ToN.lean#L44450), `be38ddf`. Of 97 fixed
  comparisons, 49 fall inside and 48 outside, including controls. Three
  exclusions are separate. Four finite-lattice diagnostics are outside the main result.
- [Stress tests](foundation/ToN.lean#L45768), `d4e7889`. The six observation
  files give 370 closed tests including 79 rejected alternatives, plus
  [45 variable-dependent tests](foundation/ToN.lean#L45957) under the
  archived parametrizations. Seventeen finite-lattice diagnostics are separate.
  For the scaled baryon target 61200 ± 400, the earlier 56600 fails.
  The revised two-source calculation gives 60805 and 61204 at input ratios
  6 and 8. At 10 it gives 60750, outside one error and inside 1.2.
- [Laboratory comparisons](foundation/ToN.lean#L45123), `9cd7cc0`. The
  384 rows cover 128 targets with repeated variants. There are 164 passes,
  12 tensions, 58 misses and 150 negative controls. [Photon tests](foundation/ToN.lean#L42784)
  separately give detector laws under the specified factorization and
  compare recorded values. The Grangier interval 0.18 ± 0.06 excludes the
  ideal zero at one error. The later bound admits zero.
- [Flavour](foundation/ToN.lean#L43068), [gauge](foundation/ToN.lean#L43573),
  [gravity](foundation/ToN.lean#L43858), [cosmology](foundation/ToN.lean#L44193)
  and [clock comparisons](foundation/ToN.lean#L46021) retain distinct inputs
  and assumptions. For example, the inflation count compatible with
  Planck, SPA and BK lies between 56 and 62. ACT combined requires 67
  through 87. [No single count](foundation/ToN.lean#L46012) passes all four
  under those cuts. The reductions differ and these cuts do not represent
  a joint likelihood.

## Numerals and operations

| Group | Operations | Meaning |
| --- | --- | --- |
| Algebra | `I`, `¬`, `·`, `B`, `W`, `M`, `S` | Left identity, polarity, unary application and composition, diagonal rules |
| Natural | `0`…`10`, `+`, `s`, `[1]`…`[3]` | Tick numerals, binary addition, successor and fixed scales |
| Sequence | `≫`, `≫₃`…`≫₈` | Store actions in execution order |
| Bits | `0₂`, `1₂`, `⊕`, `0₁₆`…`F₁₆`, `00₁₆`…`FF₁₆` | Binary digits, XOR on two bit leaves, nibbles and bytes |

The positive leaf `I` acts as a left identity. `⊙ I x` gives `x`.
Reversing the operands executes any sequences stored in `x`.
The [theory witnesses](foundation/ToN.lean#L8534) include `storedIdentity`,
which acts like `I` but has a different tree.

For example, [the theory](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L246) builds two new scales and applies
their composition to one. The result has 42 ticks.

```n
𝒩 [6] near       B [2] [3] near
𝒩 [7] near       + near [6] near
scaleProbe      B [7] [6] 1
```

A closed `6` is a numeral. The open `[6]` is a rule that scales a numeral.
The [product law](foundation/ToN.lean#L18935) takes two such rules and an input.
The same expression `⊙ l m` gives addition on natural chains and XOR
on bit leaves. The Lean proofs
[for naturals](foundation/ToN.lean#L19182) and [for bits](foundation/ToN.lean#L18633) establish
the two interpretations independently.

The mathematical discussion uses `⊤` for the positive leaf and `→` for a
root tick.

## Language and research notes

<a id="minting-categories"></a>
**Minting categories.** A closed mint such as `copy` takes no parameters,
yet the category it names can act on another category. Start an open
mint with `𝒩`, then give its name, parameters and prefix expression.

```n
I                     ⊙ ⊥ ⊥
copy                  ∥ I I

𝒩 pair near           ∥ near near
𝒩 + l m               ⊙ l m
𝒩 W f x               f x x
𝒩 exchange kira l m   ∥ kira l m kira m l

𝒩 join near           ↑ near
𝒩 join l m            ∘ m l

copies                W ∥ I
lifted                join I
stored                W join I
branches              exchange ∘ I ⊥
nested                exchange ↑ I τ
```

The first known symbol or repeated parameter starts the body. Parameter
names such as `l`, `near`, `m` and `kira` must be fresh and each must occur
in the body. Their spelling carries no type. The reader infers each
parameter's rank from all its uses. Rank zero takes a category. Rank
`k > 0` takes a primitive or a resolved rule with `k` category arguments.

The two definitions of `join` share a name. In `lifted` there is only
one argument. In `stored`, `W` requires a binary rule for `f`, so it
selects the second definition. A single body can also admit two readings.
In `branches`, `m` is a category. In `nested`, `m` is a unary rule.

Closed names are unique. Earlier native emitters permitted rebinding
a closed name. Give each step its own name when migrating such files.
Only open mints can share a name, and each closed mint must have exactly
one complete reading. The reader rejects ambiguity even if two readings
unfold identically. Neither declaration order nor expected output breaks
a tie. For example,
the two branches of `pair near` must agree. A future diagnostic could
explain why an expected `∥ I ⊥` has no solution.

<a id="selecting-a-root"></a>
**Selecting a root.** A closed expression can depend on declarations
from several files. Consider the following example.

```n
# values.n
𝒩 + l m             ⊙ l m
six                 W + three
three               τ τ τ zero
zero                ⊙ ⊥ ⊥
```

```n
# rules.n
𝒩 W f x             f x x
seven               + six τ zero
```

```n
# demo.n
answer              ∥ six seven
```

`values.n` needs `W` from `rules.n`, which in turn needs `six`.
The definitions have a finite order even though the files refer to
each other. The result pairs six ticks with seven.

**Can another file change an existing rule?** Yes. In a fresh directory,
start with this file.

```n
𝒩 f x y   y x
result    ∥ f ⊥ τ ⊥
```

Add a second file containing just `𝒩 y v   ↑ v`. Before the addition,
`f` takes two parameters and the left branch is `τ ⊥`. Afterwards
the first `y` starts the body, `f` takes one parameter, and the left
branch is `↑ ↑ ⊥`. Both readings pass. File order makes no difference.
Before the change the signature reads `f x/0 y/1 = y x`. Afterwards it reads `f x/0 = y y x`.

**What information does unfolding keep?** Compare `evolveLift` and
[`forkInside`](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L557). Their full trees are identical. Only the
second depends on `forkDeep`. A linear representation can store the entire
finite tree. Recovering the original web also requires the references
between mints.

**Is unfolding a rewind?** Looking up a definition follows a dependency
backwards. That edge need not be a tick. For example, an alias introduces
a dependency and leaves the entire tree unchanged. When each dependency
really is strictly earlier, edge count decreases along the search and
rules out a cycle. This alone says nothing about whether a computation
with no final state is contradictory.

Compare [two paths to the same result](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L564).

```n
pastCopy     ⊙ copy selfDual
pastLeaves   ⊙ leaves selfDual
```

`copy` repeats its input. `leaves` pairs the input with its dual.
Here `selfDual` is unchanged by polarity, so the result cannot tell
us which path was taken. [Lean proves](foundation/ToN.lean#L17734) the general
criterion using grafts. A graft replaces leaves while preserving the
stored tree. An interaction can also execute a stored sequence.

**What does an open mint buy us?** The right diagonal
passes the same input to both sides of a binary rule, transforming the
right input with a unary rule. The explicit application `·` fixes its arity.

```n
𝒩 S f g x     f x · g x

3₁₆            S ∥ ¬ 00₂
nextEdge       S ∥ s 1
fixedYes       S ⊙ ¬ yes
𝒩 [3] x         S + [2] x
```

The first two expressions pair an input with its [complement](foundation/ToN.lean#L19613)
or [successor](foundation/ToN.lean#L16676). Each pair can be produced by a
fixed left action. In `fixedYes` the input acts on its own opposite.
For any unary rule `g`, [two sequences](foundation/ToN.lean#L16689) distinguish
`S ⊙ g` from every fixed left action. In `[3]` a numeral is added to its double.

<a id="instruction-boundary"></a>
**Where does an instruction end?** The old expression
`run word A B C D E` could consume four bytes or a high half and two
bytes. Both readings could even emit [different programs](foundation/ToN.lean#L17105).

**Can a single definition still be ambiguous?** In
[these declarations](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L571), two middle parameters can exchange roles.

```n
𝒩 straight kira l m near   kira l m near
𝒩 crossed kira l m near    kira m l near
```

For `crossed ∥ ↑ ⊥ ↑ ⊥`, one reading passes `↑` as the first middle
argument and `⊥` as the second. The other passes `↑ ⊥` and `↑`.
[The results](foundation/ToN.lean#L17803) are `∥ ⊥ ↑ ↑ ⊥` and `∥ ↑ ↑ ⊥ ⊥`.
Using `straight` gives the same output on both readings. Either way,
a closed mint needs a single reading.

**What does a line capture about time?** A line gives an expression a
name. That lets us choose what evolves together. In the [N experiment](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L540),
choose either `≫ A ≫₃ B C D` or `≫₃ A ≫ B C D`. Use `I` for
all four operations and act on zero.

| What evolves | Inner block B C D | Inner block B C |
| --- | ---: | ---: |
| Nothing | 0 | 0 |
| Whole sequence once | 4 | 4 |
| Inner block once | 3 | 2 |

The two stored trees differ from the start. Their actions agree through
every global tick. With a local tick, D evolves in just one reading.
Naming the block fixes the scope. Applying `τ` advances it.

The two positions for evolution also matter on a single lift.

```n
𝒩 clockInside near  τ ⊙ I near
𝒩 clockOutside near ⊙ step near
```

Both give the successor on every natural. On `lift`, one tick appears
inside the lift and the other outside it. If the operation must be a
single Compass advance, only the inside result qualifies. This is a
[mathematical selection rule](foundation/ToN.lean#L16858).

For a fixed interpretation, [two observations](foundation/ToN.lean#L17038) have a
precise scope. With an input X evolving by `τ`, the full unfolded outputs
at X and τ X determine every later output on that orbit. The tick count
at each position has a starting value and a constant increment. This
also holds when some inputs stay fixed and others evolve together.
Observing the whole orbit of zero still cannot tell the two clocks apart.

**Can the Compass settle every reading?** Compare two explicit rules.

```n
𝒩 forkDeep near     τ ⊙ near lift
𝒩 forkShallow near  ⊙ τ near lift
```

At `I`, the first ticks inside the lift and the second ticks outside.
On every input free of stored sequences, both pass the Compass, both
increase height by one and both have equal tick counts. Their [possible
futures are disjoint](foundation/ToN.lean#L17183). Requiring the intermediate
state `τ X` [selects the second](foundation/ToN.lean#L17193). A new fork can still
occur [after any number of shared ticks](foundation/ToN.lean#L17204).

The stronger condition that a unary N expression advance or preserve
**every** input forces a [fixed number of leaf ticks](foundation/ToN.lean#L17121).
Every duration is possible. Specifying the duration then determines
the output, even if several expressions produce it.

**When are structure and dynamics the same?** For any tree A, compare
`τ A` with `⊙ A ○`, where `○` is one empty step. [They agree exactly
when A contains no sequence](foundation/ToN.lean#L14229). Both readings use the same
continuation. Interaction executes the stored sequences first.

**Identity is a behavior.** In the [archived category laws](https://github.com/near-research-org/N/blob/738f3c9693434e0ff155b7c9744de0b8a83bc86a/ToN/Kernel/Category.lean#L50-L63)
identity leaves its input unchanged. Both `⊤` and `∘ ⊤ ⊤` do this. Evolve
each and run on `⊤`. The first gives one tick, the second gives two.
[Only the bare positive leaf](foundation/ToN.lean#L14243) agrees with the identity
both now and after advancing both operators once.

**Where the two sixes meet.** Starting with `⊥ ↑ ∥ ∘ τ ⊙`, recover
`⊤` as `⊙ ⊥ ⊥`. Then `τ ⊤` gives one tick, and applying that tree to
`X` gives `→ X`. On `↑ ⊤`, the [two orders](foundation/ToN.lean#L9664) give
`(1, 2, 2, −4)` and `(1, 2, 2, 4)`. The reflection exchanges these
two results. It leaves the sign at the end of the chain intact.

**What picks the names?** The [archived action](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/discrete_quantum_numbers.n#L159-L165)
sends a vector `v` to `u v ū` and a spinor `q` to `u q`. Replacing `u`
by `−u` [leaves the first unchanged and negates the second](foundation/ToN.lean#L11231).
For `↑ ⊤` and `↑ ⊥` the [differences between the two tick orders](foundation/ToN.lean#L11556)
are `−8k` and `+8k`. Any reading that recovers that difference has to
distinguish the two inputs. Only its spinor component can do so.

**What carries the history?** The same two flags, `unit` and `half`,
appeared under [Hurwitz](https://github.com/near-research-org/N/blob/b962964e8d02fe1550724e931cd0c04f08187d88/stdlib/ToN.bend#L3-L5),
[Spacetime](https://github.com/near-research-org/N/blob/8b2adfcdaedb5aba71903b37a015fff21a89d349/stdlib/ToN.bend#L3-L5)
and [Particle](https://github.com/near-research-org/N/blob/487ee2769c06789f0f28f1f1e4106430ad16541a/stdlib/ToN.bend#L1-L3).
After [four named shells](https://github.com/near-research-org/N/blob/b9f3245a32ed27672ee8a8bb2ad2106fe18bd547/stdlib/ToN.bend#L1-L6)
replaced the flags, a [signed leaf carried a whole history](https://github.com/near-research-org/N/blob/699e1401a7683791311d7cc591a3f38ab39a5ebc/stdlib/ToN.bend#L1-L14).
Today the [physical reading](foundation/ToN.lean#L13988) requires recovery of signed
motion. Identifying a particular particle would require explaining its
observable behavior over time.

**Where does the fourth quaternion direction appear?** On a signed
chain, take `lift` as i and `step` as j. Then `evolveLift` gives ij = k,
while `tickLift` gives ji = −k. The [archived photon calculation](https://github.com/near-research-org/N/blob/d4e78893189ce382d2a8e71368f5d689bd219638/world_model/lib/photon.n#L87-L95)
extracts k as (ij − ji)/2. In the [faithful chain reading](foundation/ToN.lean#L9664)
the same two orders differ by 8k.

Two bits can label either the four [shell profiles](foundation/ToN.lean#L10643)
or the four [quaternion axes up to sign](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L293). Their products
differ. [Presence combines by OR](foundation/ToN.lean#L10678), so combining a
profile with itself preserves it. Axis labels combine by XOR, so every
axis squared returns to the scalar axis. No relabeling preserves both
products. The four structural symbols are a third grouping with
different roles and numbers of arguments.

Read a **shell** as the contents of one step. The four names tell you
which features are present. The unfolded tree also records their order,
the signs and the branching inside the step.

| Mint | Read as | Tick placement matters along a path | More ticks at the leaves |
|---|---|---|---|
| `○` | Vacuum | No | No |
| `ψ` | Spinor | Yes | No |
| `V` | Vector | No | Yes |
| `coupled` | Spinor and vector in the same step | Yes | Yes |

**One step or two?** In the [N examples](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L501), `○` is one empty
step. Birth has no steps. `lift` and `copy` contribute features before
a step closes. Read the prefix expressions from the inside out.

```n
○              step
ψ              ⊙ lift ○
V              ⊙ copy ○
coupled        ⊙ lift V
otherOrder     ⊙ copy ψ
twoShells      ⊙ ψ V
```

All three final lines give both features. The first two use one boundary
and arrange the features differently. The third uses two boundaries.
[Lean distinguishes all three trees](foundation/ToN.lean#L13826). The choice to
put the pile outside the fork in `coupled` is a convention. The history
fragment permits [only identical branches](foundation/ToN.lean#L11947) and contains
no sequences. The earlier six-symbol result concerns all of N with
unindexed inputs.

**Why a direction emerges.** A root tick puts a new step before existing
work. A leaf tick extends the work already there. On `ψ` the distinction
is visible with [three small programs](foundation/ToN.lean#L13835).

```n
atRoot  ⊙ τ ⊙ ⊥ ⊥ ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
atLeaves  ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
nextVacuum  ↑ ⊙ τ ⊙ ⊥ ⊥ ⊙ τ ⊙ ⊥ ⊥ ⊙ ⊥ ⊥
```

Ask whether the completed tree is exactly `→ ↑ → ⊤`. For `ψ` the
answer is settled. Every completion starts with `↑`, so the answer is
no. A root tick reopens the question because the final leaf can now
be `⊤` or `⊥`. A leaf tick keeps it settled. On a
history, [right action by the vacuum](foundation/ToN.lean#L11815) already computes
this leaf tick. On general N trees, `⊙` executes sequences while `τ`
preserves them.

For a concrete information budget, leave three positions in a history
with a known sign. There are 64 possible completions. Committing one
shell leaves 16, reducing the optimal budget from six bits to four.
This counts alternatives at a fixed horizon. The stored history itself
[can still be recovered](foundation/ToN.lean#L12520). In the quaternion reading,
averaging the two orders for `↑ ⊤` instead gives [25 = 9 + 16](foundation/ToN.lean#L13598)
in squared length. These are different measurements. Neither calculation
assumes a distribution over inputs or a physical unit of energy.

**Why the three meanings of minimality matter.** On three states, a
directed triangle and a path with arrows both ways each let every state
reach every other state. Neither graph can lose an edge. The triangle
uses three edges and the path uses four.

In a separate enumeration of all 1,048,576 loop-free directed graphs on
five labeled states, grouping by reachability gave 6,942 classes. Of
these, 4,436 had one irredundant graph and 236 had irredundant graphs
of different sizes. The count tests each edge by deleting it and checking
whether its endpoints remain connected in the same direction.

The graph counts above are a separate calculation.

### One probe with two readings

The [same line](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n#L581) lets you test a binary rule or move a tick
across a unary rule. Each call below fixes the roles of its arguments.

```n
𝒩 observe kira l m   ∥ kira l m ∥ kira τ l m kira l τ m
```

| Call | First branch | Second branch | Third branch |
| --- | --- | --- | --- |
| `observe ⊙ 0 0` | `0` | `1` | `1` |
| `observe [1] s 0` | `1` | `2` | `2` |
| `observe [1] [2] 0` | `0` | `1` | `2` |
| `observe [1] storedScale 0` | `∘ 0 0` | `∘ 1 1` | `∘ 2 0` |
| `observe run storedScale 0` | `0` | `2` | `2` |

In the [binary reading](foundation/ToN.lean#L19516) we vary one input at a time.
Reversing `⊙` passes all three tests at `0 0`, so the two orders agree
on every numeral pair. Change the starting point to `lift I` and the
third test places the tick on opposite sides of the lift.

In the [unary reading](foundation/ToN.lean#L19534) the last two branches compare
evolving the output of `l` with evolving its input. For fixed N rules,
if the outer observer `kira` sees agreement at one step, it sees agreement
for every step from that start. The last two rows show why the choice
of observer matters. `[1]` preserves both children of the sequence.
`run` executes it on `I`, losing where the two ticks were stored.
The [stronger result](foundation/ToN.lean#L19571) holds for any positive numeral
`m`. The sequences `∘ m m` and `∘ [2] m 0` store their ticks differently,
yet they act identically on every argument after any equal number of
additional steps.

### Source and unfolded form

In the timed basis, let S be the first sample of the positive reference
wire. The notation `X[t]` reads a state at elapsed time t.

| Earlier spelling | Reading with five symbols and time |
| --- | --- |
| `⊤` | `⊙ ⊥ ⊥` |
| `† X` | `⊙ ⊥ X` |
| `→ X` | `⊙ S X` |
| `τ X` | `X[1]` |

Internally, unfolding leaves six structural forms, `⊤ ⊥ ↑ → ∥ ∘`.
In [foundation/ToN.n](https://github.com/near-research-org/N/blob/3a13a348f0208ac9c10f8953023fdf5537edd32d/foundation/ToN.n), `⊙ step lift` ticks the root of the lift, while
`τ lift` reaches the leaf inside it.


`N.uniformBasis` proves
minimality among subsets of the nine symbols for expressions on arbitrary
inputs. `N.structuralBasis` proves unique decomposition, and
`N.exactlyFunctors` identifies the three operations that distribute
over parallel branches in their first argument.
