# Where standard physics fails or patches, and what our theory says

Every item here is a row in [suite/RESULTS.md](suite/RESULTS.md) (`suite/run.py`). Started
2026-11-04. The aim is the whole of physics as one suite, to narrow the theory down.

## General relativity

| where | standard physics | our theory now |
| --- | --- | --- |
| weak field (Mercury, light, Shapiro, GP-B, Double Pulsar, S2) | passes | passes |
| black-hole shadow | passes (EHT, ~10%) | 1.060× Einstein, inside today's error; circular light orbit at 4GM/c² instead of 3 (`shadow.py`) |
| horizons | singular centre, information paradox | no horizon yet: radially outgoing light always escapes; needs the clock rule |
| singularities, quantum gravity | breaks down | open |
| orbit shrinking | passes | needs the emission rule (locked spins carrying energy) |

## Cosmology (`cosmos.py`)

| where | standard physics and its patch | our theory now |
| --- | --- | --- |
| dark night sky (Olbers) | finite age and expansion | Pedro's infinite universe fails if unchanging and lit forever |
| total pull of an infinite universe (Seeliger) | sidestepped by expansion | undefined: points at the centre of whatever region is summed; must be defined, and is where c should come from |
| expansion, redshift | the Big Bang; T_CMB = T₀(1+z), supernova time dilation | open; an unchanging universe fails both |
| CMB, acoustic peaks | hot early plasma plus dark matter | open |
| dark energy | Λ, put in (DESI hints it evolves) | candidate: Λ = 3/L², with L the cutoff of the whole-universe pull |
| dark matter in galaxies | unseen mass | same L gives a₀ = c²/2πL = 8.7×10⁻¹¹ m/s²; flat curves, Milky Way 205/183/179 against 230/215/200 km/s |
| dark matter in clusters, Bullet Cluster, CMB third peak | unseen mass | open, the hardest case for any modified pull |
| Hubble tension | unresolved: 73 vs 67 | open |
| matter over antimatter | unresolved: Standard Model CP violation is too small | open; the lock's hand is the natural place |
| lithium-7 | unresolved: 3× too much predicted | open |

## Standard Model (STANDARD-MODEL.md)

| where | standard physics | our theory now |
| --- | --- | --- |
| spin 0 / ½ / 1, and g = 2 | put in (Dirac, Higgs) | from the share of energy that circulates in the lock; g = 1/spin |
| CP violation (kaons 1964, B mesons 2001, direct T violation 2012, Λb baryons 2025) | a CKM phase, which needs 3 generations | the same counting: 3 wobble modes give 1 irreducible clock phase; why 3, open |
| neutrino mass and oscillation | the Standard Model had massless neutrinos (patched) | wobble means mass; oscillation is beating clocks |
| strong CP (θ < 10⁻¹⁰) | unexplained (axion proposed) | open |
| masses, generations, Koide (0.666664 vs ⅔) | put in | open: three holding strengths |
| neutron lifetime (beam vs bottle) | unresolved | open |
| proton stability | not predicted | open |
| W, Z masses, Higgs | Higgs mechanism | must be a locked spin plus a spin-0 part |
| confinement, Regge lines | QCD; strings for Regge | the constant holding pull, moving with the quarks: slope 0.88 matches |

**The decay Pedro remembered** is most likely CP violation in Λb⁰ baryons, LHCb 2025: a proton
with a down quark swapped for a bottom quark, decaying differently from its antiparticle. The
first case was neutral kaons in 1964. Forward and backward in time were shown to differ directly
in B mesons in 2012.

## The birth rule as cosmology (2026-11-04, a first look)

- **Home and finite reach.** A universe made by the birth rule (GRH/src/iterations/075) counts from
  home, the Big Bang (MODEL.md §1). At any time it holds only the centers born so far, and the newest has period equal
  to the age. So:
  - **Olbers is fixed:** the age is finite;
  - **Seeliger is fixed:** the sum of the pull is finite at every time.
- **The cutoff is the age.** If the cutoff of the whole-universe pull is L = c × age
  (1.31×10²⁶ m):
  - **dark energy:** the length from Λ is 1.65×10²⁶ m, a ratio of 0.79;
  - **the galaxy scale:** a₀ = c/(2π·age) = 1.10×10⁻¹⁰ m/s², against galaxy fits of
    1.2×10⁻¹⁰;
  - **c from the universe's pull** (c² = 2πGρL²) needs ρ = 1.3×10⁻²⁶ kg/m³, against the critical
    density 8.5×10⁻²⁷.
- **These are the known large-number coincidences** (Dirac, Mach, a₀ ≈ cH₀/2π). Here they follow
  from one assumption: the universe's reach is its age.

**Tested** (`suite/cosmology.py`, Pantheon+ data in `suite/data/`):
- **Coasting passes:** Olbers; T₀(1+z) and (1+z) time dilation; age 13.9 Gyr; a₀ = 1.09×10⁻¹⁰.
- **Supernova distances get most of the way** without dark energy: χ² 773, against 681 standard
  and 1331 matter-only, with diagonal errors.
- **Coasting fails the CMB's first peak** (ℓ ≈ 2–38 against 220) **and deuterium.**
- **What the data ask.** The CMB asks for stretching like age^(2/3) since recombination. The
  sieve's own reach grows like age^(½).

**Two reaches** (`suite/cosmology2.py`).
- **The model.** Early, the sieve's reach √age; late, the newest period.
- **The switch.** Set from the light elements at z = 47.
- **What it predicts.** CMB release at 556 kyr (380 measured); first peak ℓ ≈ 298 (220 measured).
  One order of magnitude better than coasting. The switch is not yet derived.

**FIT of three eras** (`suite/cosmology_fit.py`, a fit, not a prediction).
- **The eras the data want.**
  - t^(½) until z ≈ 3000;
  - t^0.64 until z ≈ 1;
  - then t^1.12.
- **The middle exponent.** Fixing it at the birth rule's 0.624 fits nearly as well (misfit 760
  against 739 free); fixing it at ⅔ is worse (771).
- **The rule to find.** What decides which reach the universe stretches by at each age.

**FIT with all three exponents from the birth rule** (½, 0.624, 1; only the switches fitted).
- **Switches** at z = 3844 and 2.78.
- **What comes out.** CMB at 420 kyr, first peak ≈ 223; light elements at 225 s; age 13.86 Gyr.
- **Supernovae** stay at the coasting level.

## Dark matter and Λ, tried in order (2026-11-04)

1. **The galaxy scale a₀ = c/(2π·age), on a cluster** (`suite/cluster.py`, Coma, approximate
   literature gas profile).
   - **Result.** Short of the pull needed to hold the hot gas by 1.8–3.9×. Visible matter alone is
     short by 9–14×.
   - **The same failure as every modified pull.** Clusters need unseen matter.
2. **A late push from Pedro's own pull** (`suite/push.py`).
   - **The idea.** Receding matter pulls by the factor 1 − 3H²d²/c², and pushes beyond
     d = c/(√3 H). Summed over the reach c × age, this gives
     ä/a = −(4πG/3)[ρ_m(1 − 3(Ht)²) + 2ρ_r].
   - **It runs away.** The push starts as soon as Ht > 1/√3, already in the matter era. Age
     0.08 Gyr, CMB scale 11.
   - **Reading.** The expansion is periods stretching, not motion, so it does not enter the speed
     factor.
   - **Λ is still open.** Also, any convergent rule for summing a uniform universe's pull gives no
     net pull at all, so it gives coasting, not acceleration. The late push needs a genuinely
     repulsive ingredient.
3. **Dark matter as a kind of spin (candidate).** The weak force sees only the left-handed lock,
   so a reversed-hand neutral spin (a sterile neutrino) would feel only the pull. It would be
   invisible, collisionless, and could be cold if massive. Its abundance (5.4× visible) and mass
   need a rule.
