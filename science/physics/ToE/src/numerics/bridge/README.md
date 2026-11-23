# Where the whole-universe pull meets ζ (experiments 004–005)

The question. Pedro's universe is infinite with no thinning, so the sum of its pull diverges
(Seeliger). ζ is how mathematics sums divergent sums. Do they meet?

## 004 (`bridge.py`, `bridge.txt`)

**1. In 3D, potential and pull sit on the two sides of ½.**
- **The sums.** In a uniform universe the n-th nearest particle is at distance ~ n^(1/d). The
  potential sum Σ 1/r^(d−2) behaves like ζ((d−2)/d), and the pull sum Σ 1/r^(d−1) like
  ζ((d−1)/d).
- **The mirror.** ζ's functional equation pairs s with 1 − s. The two exponents mirror each
  other across ½ only when d = 3: ⅓ + ⅔ = 1.
  - ζ(⅓) = −0.97336, recovered from ζ(⅔) by the functional equation.
  - In 2D the pull sits exactly on ½. In 4D the potential does.

**2. Summing the ζ way throws away exactly the part that could give c.**
- **The split.** The partial sums are N^(1−s)/(1−s) + ζ(s) + …: the growing part is the size of
  the universe, and ζ(s) is what is left (checked: −0.866, −0.950, −0.968 → −0.973).
- **What is left is local.** For cosmic matter it would give c² ≈ 10⁻³⁷ m²/s², not 9×10¹⁶.
- **So if c comes from the pull of the whole universe, it is the growing part.** That needs a
  cutoff L, not ζ summation. With L = 1.65×10²⁶ m (from Λ) and the critical density, the
  growing part is 2πGρL² = 9.7×10¹⁶ ≈ c². In standard cosmology that is an identity (a flat
  universe), so it is consistent but not a prediction.

**3. RH, read as physics.**
- **The setup.** Put a universe's distances at the primes and let s be the exponent of the
  pull. The pull is P(s) = Σ_p p^(−s), the prime zeta function.
- **The equivalence.** P(s) = log ζ(s) − Σ_{k≥2} P(ks)/k, and the correction is smooth for
  Re s > ½. So:

  **RH ⇔ the pull of a prime universe is finite and smooth for every exponent with Re s > ½
  (except s = 1).**

- **Checked numerically.** Along the line through the first zero (Im s = 14.1347), |P| grows
  without bound as σ → ½: 1.9, 2.8, 3.5, 5.1, 7.4, 9.7. Two units higher it stays near 1.28.
  The pull blows up only where ζ vanishes.
- **The edge.** The spin law (001–002) lives exactly at that edge, σ ≤ ½.

**4. Continuing past s = 1 picks a hand.**
- **The branch.** For real s < 1, ζ(s) < 0. Continued around the pole at s = 1, log ζ gets
  −iπ going over the top and +iπ going under. At s = ⅔: 0.8951 ∓ 3.1416i.
- **The link.** A sum continued into the strip has to choose a sense around the pole. This is
  an observation about the lock's open question ("why left"), not a derivation.

## 005: recurrence (`recurrence.py`, `recurrence.txt`)

**The prime spins as a dynamical system.**
- **The state.** Sticks p^(−s) turn at speeds log p: in N1, the prime gears τp all turning
  together. Their state at time τ is ζ(s + iτ) on a small disc.
- **Voronin (proved).** The state comes arbitrarily close to every analytic state with no zeros
  in the strip.
- **Bagchi (proved, 1981).** RH ⇔ the state comes back close to ζ itself with positive frequency,
  for every disc in ½ < Re s < 1 and every closeness (strong recurrence). RH is the statement that
  ζ is one of the states the prime spins keep visiting.

**Measured (`recurrence.txt`).**
- **The first try returned nothing** (`recurrence_first.txt`). Around s = ¾ on the real line
  there were no returns up to τ = 3000, because ζ(¾) = −3.44 sits near the pole and is a rare
  value.
- **At a typical place it settles.** Around ¾ + 50i, radius 0.05, τ up to 3000 in steps of ¼,
  the fraction of times the state comes back within ε is steady from τ = 500 on:

| ε | 0.5 | 0.3 | 0.2 | 0.1 |
| --- | --- | --- | --- | --- |
| fraction of returns | 21.5% | 8.0% | 3.3% | 0.6% |

- **Closest return:** 0.020, at τ = 2057.75.
- **What it means.** The frequencies are steady and positive, as Bagchi's form of RH says they
  must be. Numerics cannot show they stay positive for every ε.

## 006: the arrows compress no better than coin flips (`compression.py`)

**Pedro, 2026-11-05.** Building something virtually means building the thing; every model is a
compression, and the limit of compression is the thing itself.

**The test.** First 2 million arrows μ(n), against coin flips with the same zeros, squeezed by
general compressors:

| | lzma | bz2 | zlib |
| --- | --- | --- | --- |
| μ(n) | 289,640 | 316,202 | 374,391 |
| coin flips, same zeros | 289,796 | 316,099 | 374,019 |
| χ₄ (a repeating pattern) | 420 | 128 | 1,963 |

**What it shows.**
- **No shortcut.** The arrows have a short description, the birth rule itself, but no shortcut:
  to anything not running the process they look like coin flips.
- **Pedro's principle, said for the primes.** Their shortest description is the process that makes
  them. Near's Hypothesis (074) is the same statement with a cost bound, and RH is its corner for
  readers cheap in both drawings.
- **The same square root.** RH's √N balance, and gravity's √N weakness if it is the same thing, are
  what being one's own shortest description looks like when counted.

## 007: gravity as the square of composed spins, and RH's pair floor (`self_compose.py`)

**Pedro, 2026-11-05.** Gravity is a particle's own spins composing with everything. The first-order
part, direction, is magnetism and averages out. The second-order part, the size, is a square: always
positive, so it only pulls, and it is weak (√N).

**In the birth rule.** At tick n the home centers up to √N compose their arrows.
- **The square.** The total squared over ticks is J(N), a square that is never negative.
- **The pair floor.** RH's pair floor Q(N) (079) differs only by pairs that share a center. Q counts
  the shared part twice, as if it composed with itself; J counts it once.

| N | J (square) | Q (RH) | Q/√N | shared part S = J − Q |
| --- | --- | --- | --- | --- |
| 10⁴ | 4,581 | 25 | +0.25 | 4,556 |
| 10⁵ | 44,336 | 42 | +0.13 | 44,294 |
| 10⁶ | 440,025 | −208 | −0.21 | 440,233 |

**What it shows.**
- **The square is almost all self-composition.** J ≈ 0.44 N, and the shared-center part carries
  almost all of it. Q is their tiny difference.
- **The bound so far.** The most negative Q/√N up to 20,000 is −0.62, at N = 95.
- **RH in these terms.** Composing with one's own spins never outweighs the whole square by more than
  √N.
- **The physics question this becomes.** Why the self-composition of spins can never exceed the
  energy of their composed square.

**Sharper (Pedro: "that's just the prime powers").**
- **Where J and Q differ.** Only where a petal repeats. Merging 6 and 10 as a product gives 60 = 2²·3·5:
  the shared petal 2 appears twice, as a prime power. Merging them by coming home together (the lcm,
  30) counts it once.
- **"Almost all" is trivial.** Q = 2M(√N) − M(N) is small, so the repeated-petal part must nearly
  equal J.
- **The arrow is exclusion.** μ is 0 when a petal repeats and (−1)^(petals) otherwise: Pauli
  exclusion and the fermion sign. This is the primon gas (Julia; Spector 1990): primes as fermions
  with energies log p, and μ as the fermion sign. Exclusion comes from the frame (Finkelstein–Rubinstein).
- **RH, read this way.** Counting a fermion twice (Q) never gains more than √N over the
  exclusion-respecting square (J).

## 008: do fermion inequalities bound RH's pair floor? (`fermions.py`)

**The setup.** Primes as fermions with energies log p (the primon gas). The states up to energy log N
are the squarefree n ≤ N, each with fermion sign μ(n).

**1. Exclusion controls only unsigned counts.** Fermion states over all states up to N: 0.608000
(10³), 0.607940 (10⁵), 0.607929 (10⁷), approaching 6/π² = 0.607927. That is the kind of fact behind
degeneracy pressure and the Lieb–Thirring inequalities. They are proved, but they never see the sign.

**2. RH is about the sign.**
- **The measured walk.** The average sign is M(N) over the number of fermion states. Its largest
  |M(N)|/√N for 10³ ≤ N ≤ 10⁷ is 0.472, and the fitted growth exponent of |M(N)| is 0.494.
- **The physics reading.** In physics, a sign that averages away like e^(−ΔF × size) is the fermion
  sign problem. RH says the primes' sign gap is exactly ΔF = ½ per unit of log N: the equal split
  again.

**3. The pair floor splits into a square and a remainder.**
- **The split.** Q = N·(Σ_{a≤U} μ(a)/a)² − F, with F = Σ μ(a)μ(b){N/(ab)}.
- **Where the difficulty is.** The square part is positive (9.7, 1.4, 19.5 at N = 10⁴, 10⁵, 10⁶). All
  of RH is F (−15.3, −40.6, +227.5; F/√N = −0.15, −0.13, +0.23).

**Conclusions.**
- **Exclusion alone cannot give RH.** It bounds the zeros, not the signs. The general fermion sign
  problem is NP-hard (Troyer–Wiese 2005), the same kind of hardness as Near's Hypothesis.
- **What does give it, in physics.** Sign problems disappear when a symmetry pairs + and −
  configurations, most often time reversal (Kramers pairing; Wu–Zhang 2005).
- **That matches 076.** RH is equivalent to the walk being conservative, that is time-reversible, in
  scale-time.
- **The missing law, in physics terms.** A time-reversal-like pairing of the prime fermions'
  configurations.

**Pedro, 2026-11-05: not time reversal, the sign switches at births.**
- **Each born center flips the sign once:** a tick's arrow is the product over its petals.
- **A square flips it twice and so undoes it:** that is λ; μ instead excludes it.
- **For the whole universe the pairing is exact.** Every tick after the first has its sub-centers
  paired by toggling a born center, so Σ_{d|n} μ(d) = 0.
- **RH's pair floor uses only centers up to √N** (U = √N in M(N) = 2M(√N) − Q(N), 079). That is the
  birth rule's deciding reach, the age^½ law of the cosmology fits.
- **RH, in these terms.** The births' sign pairing, exact for the whole universe, survives to within
  √N when only the centers inside the deciding reach take part.

## 009: the births' pairing as the reach shrinks (`reach.py`)

**The setup.** The pair sum is Q_U(N) = Σ_{a,b≤U} μ(a)μ(b)⌊N/(ab)⌋.
- **At or above √N the pairing closes exactly:** Q_U = 2M(U) − M(N), so above the deciding reach the
  leftover is just the walk.
- **Below √N the gap** D_U = Q_U − (2M(U) − M(N)) is the pairs of centers both beyond the reach whose
  merge still fits under N.

| U/√N | 1.0 | 0.8 | 0.6 | 0.4 | 0.2 | 0.1 | 0.05 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| \|gap\|/√N, N = 10⁶ | 0 | 0.05 | 0.25 | 0.26 | 1.13 | 1.17 | 0.63 |
| \|gap\|/√N, N = 10⁸ | 0 | 0.16 | 0.31 | 0.22 | 0.36 | 0.40 | 0.91 |

**What it shows.**
- **No cliff at the threshold.** The pairing degrades gently: even with the reach at 1/20 of √N, the
  gap stays at the √N scale (≤ 1.2√N).
- **The beyond-reach pairs also balance at √N.** The cancellation is the same size at every reach:
  scale-free, like the reaches themselves (077).
- **This is consistent with RH and does not prove it.** The threshold is not where RH is more
  exposed. The square-root balance holds the same way on both sides.

## RH as the consistency of two times (2026-11-05)

**Pedro's model has two true directions of time:** ticking (+1) and growing (×, composing). Energy is
conserved along any true time (Noether). Conserved energy in growing time is RH: every zero-wave stays
the same size in log x (076, Hilbert–Pólya).

**So RH ⇔ the birth rule, defined by ticking, is consistent with growing being a true time.** This is
the same place as 078's scale-transfer gap and Connes' scaling flow, now as a statement about the
model's time.

## Status

- **Theorems.** The equivalences in 3 and 005 are known (log ζ analyticity; Bagchi). Their
  physical reading is ours.
- **Numerics.** 1 to 4 and the recurrence frequencies are experiments, not proofs.
- 2 is a constraint on Pedro's c: it must come from the
  universe's size (a cutoff), because ζ summation removes it.
- **What N1 needs.** The recurrence statement, in the gear notation: the prime train comes back
  near its own state.

## 010: equal power at every size is RH (`../../suite/ripples.py`)

**The physics.** The early universe's ripples have nearly equal strength at every size. The
births' sign wobble M(x) = Σ_{n≤x} μ(n) was measured the same way, as the power of M(x)/√x per
doubling of x. It is equal at every size up to 10⁸: tilt −0.005 ± 0.014.

**The classical equivalence (Mellin–Plancherel).**
- **The identity.** ∫₁^∞ M(x) x^(−s−1) dx = 1/(s ζ(s)) for Re s > 1. By Plancherel,
  ∫₁^∞ M(x)² x^(−2σ−1) dx = (1/2π) ∫ |1/((σ+it) ζ(σ+it))|² dt wherever both sides make sense.
- **The statement.** The wobble's total power, faded by x^(−2σ), is finite for every σ > ½ exactly
  when 1/ζ has no poles right of the critical line, i.e. RH. In words: **RH ⇔ the births' wobble
  has equal power at every size, up to slower-than-any-power growth.**
- **The easy direction.** If |M(x)| ≤ C x^(½+ε), the faded power is finite for σ > ½ + ε. The other
  direction needs the analytic continuation.

**Status:** a known equivalence written in the physics' words, with numerics to 10⁸. It does not
prove RH.
