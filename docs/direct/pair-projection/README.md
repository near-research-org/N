> **Historical research (2026-11-16):** The canonical working syntax is
> [NOTATION.md](../../NOTATION.md). The earlier time-based version and the
> syntax-repair instructions below are set aside; they do not direct current
> language work. See [the notation archive](../../NOTATION-HISTORY.md) for
> the earlier specification and its unresolved interpretation questions.

> **Update (2026-11-11):** `GapFTN.lean` now ends at `FTNGap.Gap`
> (`../continuation-audit/FTNGap.lean`; plain statement in
> `../continuation-audit/FTN-gap-PDE.txt`). The checkpoint note below is
> kept as history.
>
> **Saved checkpoint (2026-11-10):** the corrected coefficient syntax,
> selected integral, and constructed-reference RH reduction are saved in
> [the checkpoint status](../../../src/research/direct/pair-projection/checkpoint/STATUS.txt) and
> [the complete gap statement](../../../src/research/direct/pair-projection/checkpoint/FTN-gap.txt).
> The current obligation is one uniform comparison, not an unsolved PDE.
> The older audits below retain their historical scope and terminology.

> **Historical syntax calibration (2026-11-11).** Follow
> [the canonical specification](../../NOTATION.md) for current work.
> Pedro confirmed that `2^τ` is one full turn, during which ε makes two turns,
> and clarified that ε is a priorless version of e and base 1. The older
> expression-to-position mapping documented below instead reads the coefficient
> as shared ε time. It is not a faithful implementation of that calibration.
> “Native” in historical theorem names is not evidence of syntax fidelity.
> General normalization and the precise meaning of “priorless” remain under RQI.
> The confirmed shorthand `ε^τ` / `p^τ` now compiles. Expression multiplication
> has been removed; no extra integral wrapper or composition dot is FTN syntax.

# The RH gap: conventional encoding and remaining syntax obligation

**Syntax status:** the user rejected the F/DF and observation-product display as
FTN syntax. The equivalences below remain mathematical results for the existing
Lean target; they do not complete the requested syntax repair. See
`docs/NOTATION.md` for provenance and the remaining interpretation obligation.
The product counterexamples below do not refute composition understood as
simultaneous origin-meeting. `FTNSyntaxSemantics.lean` checks that distinction
against the unchanged FTN core.

The user has already specified ε as the normalization. Do not request an
additional conversion operation from the user. The problem to repair is the
implementation's claimed correspondence to that syntax.

`FTNSyntaxSemantics.lean` proves that the old PDE source `spinAt` is zero at 3,
and so cannot equal any continuous prime-spin position. It also proves the
prime position's existing expression through ε and its retained time coefficient.
`OriginIntegralSemantics.lean` identifies a second failed substitution: keeping
the same base family but observing the origin rule at the actual real time
gives an ordinary duration integral of t. At 2 this is 2, while the primitive
used in the RH proof is 0. The corresponding squared quantities are 4 and 0.
These tests do not define the user's ε-integral or refute FTN composition.

The exact `N.integral` selector is also checked. Instantaneous origin observations
have no `IsIntegral` witness: their almost-everywhere value forces slope 1, but
the prescribed slope at 2 is -1. The selector consequently returns its default
zero, which differs from `force 1 = 1`. The zero is a fallback in the implementation,
not an evaluated FTN distance. See `not_isIntegral_currentOriginReading` and
`existing_origin_pair_ne_RH_quantity`.

`FTN.lean` and `Isomorphism` are unchanged. All quantities here are derived.
The continuous positions `ball p t` and the integer readings `spin n` are
distinct; composite indices are not called prime spins.

## Checked expression

`SharedTimeIntegral.lean` proves the single-time product rule using the
existing FTN integral and derivative operations:

    integral (f · G + F · g) = F · G

when F and G are their zero-starting primitives. Applied to the existing
accumulated reading F = `force`, it proves

    integral (2 · force · derivative force) t = force t².

`PrimeSpinIntegral.lean` expands the source using the actual prime-spin positions
and the existing `N.arrow` observation branches. It proves the expansion equals
`spinAt` and its primitive equals `force`. No extra observation law is assumed.

At natural-number t, the resulting integral equals the original `pairProjection t`
exactly. It also equals the diagonal of the old auxiliary `integral₂`.
This is a continuous-time integral, not a renamed finite counting integral.
Its source is a derived reading; it is not an individual continuous spin.
The raw product of two prime-spin positions was not the correct integrand.

`FTNSpinCalculus.lean` proves the speed of ε's position is τ, and that its
position integral is distinct from its distance integral. `timeSpun` now
integrates that speed. `timeSpun_eq_integral_tau` proves equality to the old
right-hand expression for every t.

`pairSpinLaw_iff_shared_integral` and `pairSpinLaw_iff_primeSpinIntegral` prove
exact equivalence of these integral bounds to the existing `PairSpinLaw`.
`timeSpun_eq_epsilon_speed` gives the right-hand expression directly with ε.
`RH_of_pairSpinLaw` preserves the already-proved implication to RH.

`LiteralPairCheck.lean` checks the unweighted time integral over the fixed set
of prime spins born by 3. The real part of the position-product integral is 0,
and the projection integral is 6, while the RH quantity at 3 is 1. Thus these
two bare-product readings of the old prose are false identifications. The
corrected expression retains the observation rule and the accumulated factor.

## Exact continuous-phase integral

`ContinuousOriginKernel.lean` constructs a smooth polynomial field from the
actual prime positions and their second-lap positions. At each positive ε
return up to the finite horizon R it equals the core observation.
`ContinuousPhaseIntegral.lean` supplies the exact ordinary-integral identity:

    integral [A(x) + (x - floor(x)) * A'(x)] from 0 to T = walk T,

where A is that field and T <= R. The correction uses ε unit intervals. It is
proved, not assumed, and no counting measure is used. All R >= T give the same
corrected integral. Its squared norm equals `pairProjection T`; subtracting
the known diagonal equals `crossProjection T`.

`pairSpinLaw_iff_correctedPhase_remaining` in `GapFTN.lean` is the exact resulting
inequality, with 0 < δ < 1, C >= 0 independent of T, and only positive residuals.
This closes the continuous-phase correspondence for this explicitly corrected
field. The field is derived polynomial algebra, not an individual prime spin;
its integral is not asserted to be the native integral of origin composition.
It is not completion of the requested bare FTN-syntax formulation.

## Verified narrowing

`PrimeCancellation.lean` proves the original exact prime cancellation.
`ProjectionCross.lean` applies it and removes zero terms from repeated prime
factors. Its remaining set consists of squarefree n with t/2 < n ≤ t and
2 not dividing n. These are grouping indices of the original projections.

- `walk_eq_projectionWindow`: exact equality after those removals.
- `pairProjection_split`: self-contributions plus cross-contributions.
- `diagonalProjection_eq_card`: self-contributions equal the set's size.
- `diagonalProjection_le`: that size contributes at most t.
- `pairSpinLaw_large`: the exponent range at least two is closed.
- `pairSpinLaw_iff_positive_remaining`: only positive cross-contributions
  for 0 < δ < 1 remain. This is an equivalence, not a stronger assumption.
- `crossProjection_eq_integral_sub_card` and
  `crossProjection_eq_primeSpinIntegral_sub_card`: the remaining contribution
  is the checked single-time integral minus the already-accounted self terms.

`GapFTN.lean` applies these reductions to the existing unconditional target.
It fails with one goal: a constant C ≥ 0, uniform in t, bounding that positive
remainder by C · timeSpun(t)^(1+δ), for each 0 < δ < 1. The current target
uses further grouping by the encoded composition cycles described below.
RH remains unproved.
The reductions do not improve the critical growth exponent.

## Origin description under the earlier encoding

`FTNReturnStructure.lean` connects the removed and surviving cases directly to
the encoded composition and angular-distance helper. In this earlier encoding,
the helper applied to p^(t·τ) is
ε^((t/p)·τ); its p coordinate is the core's second-origin trajectory. A positive
return's contribution vanishes exactly when some p meets that coordinate at
the origin. `projectionWindow_native` translates the whole retained index set,
including its two cutoffs, into native origin and integral conditions.

For every surviving composite index, `projectionWindow_cycle_origin` proves
that the corresponding epsilon-normalized cycle is precisely the origin
meeting of its constituent prime spins. This holds at all real times and
includes epsilon for the empty family. It does not treat a composite index as
an additional prime base, or assume a common period for the full prime family.

The scalar compound-integral correspondence remains distinct from these proved
origin and support descriptions.

`FTNDistanceAudit.lean` verifies the full epsilon family after angular
integration: every prime and every prime pair is retained at the original t,
without a cutoff or common-period hypothesis. The same module distinguishes
this representation from the RH quantity. An integral of nonnegative speed
is nondecreasing, while the RH quantity is 1 at the first epsilon return and
0 at the second. This statement is proved for the actual `N.integral`
selector, including its default branch, and for continuous velocities in
any normed space, with any nonnegative constant normalization.

For a complete turn of any prime p, the native angular integral is
epsilon with coefficient 1, while the ordinary position integral is zero.
These facts exclude interchanging distance and cancellation. They do not
exclude signed or vector integrals, and they do not complete the requested
native composition-integral correspondence.

The same audit proves a stronger statement directly in native expressions:
epsilon calibration and invariance under normalization uniquely determine
the unary angular integral. It follows that
`(p^(p·τ)).angularIntegral = ε^(1·τ)`, which differs from `ε^(0·τ)` for every prime p.
The ordinary position integral over the complete turn is zero instead.
Thus the source explanation's complete-turn cancellation cannot be used
as a zero angular distance. No conversion of the position-integral result
alone can recover the native distance at all nonnegative endpoints.

## Cancellation of common prime constituents

`FTNPairReduction.lean` removes the prime factors shared by each retained
pair. For squarefree n and m, their complete projection block equals the
primitive-position sum of the cycle whose constituents occur in exactly
one of n and m. This is an exact equality, not a bound or an assumption
about origin composition.

`exclusivePrimes_native` describes those constituents by the actual prime
origin conditions at the recorded returns. `exclusivePeriod_native_origin`
proves that their cycle is a simultaneous origin condition at one shared
real t, expressed as ε^((t/r)·τ). The number r is a return period,
not an additional prime base.

The retained interval contains no two distinct indices where one divides
the other. Consequently each side has at least one constituent absent from
the other. Every resulting period is squarefree, excludes prime 2, and is
neither 1 nor prime. The empty cycle and every single-prime cycle are thus
absent from this residual sum.

`crossProjection_eq_grouped_native_cycles` collects equal periods with their
exact nonnegative integer multiplicities. `pairSpinLaw_iff_grouped_cycles_remaining`
carries this equality through the previous reductions with the same quantifiers,
and the final target now uses this form. The finite position sums stay explicit;
calling them angular integrals would repeat the source error. This grouping
does not yet complete the requested native composition-integral correspondence.

## Multiplicities and a growing cutoff

`FTNMultiplicity.lean` computes each multiplicity exactly. A residual pair
is recovered from a coprime factorization r = a*b and its common constituent
g: the original return indices are g*a and g*b. The forward map divides by
the gcd; the inverse reconstructs the pair. Both directions and equality
of the finite counts are proved.

Every surviving split has a,b > 1, a < 2*b and b < 2*a. Thus compositions
without a balanced nontrivial coprime split never occur in the remainder.

For each r the multiplicity is at most t times the number of factor splits
of r. Any fixed finite family therefore has a proved linear bound with an
explicit family-dependent constant. More generally, the total absolute
contribution of all periods below K is at most t*K^2.

`FTNShortCycles.lean` sharpens this using the balanced factorization. For
all t and B, the original pairs with residual period below B^2 number at most
4*t*B; the same bound controls their absolute contribution. The proof orders
the two reduced factors, counts at most a*floor(t/a) <= t choices at each
larger factor a <= 2*B, and includes both orders without duplicating a pair.

`cycleCutoff_error_le` in `GapFTN.lean` now uses B = floor(t^delta), so the
cutoff is floor(t^delta)^2. The dropped contribution fits the same comparison
power. `cycleCutoff_ge_previous` verifies that the old removed family is
included. `pairSpinLaw_iff_large_cycles_remaining` proves equivalence of the
original condition and the bound on the smaller remainder. No improved
critical exponent or completed native integral interpretation is claimed.

## Build

Use the pinned Lean version and Mathlib dependencies. The direct order is:
FTN; FTNCalculus and SpinProjection; MultiCalculus and PairProjection;
PrimeCancellation and FTNSpinCalculus; FTNExpressions, FTNBaseCalculus, FTNAngularIntegral and FTNBaseIntegral;
FTNJointCycle and ContinuousOriginKernel; SharedTimeIntegral and ProjectionCross;
ContinuousPhaseIntegral, FTNReturnStructure, FTNPairReduction, FTNMultiplicity and FTNShortCycles; PrimeSpinIntegral, LiteralPairCheck, and FTNSyntaxSemantics;
OriginIntegralSemantics, FTNOriginCancellation and FTNDistanceAudit; then GapFTN. FTNCalculus also needs the existing BirthProduct/BirthTotal chain,
and the RH bridges need Statements and its existing dependencies.

Every new supporting theorem is checked with only propext, Classical.choice,
and Quot.sound. The final open RH theorem is never exported as a proved result.

## Forced normalization of one pair

`FTNCompositionNormalization.lean` proves uniqueness of the constant-rate
positive epsilon expression having precisely the pair's origin returns.
Its rate is necessarily the reciprocal common return period. Epsilon
calibration then fixes its integral; `native_pair_distance_bound` proves
the resulting comparison for all primes p,q and every real t>=0.

`calibrated_pair_integral_ne_RH` excludes identifying that coefficient with
the RH quantity at t=2. This is an individual-pair result and does not
provide the aggregation over all pairs requested by the original claim.
It adds no hypothesis to the existing RH implication or open inequality.
Compile this module after `FTNDistanceAudit` and before `GapFTN`.

## Full-family aggregation and higher origin interactions

`FTNFamilyIntegral.lean` keeps every prime pair, at the one shared t, and
collects their native angular-distance coefficients. This entire field is
t times its value at 1. Consequently, every fixed real-linear functional
of that field is linear in t, even if it allows signed cancellation and
acts on the infinite family. None equals the RH quantity at both 1 and 2.
The result assumes neither positive weights nor a finite cutoff, and it
does not choose a counting measure or another measure as the FTN integral.

The same obstruction applies to any fixed homogeneous construction of those
distances, including a homogeneous quadratic construction. It does not rule
out functions of continuous positions, changing domains or weights, or
nonhomogeneous operations derived from the full system.

`FTNPrimeInteractions.lean` checks another distinction: the word "pairs" in
the projection proof refers to complete composition cycles, not only two
individual prime bases. The eight squarefree returns formed from 2, 3 and 5
realize all eight combinations of their native origin statuses. The unchanged
core assigns a genuine three-coordinate interaction to those configurations.
No sum of arbitrary real-valued functions of the three separate coordinate
pairs reproduces it; single-coordinate and constant terms do not repair this,
since they can already be included in those arbitrary pair functions.

This is explicitly a result about origin-status functions. It does not say
that continuous prime positions or their retained time coefficients lose
information about other primes. The full epsilon representation remains
valid. Neither audit supplies the missing aggregate integral; they prevent
two more unsupported substitutions for it.

Compile both new audit modules after `FTNCompositionNormalization` and before `GapFTN`.
