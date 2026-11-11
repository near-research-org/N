# FTN syntax

This specification records Pedro's direct explanations and RQI answers.
This is an iterative implementation contract for the agent, not a document
awaiting blanket user approval. Formalize the confirmed meanings, continue
the unconditional RH proof, and use RQI for concrete unresolved expressions.
Code and older assistant explanations do not override these rules.

Scope clarification: Pedro explicitly confirmed that this goal includes
deriving the remaining RH condition in FTN, not only finishing this syntax
specification. Compiling the examples alone does not complete the goal.

## Current correction

Continuation-step proposal REJECTED (latest explicit RQI): do not add a
continuation step as an FTN calculus concept. The integral remains distance
from zero to the chosen endpoint; the derivative remains its established
rate. State the PDE obligation directly as the existence of one two-input,
two-output construction on the required input range, matching the starting
integral and satisfying the accepted rate table. The conventional analytic
continuation terminology in proof files describes a mathematical equivalence;
it is not a newly accepted FTN operation or an interpretation of the next
isomorphism. Do not ask for this step proposal again under a new name.
This rejection does not approve the separate pending starting-integral
construction, nor revoke the accepted independent inputs and rate table.

Complete starting-integral proposal submitted for review (NOT ADOPTED):
For a fixed first input epsilon^(x tau), construct paired source and integral
position distances, each starting at epsilon^tau. Per epsilon input turn,
the source rate is its current distance. The position rate is the actual
constant-rate integral of the negative current position, from zero to the
fixed first input. At each position, the plain tally is read at the completed
epsilon turns of its paired source location, with births through that location.
The proposed initial output integrates those readings as signed unit rates
over one epsilon turn. Its endpoint at zero is the continuous extension of
integral distances from successive finite birth stages. This proposal uses
contextual declarations and separate existing powers, without scalar variable
products in the presentation. It has been verified, not accepted by the user.
The entire construction, including the rate/reading/endpoint meanings, is the
current RQI; growth-map promotion alone is no longer the question.

Presentation responsibility (latest review): the user does not need to judge
backend mathematics. The agent must verify it and ask only about concrete
FTN meanings and notation, with inputs, rates, read locations and outputs
visible. Do not request blanket promotion of an implementation ingredient.
The growth-map decision remains conservative: its shrinking-factor use is
not approved; at most its existing log-clock read-location use is under
consideration. Before another syntax question, show how the complete initial
data construction handles its products and integration range.

Growth-map review decision (2026-11-10): keep the self-rate/exponential
construction BACKEND-ONLY for now. Its rate unit is explicitly one epsilon
input turn, its output is in epsilon units, and its output coefficient really
is ordinary exponential growth. The user will judge promotion only after
seeing the full equation in which the map occurs, with its occurrences
marked. No exp/log operator, tau-free power, or exponential-valued native
coefficient construction has been accepted by this review.

The preview proves its direct connection to the Real.exp map used by N.sway
and to the initial Mellin kernel. That scalar-map identity does not invoke
N.epsilon's limit definition or the prime-number-theorem identification of
N.epsilon with e. It does not identify the confirmed base-one epsilon symbol
with that backend real constant. Other transform and continuation operations
remain separately unresolved.

Latest birth-reading presentation decision (2026-11-10): source and location
may be stated on a labeled line outside the power. A tally result stays a
plain integer until an appropriate integral interpretation is proved and
accepted. For example, “with spin 2, at ε^(10·τ): 2” describes a discrete
reading; it does NOT authorize replacing the result by ε^(2·τ). Multiple
sources are listed as “with spins 2, 3, 5”.

Earlier read locations must retain how they are obtained: for example,
“with spin 2, at the whole turns of 3^((10/3)·τ): 1”, then the next location
uses those three completed turns, “at the whole turns of 3^((3/3)·τ): 1”.
Counting whole turns in the displayed base is different from normalizing
the distance to epsilon and then counting epsilon turns. Distance equality
alone does not permit substituting one of those readings for the other.

The four-letter birth presentation ε^(d·τ) = ε^((a - 2b + c)·τ) is NOT
accepted. It hides the source and locations and encodes the tally as a
claimed distance. Binary subtraction in this proposed birth equation also
remains unapproved; the separately accepted signed rate-table entries are
not blanket permission for it. Retain the arithmetic birth_update theorem
as a backend result, not as an adopted native integral or equation.

Latest presentation decisions (2026-11-10): Pedro accepts the separate-power
rate table syntax: first-input variation gives `ε^(a·τ)` and `ε^(b·τ)`;
second-input variation gives `ε^((-b)·τ)` and `ε^(a·τ)`. The letters a and b
name output rate values at the chosen point, not the input coordinates, and
are never multiplied.

In the following explicit RQI answer, Pedro accepts one FTN construction
with two separate inputs `ε^(x·τ)` and `ε^(y·τ)` whose distances vary
independently: change x holding y fixed for the first row, and change y
holding x fixed for the second. These are two arguments, not two clocks;
neither is a variable prime base and τ remains fixed. In the backend
coordinate representation their distances supply the real and imaginary
parts of the transform exponent. This accepts the two-input presentation,
not a completed native definition of the integral transform, its domain,
or its continuation. Those remaining structures still require explicit
FTN interpretations and approval of any additional syntax.

Latest correction: Pedro explicitly rejects `a b` as multiplication of two
variable coefficients in `ε^((a b)·τ)`. Do not import ordinary multiplication
as FTN composition. Composition must be traced to the established
origin-meeting/projection meanings. The earlier broad statement that real
coefficient arithmetic permits arbitrary scalar juxtaposition is NOT authority
for such a product. Previously confirmed base-conversion examples remain
specific examples, not general permission to multiply arbitrary coefficients.
Any proposal using composition must expose the actual FTN composition used.

The latest explicit RQI answers reject the extra `∂[a] (expression)` symbol
and confirm that the objection is to the symbol, not the mathematical meaning
of varying one coefficient while holding the others fixed. Do not adopt or
restore the marker. Keep the power expressions unchanged; identify which
coefficient varies in the surrounding declaration/context.

The subsequent example `ε^((a b)·τ)` was rejected as not FTN syntax. Do not
infer approval of two variable coefficients multiplied together from approval
of partial-derivative meaning. The proposed contextual example/module has
been withdrawn from the active interface pending clarification. Previously
confirmed base-normalization forms such as `p^(t·τ)` and `ε^((p t)·τ)` are
not reinterpreted by this unresolved design question.

Confirmed by the latest request-input answer: use equalities/isomorphisms only.
The intended result is an exact equivalence between RH and a native FTN
statement. A sign test or renamed bound is not an acceptable replacement.
The user permits explaining if this constraint requires additional concepts.
The old pending sign-versus-equality question is resolved.

Latest scope clarification (supersedes the earlier fixed-gap restriction):
Pedro permits ANY verified route from FTN to RH, not only the preserved
comparison obligation. The task is to formalize the needed mathematical
structures in FTN's own language and design decisions, advancing the proof
checkpoint by checkpoint. PDEs are a candidate missing structure, not merely
a cosmetic preference. Keep the implication to RH checked; verify equivalence
whenever equivalence is claimed. New notation still requires acceptance.
The compiled prime-rescaling calculation remains scratch research and is not
adopted into the active interface.

Pedro requires explicit acceptance before adding any PDE notation or equation
to FTN. The previously provisional partial-derivative interface is withdrawn
and removed from the active syntax examples. Earlier permission to investigate
is not permission to add it. Continue using accepted syntax in the meantime.

Latest direction (2026-11-10, after the compiled checkpoint): Pedro withdrew
the `≤` escape hatch for the native formulation and requested a new goal
investigating an equation-based formulation, possibly a PDE. Keep the old
comparison theorem as a historical verified checkpoint, not the current
surface-syntax proposal. A backend Cauchy-Riemann continuation criterion is
now proved equivalent to RH and the original obligation, but its complete
FTN-native presentation is not yet established or adopted.

Terminology clarification: use **integral** and its resulting **tau-distance**.
Pedro explicitly rejects “accumulated inputs” or a separate “accumulation”
object. Historical implementation names containing `Accumulation` do not
introduce another mathematical entity. Sums, integrals, and derivatives
must be explained through their existing FTN meanings.

Do not present the former gap formula as settled FTN syntax. Pedro says
“we only do a power” and questions the extra coefficient power and imported
proof parameters. Resolve the permitted coefficient operations through RQI.
Previously agent-proposed PDE notation remains unverified by Pedro. Do not
interpret permission to investigate as personal approval of those symbols.

## Recovered PDE context

The saved Claude conversation distinguishes the intended continuous-projection
problem from the auxiliary PDE that was actually implemented. At JSONL line
2684, Claude explicitly says the two-variable file uses per-return stepwise
readings and that the version using the continuous projections had not been
written. Line 2657 locates the difficulty in cancellation of the input
contributions, rather than solving the separable equation. Line 2916 repeats
that distinction. These are conversation claims to trace against the code,
not authority to identify a stepwise model with the intended FTN continuum.

The current repository also contains a later corrected continuous phase
construction. Its endpoint correspondence is proved, but the correction and
its interpretation must remain explicit. Resume from the continuous-projection
question; do not substitute an unrelated comparison-scale recurrence. The
saved recovery evidence is `work/syntax-reset/pde-recovery-evidence.json` in
the task workspace.

## Original projection route recovered

The original theorem is `N.Projection.spin_eq_sum_ball` in
`research/direct/staircase/SpinProjection.lean`. It adds projections of specified
positions on continuous circles. It is not an ordinary integral over time.
Claude's statement that each contribution is continuous must not be read as a
proof of that different integral identity.

`FTNProjectionCoordinates.lean` now checks the original projection route with
the confirmed coefficient convention. A sampled direction can be written with
an epsilon fraction; this copies its angular position, NOT its turn-distance.
The file proves exact equality to the coefficient stored by `N.Isomorphism`
and to the already-narrowed `remainingDistance`. No interpolation, derivative
correction, new physical law, or additional unproved hypothesis is required for
these identities. The sums and `originProjection` are backend proof operations,
not newly approved surface notation. This closes the coordinate bridge for the
original projection sum; it does not settle a proposed continuous-time integral.

The remaining native presentation must still specify the projection accumulation
and its comparison scale without smuggling in rejected coefficient powers or
unnamed operations. Neither the position identities nor successful compilation
alone completes that presentation or proves the inequality.

## Pair checkpoint: projection reading remains explicit

`FTNPairDirections.lean` proves that the original pair projection is the
origin-axis projection of the difference of the two turn coefficients. This
holds for arbitrary prime bases and their components at shared epsilon time.
No multiplication of FTN expressions or independent physical clocks is used.
The complete original pair sum is preserved exactly.

The expression `ε^(0·τ)` retains zero turns, while its direction has projection
+1. Half a turn has projection -1 and a quarter turn has projection 0. These
readings are proved, but the backend reader `originProjection` is not adopted
as user syntax. Pedro rejected framing the current task as selecting an instantaneous reading:
the intended quantity is the continuously accumulated projection. Do not ask
that instantaneous-reading question again or infer approval of an extra mark.
Do not silently replace retained turn amounts by projection values.

## Continuous pair checkpoint

`FTNContinuousPair.lean` integrates the relative-direction projection along
the actual shared epsilon trajectory. The result is stored as the accumulated
coefficient of an epsilon expression; no new surface integral wrapper is
introduced. Its coefficient has the continuous projection as its derivative,
and its exact value is proved for arbitrary prime bases, including equal bases.
For bases 2 and 3 the accumulated pair projection at epsilon amount 3 is zero.
This is an exact check of continuous pair accumulation, not an adoption of an
unweighted sum over all pairs as the RH quantity. The original proof's selection
and aggregation must still be preserved when connecting this calculation to it.

## Recovered selected angular integral: verified checkpoint

`FTNSelectedIntegral.lean` recovers the original `Staircase.lean` angular-integral
identity and applies it to the already-narrowed remainder. Its integral variable
sweeps one full turn at a fixed finite stage. The source records the selected
angular positions with jumps; the accumulated coefficient is continuous.
This is an angular representation, not a proof that the raw physical-time
prime-pair integral equals the RH quantity.

`remainingAngularAmount_complete` proves exact equality to `remainingDistance`,
with the same cutoff and pair multiplicities. `GapFTN.lean` uses this identity
in the original unconditional target. The 30-module closed proof bundle passes;
the target still has one open residual inequality. Its C/n/delta growth-scale
spelling is backend notation, not newly approved FTN syntax.

`FTNContinuousPairAudit.lean` separately proves that the unweighted fixed-family
pair integral for bases 2 and 3 gives 6 at epsilon amount 3, while the original
full pair quantity gives 1. Do not substitute that integral into the RH chain.
This is a failed proposed identification, not a failure of the FTN theory.

## Constructed comparison checkpoint

`FTNReferenceConstruction.lean` constructs a reference from the existing turn
operations: double an amount and add a prime-sized fraction. A doubling clock
and an allowance grown by adding one p-th determine the comparison stages and
short-cycle cutoff. The cutoff is constructed by repeated addition of the
number of complete allowance turns, not by a new coefficient-power syntax.
These are reference calculations, not additions to `N.Isomorphism`.

`FTNReferenceBounds.lean` proves exact equivalence with the old family of growth
bounds. `FTNReferenceRemainder.lean` carries across the earlier removals and
states the remaining condition using expression comparisons. `GapFTN.lean`
now invokes this condition. Its final goal has no C, delta, or numerical power
of an endpoint. The mathematical comparison itself remains unproved.

The presentation names the actual integrated coefficient a and the constructed
reference coefficient b, displaying `ε^(a·τ) ≤ ε^(b·τ)` with both constructions
specified. These are explanatory coefficient names, not new operations.
Pedro asked about the quantifiers: for each prime there is one starting
reference, fixed before all stages; neither compared coefficient is a free
choice at a later comparison. This explanation is part of the statement.
Do not describe a bare a/b comparison without these definitions as the gap.

Pedro reaffirmed that integration is summation from zero to t, with the result
recorded as the accumulated amount next to tau. `remainingAccumulation` now
uses those endpoints. Its explicit change-of-variable factor is proved to
preserve the selected integral; this does not assert a new physical-time
force law. No instantaneous-reading option was adopted.

The latest combined check includes 33 current-source modules. The final RH
target invokes `pairProjectionLaw_iff_accumulation_comparison`, and retains
one open comparison with no C/delta/numerical-power spelling in that goal.

## Further equality-based cancellation checkpoint

`FTNCompositionCancellation.lean` derives an involution from the existing
prime-origin conditions. Switching the conditions belonging to a squarefree
composition twice restores the original configuration. If that composition's
rule contribution is -1, the paired contributions have opposite signs.
The concrete composition of primes 3, 5, and 11 satisfies these conditions.

Only partners that both remain in the original selected set are removed;
the original cutoff, distinctness condition, and pair multiplicities remain.
The theorem `remainingIntegral_eq_smallerIntegral` proves equality of the
original integral with the integral of the unpaired terms for every positive
recorded endpoint. This is equality of completed integrals, not pointwise
cancellation of their integrands. It introduces no new surface operation,
PDE, axiom, or motion law. The integer 165 labels a composition, not a base.

A checked example removes the pair associated with returns 11 and 13 using
its partner associated with returns 15 and 13 at endpoint 20 and cutoff 100.
This strictly removes terms in that example, not necessarily at every stage.
No complete inequality-free reformulation of the RH obligation is claimed.

## Syntax peeling of the saved RH obligation

`FTNGapSyntaxPeeling.lean` proves an exact reformulation of the saved
`PairProjectionLaw` obligation. Its one initial reference per prime can be
chosen in whole epsilon turns. Each finite stage lists its positive completed
returns directly. This removes the initial nonnegativity comparison and both
endpoint-range comparisons from the statement without adding any surface
operator or changing the integral, cutoff, or quantifier dependencies.

One backend comparison remains: the integral's distance against the reference
distance. The expression for their difference already uses accepted coefficient
arithmetic. A claim that its coefficient is nonnegative is equivalent to the
old comparison; it is not a new equality-only characterization. The user explicitly selected equalities/isomorphisms only. Sign-of-difference
assertions are excluded as a substitute for the comparison. No new sign
predicate or notation has been adopted.

Scratch verification also checks why setting the difference to zero or testing
its angular origin does not preserve the claim. The former requires equal
distances; the latter cannot distinguish positive and negative complete turns.
Do not restart extra proof development as a substitute for the syntax task.

## Quick reference

| Form | Meaning | Status |
|---|---|---|
| `p^τ` | One complete turn of prime spin `p` | Confirmed |
| `p^(t·τ)` | `t` turns in base `p` | Confirmed |
| `ε^((p t)·τ)` | The same τ-distance in ε units | Confirmed |
| `p^((t/p)·τ)` | Spin `p` at shared ε amount `t` | Confirmed |
| `ε^(-τ)` | One reverse ε turn | Confirmed |
| `2^τ = ε^(2·τ)` | Equal distance, with distinct spin identities | Confirmed |

An expression consists of a base, exponentiation, and a turn coefficient
attached to `τ`. Bases are ε or primes. Coefficients are real and may use
the confirmed arithmetic, including fractions, signs, sums, and the specific
base-normalization forms below. Arbitrary scalar juxtaposition is rejected. Parentheses delimit the coefficient. A bare `τ` has
coefficient 1. The native integral result is an expression with its
τ-distance coefficient; there is no extra integral wrapper. Origin and
composition checks use backend predicates, since no separate surface
symbol for composition has been adopted.

For executable examples, import `FTNSyntaxExamples`. For new Lean work,
import `FTNDistanceEquality`, open `FTNNative`, and open the scopes
`FTNSurfaceSyntax FTNDistanceEquality`. Lean type declarations,
imports, and proof commands are implementation scaffolding, not additions
to the user's mathematical syntax.

## Retracted surface formulation — backend equivalence only

Pedro rejected this presentation as containing syntax he did not add.
Only `≤` was approved as a borrowed symbol. The names `r`, `C`, `n`, `δ`
and the nested coefficient power were imported from the backend proof;
compilation and mathematical equivalence did not establish FTN syntax
fidelity. The previous goal-completion claim was premature.

The following formula is retained only to identify the retracted proposal:

```text
ε^(r·τ) ≤ ε^((C (n^(1+δ)))·τ)
```

For each exponent allowance `δ` strictly between zero and one, one
nonnegative scale `C` must work at every positive integer ε endpoint
`ε^(n·τ)`. `C` cannot be chosen separately at each endpoint.

Here `r` names the retained coefficient of a specific N-derived ε
accumulation. It is not an arbitrary completion variable or an unspecified
function. `FTNRemainingDistance.lean` constructs that expression by starting
at `ε^(0·τ)` and adding the existing N return-rule contribution for each
remaining pair. The pairs are selected by the already-proved reductions:

1. Use ε returns after half of the endpoint amount and through the endpoint.
   Retain a return `k` only when spin 2 has not completed a whole turn there,
   and no prime `p` makes both `p^((k/p)·τ)` and `p^((k/(p*p))·τ)` whole turns.
2. Use ordered pairs of distinct retained returns, including both orders.
   For each pair, keep the primes at the
   origin in exactly one of the two configurations. Their common return
   period is a derived period, not a new prime base.
3. Keep only pairs whose common return period is at least the square of
   the number of complete ε turns in `ε^((n^δ)·τ)`. The shorter-period
   contribution is already controlled by proved lemmas.
4. For each retained pair, add the contribution prescribed by N at its period.
   Different pairs with the same period each contribute. Equivalently,
   start that contribution at one positive ε turn and reverse its sign once
   for each unmatched prime. This is a signed contribution to the accumulated
   amount; it does not reverse the physical prime trajectories.

The rejected presentation named the accumulated coefficient `r` and wrote
`ε^(r·τ)`; that naming and use are not approved FTN surface notation. The implementation uses lists
and finite sets to execute these instructions, but does not define this
expression by inserting a count difference into an ε exponent. Its equality
to the earlier count-based residual is a proved theorem.

`FTNNative.pairSpinLaw_iff_written_gap` proves that the displayed condition
is equivalent to the condition in the existing RH proof. The final theorem
in `GapFTN.lean` now stops at this ε-expression goal. All previously removed
terms and exponent ranges remain removed; nonpositive residuals are
discharged in the equivalence proof. No continuous-interpolation law is
assumed in this final condition.

This identifies a backend proof obligation. It is not yet a user-approved
expression of that obligation in FTN. It does not prove the comparison or RH.
The auxiliary PDE identities are already proved. They are not, by themselves,
the remaining uniform estimate.

In Lean, import `FTNRemainingDistance` and open the additional scope
`FTNLeanComparison` to use the permitted comparison bridge. The exact
displayed formula is also checked in `FinalGapSyntax.lean` in the verification
workspace; its bound coefficient parses as `C * n^(1+δ)`.

Rejected proposal: do not introduce auxiliary coefficients such as `u` or
`a + u²` solely to recode an ordinary inequality as distance isomorphism.
Pedro explicitly rejected that construction as outside FTN syntax. Its
algebraic equivalence does not make it a faithful FTN formulation. The
candidate `FTNIsomorphismProposal.lean` was removed from the active repository;
its scratch calculation is retained only as rejected-history evidence.

## Next-isomorphism principle

Pedro's clarification: there is no completed infinity in FTN; there is the
next isomorphism. A statement for ε or an arbitrary prime base should carry
across the bases through the theory's isomorphism rule. Formalize the rule
for an arbitrary next step and preservation through successive steps. Do
not replace this requirement with convergence of an infinite product or
with construction of a completed infinite family. Quantifying over an
arbitrary prime in Lean is a way to state the uniform rule, not an added
FTN infinity object.

This specifies the intended proof obligation; it does not automatically
prove that every proposed construction is preserved by the next step.

## Expressions and coefficients

- `τ` means spin. `τ` alone abbreviates `1·τ`.
- `p^(t·τ)` names prime spin `p`, with continuous coefficient `t` in that
  spin's turn units. `2^τ` means one complete turn of spin 2, at the origin.
- `ε` is Pedro's **priorless version of e and base 1**, applicable across
  the prime spins through the next-isomorphism rule. It is not defined here
  as a completed infinite product and does not require a common return
  period for every prime.
- Coefficients are retained, including complete turns. A spin being at the
  origin does not erase the amount it has completed.
- Negative coefficients indicate reverse turns: `ε^(-τ)` is one reverse turn.
- Addition of turn amounts belongs in the coefficient. After one forward and one reverse
  ε turn, Pedro accepted `ε^((0t)·τ)` as the resulting expression, noting
  that the `0t` spelling felt unusual. It records cancellation, not total
  unsigned travel.

### Addition and composition

Pedro's clarification: “for addition we use logarithms, and for composition
we use exponentiation”; the bases for composition are primes or ε. This
does not authorize a new `log(...)` spelling. The earlier correction “Log
is addition” still applies. Do not confuse a ban on invented log syntax
with rejection of this logarithmic meaning.

For `2^τ` and `2^(2·τ)`, Pedro says to add the invisible 1 next to the first
τ to the second coefficient. The amount in base-2 units is therefore 3,
represented at that base by `2^(3·τ)` and normalized as `ε^(6·τ)`.
He describes this as adding space and regards the coefficient arithmetic
as deducible. It is not a new projection rule, nor approval for a `+` or a
dot between spin expressions. No separate return-type convention for a
new logarithm operator is needed or introduced.

The implementation retains the full coefficient, rather than trying to
recover it from the final angular position modulo complete turns. Recovering
a prime's coefficient from its ε-normalized amount divides by the prime;
normalization commutes with addition of those coefficients.

## Normalization, distance, and equality

Normalize `p^(t·τ)` to ε by multiplying the coefficient by the base:
`ε^((p t)·τ)`. Pedro confirmed this rule for every prime.

| Expression | Equal distance in ε units |
|---|---|
| `2^τ` | `ε^(2·τ)` |
| `3^(2·τ)` | `ε^(6·τ)` |
| `p^(t·τ)` | `ε^((p t)·τ)` |

`2^τ = ε^(2·τ)` means **equal distances in ε units**. It does not identify
the two named spins as the same spin or erase their bases. Equality of
normalized distance must not be used to infer equality of angular position.

`FTNDistanceEquality.lean` implements this written equality. Enable
`open scoped FTNDistanceEquality` alongside `FTNSurfaceSyntax`. Equations
whose operands have type `Expression` then compare normalized distance;
scalar equations retain ordinary Lean equality. Thus
`p^(t·τ) = ε^((p t)·τ)` and `p^((t/p)·τ) = q^((t/q)·τ)` are accepted directly.
The implementation uses `DistanceEq` internally. It does not let an equal
distance justify replacing a spin's base or position. Backend structural
identity can still be stated explicitly with `Eq`; the equality scope does
not alter earlier modules or the core theory.

Pedro explicitly confirmed that `2^τ` and `ε^(2·τ)` are an example of
**isomorphism**: the same distance in different bases, retaining different
spin identities. This establishes a concrete example, not a definition
that exhausts every use of isomorphism in the theory. The base change is
invertible and preserves addition of distance coefficients.
Successive base changes agree with direct conversion, and distance is
preserved through any finite succession of these steps. These statements
are checked for arbitrary bases, using no limiting construction.

For example, half a turn of spin 2 occupies one ε turn. Spin 2 is halfway
around its circle while ε has returned to the origin. The conversion
preserves the amount in common units, not each spin's angular position.

The integral's accumulated amount is expressed in the coefficient next
to `τ`, normalized to ε. There is **no additional integral wrapper**.
This specification does not introduce a new function name in the surface syntax.

### Turn-distance and projected accumulation

Pedro clarified that integration/summation follows the projection law and
is continuous. The turn-distance and its signed projection toward the origin
must be distinguished. In the full-turn example `2^τ`, the normalized
turn-distance remains `ε^(2·τ)`, while the projected contribution over the
complete turn cancels to `ε^(0·τ)`. This cancellation does not undo the turn.

Pedro used “absolute distance” informally in explaining both quantities, but
explicitly confirmed cancellation. Do not implement projected accumulation
as an integral of absolute values: that removes the stated cancellation.
The example fixes the complete-turn result; it does not by itself specify
every partial-turn value, how contributions of distinct spins combine, or
their exact correspondence to the existing RH accumulator.

The old piecewise-constant extension of tick readings is not established as
the user's continuous projection law. Its proved endpoint identities are
implementation results, not authorization to substitute it for that law.

When asked whether to accumulate the projected direction or project the
change in position, Pedro did not select either construction. He distinguished
a rolling tally (possibly integration) from a projection-like “wobble,” and
suggested integration itself might not be the intended object. Keep this
distinction open; do not record either proposed construction as confirmed.

`FTNContinuousProjection.lean` checks one explicit construction: the signed
fixed-origin component of the unchanged core trajectory and its continuous
integral. It proves full-turn cancellation while retaining turn-distance.
This is a checked candidate calculation, not an adopted general integration
rule or a proved identification with the RH accumulator.

`FTNContinuousRule.lean` migrates an existing finite-prime phase construction
to the confirmed coefficient convention. Its corrected continuous integral
has an ε coefficient equal to the original rule's accumulated amount at
natural endpoints within the finite view. The coefficient is continuous
between those endpoints. The averaging and return-correction are explicit
internal operations, not adopted FTN surface syntax or a newly confirmed
physical law. The finite view can affect intermediate-time values; endpoint
agreement does not establish preservation through the next isomorphism.
An earlier plan to seek an infinite-family limit was superseded by Pedro's
next-isomorphism clarification. That limit is not the FTN requirement.

`FTNNextIsomorphism.lean` checks the existing rule's update in any chosen
base: changing base and applying the increment commute. It also checks
that the corrected integral's endpoint at the next step agrees with that
update when the finite view grows from that step to the next. The represented
endpoint equals the force in an actual `N.Isomorphism` history. These are
update/endpoint compatibility theorems; they do not establish that every
intermediate-time interpretation is the intended FTN one, nor do they
prove the still-open RH constraint.

On the later half-turn projection question, Pedro again emphasized continuous
integration. He did not want negative spin directions introduced into the
current equations: negative readings appear on projecting toward the origin,
and he remained unsure whether those readings were needed for the task.
Do not treat that reply as adoption of an instantaneous projected quantity
for the RH gap. The earlier reverse-turn convention remains a separate
syntax rule; it does not require using reverse turns in these equations.

## Shared time, origin, composition, and birth

When `t` denotes shared ε-time, spin `p` is written `p^((t/p)·τ)`.
Its normalization is `ε^(t·τ)`. The same physical interval can therefore
have different printed coefficients at different bases; do not treat a
prime-base coefficient as unchanged ε-time.

Multiple base variables such as `p` and `q` are allowed. They do not by
themselves require independent physical time variables: at the same
`ε^(t·τ)` the components are `p^((t/p)·τ)` and `q^((t/q)·τ)`. Pedro expressed
tentative openness to additional time variables, but did not adopt them.
Keep shared time as the current convention. Distinguish different turn
counts in different bases from independent physical clocks.

Pedro subsequently requested formalization of PDE syntax. He accepted the
need to study per-spin variations in principle, while emphasizing fixed
ratios or the moment a spin occurs rather than physically freezing another
spin. This does not establish separate physical clocks. The proposed labels
`t_p` and `t_q` were not understood or approved; do not adopt them as settled
notation. Continue using the explicit turn amounts `t/p` and `t/q` while
clarifying the PDE operations. Along the shared trajectory their rates are
`1/p` and `1/q`; a ratio of rates along that trajectory must not be silently
renamed an independent-coordinate partial derivative.

When shown that one turn of spin 3 corresponds to `3/2` turns of spin 2,
Pedro said the ratio interpretation made multivariable differentiation
reasonable and asked whether it extends to integration. This supports
developing the calculus of these conversions; it does not settle a new
partial-derivative symbol or specify a particular PDE.

The concrete accumulated-distance example is `3^τ`, expressed in base 2
as `2^((3/2)·τ)` and in ε as `ε^(3·τ)`. More generally, converting a
coefficient from base `p` to base `q` multiplies it by `p/q`. Its rate with
respect to the same parameter scales by `p/q` too. Accumulating that
converted rate gives the converted accumulated coefficient. This changes
the units of the result, not the integration parameter. A change of the
integration parameter is a different operation and must account for its
rate of change.

`FTNCoefficientCalculus.lean` verifies those differentiation and integration
identities for arbitrary bases, including ε, and verifies that derivative
conversion agrees through the next base. Its function names and integral
notation are backend proof notation, not new FTN surface syntax. These
identities do not identify a turn ratio with an independent partial
derivative or establish a PDE for the RH quantity.

Pedro explicitly found the fractional shared-time expressions natural when
shown `2^((1/2)·τ)` and `3^((1/3)·τ)` at `ε^τ`: the spins are “always there.”
That reply did not confirm using `ε^((-3/2)·τ)` for their current projected
sum; he expressly remained unsure about minuses and projection in that use.

The following timing is deduced from the confirmed normalization, not a new
convention: spin 2 has made half a turn at `ε^τ` and its first complete turn
at `ε^(2·τ)`. A positive fraction of its first turn is not yet an origin
return. The existing core defines a continuous trajectory at all these
times, separately from its record of discovered primes, `N.births`, which
first includes 2 at time 2. Do not describe that insertion as the trajectory
switching on. Pedro asked for an explanation of “appearance,” rather than
confirming a new definition of that word.

Origin means a completed whole number of turns. Composition means spins
meeting at the origin. Pedro confirmed this concrete example: starting
spins 2 and 3 together at the origin, their first meeting again is
`2^(3·τ)` and `3^(2·τ)` at `ε^(6·τ)`. The coefficients 3 and 2 differ because
they are measured at different bases.

`FTNSharedTimeComposition.lean` proves the general case: distinct prime
bases first return together at ε amount `pq`, represented by `p^(q·τ)`
and `q^(p·τ)`. It characterizes all common returns at real shared time.
The integer used internally to count repeated returns is not an added
independent physical time variable or an auxiliary completion coefficient.

There is no separately established symbol for composition. In particular,
a dot between two spin expressions must not be presented as Pedro's syntax.
This does not prohibit the dot inside `t·τ`.

A tick is ε at the origin and supplies the unit of time. A birth occurs at
a tick where the earlier spins do not compose.

## Rate

The derivative describes how the coefficient changes with the time parameter.
For coefficient `2t`, the rate is 2 in that base's units; for `6t`, it is 6.
Under normalization, `p^((2t)·τ)` has ε coefficient `2pt`, so its rate in ε
units is `2p`. State which base's units are being used.

These coefficient rates must not be confused with differentiating an
ordinary complex-valued position or an ordinary real exponential.

`FTNCoefficientCalculus.lean` checks the calculus connection for these
coefficients. If the accumulated coefficient is continuous on an interval,
has the specified rate in its interior, and the rate is integrable, its
change is the rate's integral. A zero initial amount therefore recovers the
final FTN distance. Conversely, integrating a continuous rate gives an ε
coefficient with that rate. Base conversion preserves the rate measured in
ε units. These are conditional calculus theorems, not a selection of the
rate generated by the FTN rule. Conventional integral signs and interval
conditions in their Lean proofs are backend mathematics, not new surface
operations in the user's notation.

## Withdrawn partial-derivative proposal

The provisional partial-derivative spelling and its active examples have been
removed at Pedro's request. Future PDE notation or equations require his
explicit acceptance before being added. No replacement is approved.

The previous calculations remain recoverable in Git at checkpoint 6e5403c.
Existing internal calculus proofs do not establish approval of FTN surface
notation or a new equation of the theory.

## Conventions not established as FTN syntax

- No separate `∫(expression)` wrapper.
- No dot between expressions as a composition operator.
- No invented `own` or logarithm operator.
- Implementation names such as `A`, `B`, `originCoefficient`, finite-set
  cardinalities, and projections do not become FTN syntax by appearing
  inside an ε exponent.
- No native inequality operation is adopted. Presented with
  `ε^((-1)·τ) ≤ ε^(t·τ) ≤ ε^τ`, Pedro declined that operation and emphasized
  isomorphism instead. His answer was tentative about the broader theory,
  but it does not authorize adding `≤` to FTN notation. A backend Lean
  inequality is not a native FTN statement merely because its quantities
  have been placed in ε expressions.

In the latest clarification, Pedro allowed `≤` as the sole escape hatch in
the final notation, with everything else supplied by FTN. The implementation
offers `open scoped FTNLeanComparison` for precisely that purpose: it compares
the retained ε amounts and adds no mathematical assumption. This is a Lean
comparison bridge, not a claim that ordering was already an FTN operation.

## Implementation status

Use `FTNConfirmedSyntax.lean`, namespace `FTNNative`, for new work on the
confirmed semantics. It compiles against the unchanged `FTN.lean` and proves:

- a full prime turn is at the origin;
- the normalized amount of `p^(t·τ)` is `p*t`;
- normalization preserves distance equality, while preserving the original
  base for reading its own position;
- selecting a prime at shared ε-time recovers exactly the core trajectory
  and its origin test (`component_position`, `component_origin_at_tick`);
- the confirmed meeting of spins 2 and 3;
- the coefficient-rate conversion into ε units.

`FTNSurfaceSyntax.lean` accepts the literal prime spellings `2^τ`,
`2^((1/2)·τ)`, and `2^(3·τ)`, as well as variable prime bases and ε expressions.
Use `open FTNNative` and `open scoped FTNSurfaceSyntax` in Lean. It supports
`ε^(-τ)` and prime reverse-turn shorthand, and restricts the dot to attaching
τ to a coefficient. Composite literal bases and literal base 1 are rejected;
base 1 is written ε. Ordinary numerical exponentiation remains available.
The coefficient-to-τ dot cannot cross a line break, preventing a following
Lean proof bullet from being parsed as part of the preceding expression.
This is the expression interface. With the additional `FTNDistanceEquality`
scope, the written `=` between expressions uses internal `DistanceEq`,
not ordinary equality of base-labelled records.
Coefficient arithmetic accepts attached numeral spellings such as `2t`
and `0t`, including `ε^((0t)·τ)` and `2^((2t)·τ)`. The numeral multiplies
the real coefficient variable. Within the coefficient attached to `τ`,
the confirmed base-normalization forms `ε^((p t)·τ)` and
`ε^((p q t)·τ)` are accepted when `p` and `q` are prime-base variables.
This is not permission to multiply arbitrary variable coefficients. The
parser rejects `a b`, `p a b`, and `(f a) b` when `a`, `b`, and `f a` are
ordinary scalar coefficients. Function application remains application;
confirmed numeral scaling and prime-base normalization remain available.
The shared-time spelling `p^((t/p)·τ)` is accepted directly too. Prime bases
used as coefficient scalars supply their numerical base values.
This interpretation is local to the coefficient, not a global change to
Lean application. Actual function application in backend coefficient
calculations keeps its normal meaning. The explicit internal cast/multiply
spelling is no longer required for these confirmed FTN expressions.

The obsolete global operator `p ^τ t` has been removed from the historical
calculus layer. Its multi-character token intercepted the `^τ` in a bare
full-turn expression when proof modules were imported together. Its former
users now call the internal `N.spin' p t` function explicitly. The combined
syntax examples therefore exercise the confirmed forms alongside the
existing proof imports, not only in an isolated parser module.

`FTNBaseIsomorphism.lean` formalizes the confirmed base-change example as an
invertible additive map between distance coordinates. It proves both literal
directions for `2^τ` and `ε^(2·τ)`, plus distance preservation, addition
preservation, and the round trip for arbitrary prime/ε bases. This is not an
identification of angular positions, and it is not automatically the same
object as the core's `N.Isomorphism` predicate on histories.

Internal `DistanceEq` represents FTN distance equality; it must not be
replaced by ordinary equality of the two syntax records. The written
equations now have that meaning under the equality scope. This does not
claim that all surface spellings or the RH proof have already been migrated.
The older `FTNExpressions` layer
below remains a historical encoding while that migration is completed.


The expression interface accepts bare `ε^τ` and `p^τ`; their equivalence to
an explicit coefficient 1 is proved. Expression multiplication has been
removed. Internal proofs use ordinary Lean records for paired expressions;
these record constructors are not additional FTN notation.

The old position and normalization mappings still need repair. They pass a
prime expression's coefficient straight to `N.ball p t`, which expects
ε-time, and divide its distance coefficient by the base. This contradicts
the confirmed convention above. Correcting this interface must preserve
base identity and distinguish distance equality from spin identity.
The prior RH coefficient reformulation is not a completed native FTN gap.

The actual residual calculation in `FTNOriginCoefficient.lean` has now been
migrated to `FTNNative`. Its origin tests select the prime component of
`ε^(n·τ)`, hence use `p^((n/p)·τ)`, rather than misreading `p^(n·τ)` as
shared time `n`. The two tests at ε amounts `n` and `n/p` come directly
from the existing rule; they are not labelled simultaneous composition
or an integral. Lean proves the corrected calculation equals the previous
residual exactly, preserving the established reductions.

The final target in `GapFTN.lean` now uses the N-derived ε accumulation in
`FTNRemainingDistance.lean`, with the comparison bridge explicitly authorized
in the latest clarification. The equivalence to the previous scalar residual
is checked, not assumed. This does not identify the residual with a particular
continuous interpolation or prove RH.

`FTNRuleCoordinates.lean` expresses the existing auxiliary PDE at prime turn
coordinates: `p^(a·τ)` supplies ε amount `p*a`, and `q^(b·τ)` supplies `q*b`.
At a shared return `n`, set `a = n/p` and `b = n/q`. The resulting coefficient
is proved equal to the original RH quantity. It is also proved equal to the
square of the real accumulated amount in an actual `N.Isomorphism` history.
Thus its endpoint meaning does not depend on treating an auxiliary
interpolation as a newly adopted physical law.

The PDE for that auxiliary construction uses right derivatives: its
interval-held source can change at integer ε amounts. The factors `p` and
`q` in the mixed derivative come from the confirmed base conversion. Do
not silently present that one-sided equation with the ordinary provisional
`∂` operator at points where a two-sided derivative has not been proved.
The comparison of its values at shared returns is proved equivalent to the
same narrowed residual obligation in `GapFTN.lean`; no eliminated terms or
exponent ranges are reintroduced. This still does not identify the chosen
interpolation with the user's intended continuous integral between returns.

Pedro associates “priorless e” with the inference/induction rule and was
unsure about a proposed primitive-versus-derived classification. Neither
classification is adopted here. In the current code, `Isomorphism` advances
by ticks. `N.ε` is separately defined from the same spin system's accumulated
product; `research/direct/epsilon/Epsilon.lean` proves its connection to e.
The expression interface also has a base-1 tag named ε. These are facts about
the current implementation, not a substitute definition of “priorless.”
In particular, the legacy limit definition is not authority for requiring
completed infinity in FTN; the next-isomorphism principle above takes priority.

## Sources

Pedro's direct corrections and RQI answers take precedence. The original
course is at commit `dee78e6`, `research/NOTATION.md`, from Claude session
`9766439e-9c80-43d2-be27-5f34d8aa8119`. Extracted user messages 197, 205, 207,
233, 235, 247, 265, 327, and 339 supply the earlier examples and rejections.
The current chat's RQI answers confirm whole turns, ε normalization, distance
equality, reverse turns, the tentative `0t` example, and the shared return
of spins 2 and 3. The ordering question supplied no confirmed convention.

## Implementation contract for continued RH work

Keep turn coefficients and ε-normalized amounts distinct. A prime expression
with coefficient `t` reaches the core trajectory at ε-time `p*t`. Its
normalization has coefficient `p*t`, and its angular position must still be
read using the original base. FTN distance equality compares those normalized
amounts; ordinary Lean equality of syntax records is a different relation.

Formalize these rules against the unchanged core before reconnecting the RH
proof. Preserve the existing proved reductions as implementation results,
but do not present their old coefficient mapping as the confirmed syntax.
A derived RH expression must expose its construction from the rule, not
merely rename a counting formula. If that construction needs syntax not yet
specified, present the concrete expression through RQI. No new assumptions
may be used to make the unconditional theorem pass.

## Source selection is not an integral-syntax question

Latest correction: the user questions the repeated syntax approvals because
the calculus is already documented. Choosing the specific rate for an integral
is mathematical construction and verification work, not missing integral
notation. The latest tally-as-rate RQI is withdrawn as a syntax-approval
request; the response is not recorded as blanket approval of every proposed
construction. Preserve the plain-tally versus actual-integral distinction,
expose source and reading location, and prove the construction's role in the
RH criterion. Do not ask the user to reapprove the definition of an integral.
Only identify a syntax gap if an exact required expression or operation is
absent from the confirmed specification or conflicts with an explicit design
decision. The earlier growth and continuation rejections remain recorded;
there is no new base, wrapper, or continuation-step operation in this revision.
