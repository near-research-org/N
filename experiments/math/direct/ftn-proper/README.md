> **Historical implementation (2026-11-16):** The canonical working version
> is [NOTATION.md](../../../../inventions/n/NOTATION.md): `ε`, `↑` / `↓`, `≅`, a full-turn `τ`,
> explicit repetition, and no zero-turn token. The time-based version is set
> aside. The code and checkpoints below retain earlier conventions; they do not define or validate
> the canonical syntax. Earlier syntax discussions are preserved in
> [NOTATION-HISTORY.md](../../../../inventions/n/NOTATION-HISTORY.md).

> **Update (2026-11-11):** `../pair-projection/GapFTN.lean` now ends at `FTNGap.Gap`
> (`../continuation-audit/FTNGap.lean`; plain statement in
> `../continuation-audit/FTN-gap-PDE.txt`). The note below describes the
> earlier target and is kept as history.
>
> **Earlier work (2026-11-10):** the unconditional target in
> `../pair-projection/GapFTN.lean` now invokes the checked direct PDE criterion
> in `../continuation-audit/FTNDirectPDE.lean`. It has exactly one open existence
> obligation: the two-output construction with its specified starting integral
> and accepted rate table. No continuation-step operation is part of FTN.
> See the [current verification status](../continuation-audit/STATUS.txt).
> The full starting-integral presentation remains under development; the
> integral and derivative notation themselves are already specified.
> The older comparison target is preserved in Git at `b04e95b`.

> **Historical syntax calibration (2026-11-11).** Follow
> [the canonical specification](../../../../inventions/n/NOTATION.md) for current work.
> Pedro confirmed that `2^τ` is one full turn, during which ε makes two turns,
> and clarified that ε is a priorless version of e and base 1. The older
> expression-to-position mapping documented below instead reads the coefficient
> as shared ε time. It is not a faithful implementation of that calibration.
> “Native” in historical theorem names is not evidence of syntax fidelity.
> General normalization is confirmed: `p^(t·τ)` has ε distance `ε^((p t)·τ)`.
> The remaining projection interpretation is tracked in the specification.
> The confirmed shorthand `ε^τ` / `p^τ` now compiles. Expression multiplication
> has been removed; no extra integral wrapper or composition dot is FTN syntax.

## Superseded SymPy experiment

[spin_sympy.py](spin_sympy.py) retains an earlier real-exponential experiment.
It accepts coefficient expressions Pedro rejected and does not implement
the canonical syntax restrictions and `≅` convention. Its passing tests are
not evidence of current syntax fidelity. See [SYMPY.md](SYMPY.md) for its status.

# Historical confirmed-semantics implementation

`FTNConfirmedSyntax.lean` implements the confirmed coefficient convention in
namespace `FTNNative`. It preserves the prime base when reading angular
position and normalizes distance by multiplying the turn coefficient by the
base. Its component trajectory agrees with the unchanged `FTN.lean`.
It also proves continuity, absence of an origin return during the first
fractional turn, and the existing core's first inclusion of each prime.

`FTNSurfaceSyntax.lean` supplies the literal expression interface. With
`open FTNNative` and `open scoped FTNSurfaceSyntax`, examples such as
`2^τ`, `2^((1/2)·τ)`, `ε^(2·τ)`, and `ε^(-τ)` elaborate into the confirmed
semantics. It rejects composite literal bases, literal base 1, and a dot
between expressions. Coefficient arithmetic accepts attached numerals such
as `2t` and `0t`, as well as ordinary Lean terms. FTN distance equality is
represented internally by `DistanceEq`, not equality of syntax records.

`FTNBaseIsomorphism.lean` supplies the confirmed isomorphism example as an
invertible additive base conversion, with checked literal examples in both
directions. It preserves distance, not necessarily angular position. It
does not add an inequality operation or identify this coordinate map with
the core's predicate `N.Isomorphism` on histories.

`FTNCoefficientCalculus.lean` connects the distance coefficient to continuous
integration and differentiation, with the hypotheses explicit. It also
proves that a base change preserves the rate in ε units. It introduces no
surface integral wrapper and selects no projection source for the RH proof.

`FTNContinuousProjection.lean` checks fixed-origin projection and its ordinary
continuous integral, including complete-turn cancellation. This is a checked
candidate calculation, not a confirmed general FTN integration rule or an
identification with the RH accumulator. The user distinguishes a current
projection (a “wobble”) from accumulated projected distance.

# Historical expression interface and calculus reductions

`FTNExpressions.lean` parses `ε ^ (t·τ)`, `p ^ (t·τ)`, `ε^τ`, and `p^τ`.
Its semantic mappings below still use the earlier coefficient convention.
It retains the coefficient, gives ε every prime component at the shared time,
retains both operands in each compound expression, gives composition its
origin-meeting meaning, and proves the normalization of trajectory distance
against the unchanged core. `Composition` retains the two positions and the two
distances separately; it does not replace them with their scalar product. Open `FTNExpressions` and
`open scoped FTNExpressions` for the dot within `t·τ`; there is no
expression-to-expression dot. Internal code constructs a `Composition` record. The RH integral
of compositions is not yet implemented by that trajectory-distance operation.

`FTNBaseCalculus.lean` proves differentiation and coordinatewise primitives
for any family of prime bases, including all primes at once, with one shared t.
For any differentiable function of finitely many prime positions, it proves the
chain rule as a sum of the contributions of those prime coordinates. It does
not assume that the origin predicate is differentiable. It also proves:

- a prime's continuous position integral is zero exactly at its origin;
- composition of p and q is equivalent to their two position integrals each
  cancelling at the same t;
- each prime's angular distance is bounded by ε's angular distance.

Position integration and distance traveled are different operations. These
results settle the individual prime calculations; they do not identify a
composition integral with the scalar quantity in the RH hypothesis.

`FTNAngularIntegral.lean` computes the angular-distance integral of an
individual expression and proves its ε normalization. `FTNBaseIntegral.lean`
provides explicit helpers applying that unary operation to retained coordinates.
Under the earlier encoding, the helper divides each operand’s coefficient
by its period. It preserves the encoded positions and origin conditions.
This does not establish the intended FTN normalization; the confirmed
spin-2 example contradicts identifying that encoded coefficient with its
number of completed turns.

This coordinatewise operation is named `coordinateAngularIntegrals` or
`integrateCoordinates`. The earlier instances assigning it to bare
`∫(composition)` and `∫(family)` notation have been removed. They did not
establish the requested whole-composition integral. The missing scalar
correspondence remains open, and no replacement integral has been adopted.

`../pair-projection/FTNDistanceAudit.lean` proves that epsilon calibration
and invariance under this normalization uniquely determine the unary integral
on nonnegative coefficients. Consequently, for every prime p,

    (p^(p·τ)).angularIntegral = ε^(1·τ) ≠ ε^(0·τ).

The ordinary position integral over that same complete turn is zero.
No function of the position-integral result alone can recover that encoded
angular integral for all endpoints: both zero elapsed time and a complete
turn have zero position integral, but different retained distances.
This identifies an incompatible use of the word integral in the Claude
explanation. It does not determine the scalar integral of a composition
or close the RH inequality.

`FTNCalculus.lean` proves its prime-position notation against `FTN.lean`.
Its real-valued derivative and primitive selector, and the historical
`RHGap.lean` reduction, do not implement all of the user's syntax in
`inventions/n/NOTATION.md`. The user rejected the `own` and F/DF presentation;
do not present these retained implementation names as accepted FTN notation.

The historical reduced inequality is preserved in Git at `b04e95b`.
The active `experiments/math/direct/pair-projection/GapFTN.lean` now ends at `FTNGap.Gap` (2026-11-11; it used the direct PDE before). Earlier forms under
`experiments/math/direct/calculus`, `births`, `staircase` and `energy-rule` remain as
the record of how it was reached.

Build order: `127-boom-bust` chain, `docs/direct/calculus/TotalLaw`,
`BirthTotal`; `docs/direct/births/Births`, `docs/direct/epsilon/Epsilon`,
`docs/direct/births/BirthProduct`; then `FTNCalculus`, `RHGap`.
