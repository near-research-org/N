# 068 — Every ring includes the lone flower

## N1 statement, before Lean

The modulus is a flower on the agreeing line. The flower `()` is its first place,
one. A turn assignment on a modulus respects merging on invertible positions and
is zero on positions that are not invertible. This is the declared reading of a
Dirichlet character. Such an assignment is not, in general, one additive click
speed from 065.

**GRH record.** For every modulus flower and every such turn assignment, each
nontrivial zero of its analytic reading sits at the square scale, the middle of
the critical strip.

**Specialization record.** Select the modulus `()`. Its only turn assignment is
the no-turn assignment. The analytic reading is the plain one. Therefore the
family's restriction to the square scale includes RH.

N proof steps and laws:

1. Select `()` from the family. Its place is one (066's agreeing-line reading).
2. Select its sole, no-turn assignment (the modulus-one character law).
3. Remove this no-turn decoration. The analytic reading equals the plain zeta
   reading (the modulus-one L-function identity).
4. Apply the GRH family restriction to zeros in the open strip.
5. Beyond the strip on the right there are no zeros (the established
   nonvanishing law). A nontrivial zero on the left would reflect to the right
   (047's see-through mirror/reflection law). Thus every nontrivial plain zero
   is at the middle.

**Hypotheses used:** GRH only. The selection, identity, nonvanishing, and
reflection laws are proved library/repository results, not additional assumed
holes.

## Declared interpretation and its limit

Bracket placement describes the finite modulus flower. The agreeing-line map
reads its positive integer modulus. Analytic variables, limits, characters, and
zeros are interpreted by the definitions below and Mathlib's analytic objects.
This is an N1 semantic proof record with an explicit Lean interpretation, not a
claim that comparing two bare bracket strings proves an analytic statement.
The general analytic-to-placement serialization is not supplied by this file.

In particular, the assertion that every character-twisted arrow walk has a
square-root bound is a further analytic dictionary theorem. We do not assume it
or present it as already proved by this specialization.

## Exact GRH definition

`GRH` quantifies over every positive modulus and every complex Dirichlet
character. If its meromorphically continued `LFunction` vanishes at a point
with `0 < Re(s) < 1`, then `Re(s) = 1/2`.

This is Dirichlet GRH, not the stronger family of all number-field or elliptic
curve L-functions. `LSeries` is deliberately not used: outside its convergence
domain Lean's totalized series can return zero, which would give a false
definition.

The open-strip convention handles three exceptional cases:

- Negative parity-trivial zeros are outside the strip. The origin is outside too.
- The principal character's pole at one is outside; its assigned Lean value at
  that pole is irrelevant.
- An imprimitive character has extra finite Euler factors. For `Re(s) > 0`
  each factor `1 - chi(p) p^(-s)` is nonzero, because its subtracted term has
  norm less than one. Hence these factors add no strip zeros. The checked
  change-of-level lemma establishes this explicitly.

These conventions match the induced-character factorization and zero
classification in [NIST DLMF 25.15](https://dlmf.nist.gov/25.15).

## N proofs for the definition checks

**The same ring viewed at a repeated modulus.** Lift a turn assignment to a
multiple modulus. Its analytic reading is multiplied by one factor for each
newly excluded prime. At a positive real exponent every prime's size exceeds
one, so the weighted turn has magnitude below one; its difference from one is
nonzero. Thus the lifted and original readings have the same zeros in the
strip. Laws: change of modulus, character norm bound, positive-power ordering,
and finite-product nonvanishing. Selecting the primitive modulus therefore
does not change GRH.

**The plain family member is exactly RH.** The forward direction is the five
steps above. Conversely, RH applies to every plain zero in the open strip:
such a point cannot be a negative even place or the pole at one. Laws: the
modulus-one identity, order, and RH. This is an equivalence for that member,
not an equivalence between RH and the entire GRH family.

## Law registry and check

| law | checked declaration |
| --- | --- |
| no-turn analytic reading | `DirichletCharacter.LFunction_modOne_eq` |
| turn magnitude | `DirichletCharacter.norm_le_one` |
| induced character reading | `DirichletCharacter.LFunction_changeLevel` |
| primitive representative | `changeLevel_primitiveCharacter`, `primitiveCharacter_isPrimitive` |
| no zeros at or right of one | `riemannZeta_ne_zero_of_one_le_re` |
| see-through reflection | 047 `zero_reflects`, `rh_of_no_zeros_right` |

Run `./build.sh`. It rebuilds 047's reflection lemma from source, then checks
`GRH.lean`, using Lean 4.34.1 with one worker and a 4096 MiB limit, through the
shared `024-parallel-search/lean_gate.py` process gate. Compiler failure
propagates as a nonzero exit status.

## Status

The N1 records and interpretation above preceded the Lean implementation.
The full build passed on 2026-11-04. Each theorem below printed exactly
`[propext, Classical.choice, Quot.sound]`, with no `sorry` or extra axiom:

| theorem | result |
| --- | --- |
| `N.grh_implies_RH` | GRH implies Mathlib's `RiemannHypothesis` |
| `N.modulus_one_iff_RH` | the modulus-one family member is equivalent to RH |
| `N.grh_iff_primitive` | all-character GRH is equivalent to primitive-character GRH |
| `N.changeLevel_zero_iff` | changing modulus adds no zeros where `Re(s)>0`, away from the pole |
| `N.euler_factor_ne_zero_of_pos_re` | the finite Euler factors are nonzero there |
| `N.even_trivial_zero_excluded`, `N.odd_trivial_zero_excluded` | parity-trivial zeros are outside the asserted strip |
| `N.pole_and_origin_excluded` | one and zero are outside the asserted strip |

Independent definition review checked positive moduli, the continued
`LFunction`, the open strip, imprimitive factors, and the absence of a hidden
RH assumption. The main theorem assumes only `N.GRH`; its other ingredients
are checked results. The rebuild reports one pre-existing deprecation warning
in 047's reflection proof, without affecting its axiom report.

No claim here proves GRH or unconditional RH, reduces another Millennium
problem, or establishes that they share one hidden placement law.
