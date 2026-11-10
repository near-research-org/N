# 069 — BSD: local flowers, central order, rational directions

**Result: no route from Dirichlet GRH to BSD found.** This identifies a comparison to investigate,
not a logical nonimplication. BSD is the closest Millennium target because its input consists of
counts on prime rings. Its output concerns independent rational points, not Dirichlet zero locations.

## N1 first: one actual finite record

Use 066's agreeing line. Labels below are metadata, not new N1 symbols. For the curve read as
`y² + x = x³`, inspect the ring of size `(((())))` (5). Read a flower's positive value modulo 5:
residues 0–4 are represented by `(((())))`, `()`, `(())`, `((()))`, `(()())` respectively.
Which pairs have equal remainders for `Y² + X` and `X³`? Composition gives the powers;
addition and remainders require the agreeing line. Enumeration gives:

| X flower | permitted Y flowers |
| --- | --- |
| `(((())))` | `(((())))` |
| `()` | `(((())))` |
| `(())` | `()`, `(()())` |
| `((()))` | `(())`, `((()))` |
| `(()())` | `(((())))` |

This reduction preserves merging as residue multiplication. The earlier `r+1` encoding
did not preserve it and has been replaced. Addition still needs the declared line reading.

**N proof plan.** Merge to read powers; reduce and compare on the five-position line; count
pairs; add infinity. Seven affine points give eight projective points: `(()()())`.
Merging `(())` with `(()())` gives that flower (`2 · 4 = 8`). Additions and reductions depend
on `LINE5_ARITHMETIC`: their connection to the agreeing line needs a checker rule or
Lean-backed interpretation. This calculation is **not yet an accepted N1 proof record**.

**Classical reading.** `E : y² = x³ − x` has discriminant 64, so good reduction at 5.
`a₅ = 5 + 1 − 8 = −2`; its Euler polynomial is `1 + 2T + 5T²`, with coefficient flowers
`()`, `(())`, `(((())))` and exponent `(())`. Polynomial slots are an interpretation,
not a claimed existing decoder. The finite interpretation now appears in
[FiniteRecord.lean](FiniteRecord.lean): `curve_points_card`, `curve_trace` and
`pointCountPolynomial_eq`. This does not close the general line interpretation.

## The global record

For each curve, repeat the local record on every good prime ring, using the appropriate factors
at bad primes. Compare the central vanishing order of the resulting analytic signal with the
number of independent rational directions surviving the point-composition law modulo torsion.
Their equality is rank BSD: a **semantic N1 candidate**. `ELLIPTIC_READING`, the interpretation
of continuation, point groups, and multiplicity, is unimplemented. Assigning flowers to the two
counts does not construct them or prove equality. Clay's statement is
`L(E,s) = c(s−1)^r + higher terms`, with `c ≠ 0` and `r = rank E(ℚ)`.
[Wiles's Clay description, p. 2](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf).

Dirichlet GRH in 068 concerns degree-one character L-functions. Elliptic curves have degree-two
good Euler factors `1 − aₚT + pT²`, centered at 1 in this normalization. Their L-functions are
not instances of `DirichletCharacter.LFunction` simply because both use prime factors. No bridge
from 068 to their central multiplicities or rational directions was found. Even locating all
elliptic zeros on their critical line would leave the rank comparison to be established.

## Where a genuine comparison could live

Compare locally admissible directions with those coming from global rational points. The
Tate–Shafarevich group records a concrete obstruction. The finite Kummer sequence is

`0 → E(ℚ)/nE(ℚ) → Selₙ(E/ℚ) → Sha(E/ℚ)[n] → 0`.

This is classical; its N1 encoding and Lean proof here are missing. The ℓ-power version gives
`corank Sel_{ℓ∞} = rank E(ℚ) + corank Sha[ℓ∞]`. A program thus has two **open requirements**:

- `CENTRAL_SELMER`: relate elliptic central order to Selmer corank.
- `SHA_DEFECT`: prove the extra Sha corank zero; full Sha finiteness is stronger than needed here.

With Kummer these would imply rank equality. Neither has been derived from 068; assuming both
would relocate the hard problem. This is a research decomposition, **not a reduction to GRH**.
[Gross, Lecture 1 §2 and Lecture 3](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf).

## Proven territory and formalization gaps

Modularity supplies elliptic analytic continuation over ℚ. Gross–Zagier/Kolyvagin prove that
analytic rank 0 or 1 equals algebraic rank, with finite Sha. In the candidate N1 reading, central
order zero or one already agrees with the number of rational directions. These are unconditional
classical theorems, not Lean results here; they do **not** by themselves prove the full refined
leading-coefficient formula. The general higher-rank comparison is open.
[Gross, Theorem 3.3](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf).

The inspected slice's `Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean` has
`WeierstrassCurve.localPolynomial`, `localPowerSeries`, `localEulerFactor`, formal coefficient
`LFunction : ArithmeticFunction ℤ`, and `LSeries`. No continuation-at-center, Mordell–Weil,
Gross–Zagier/Kolyvagin, or elliptic Selmer comparison was found. Missing formalizations of known
results must not be called new mathematical conjectures.

## Exact upstream Lean target and axiom audit

DeepMind commit `2befc3a33248a785a9e0839d5d2fba300bb07863` defines
`WeierstrassCurve.Affine.NumberField.WeakBSD` as:

```lean
∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧
  meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
```

Specialize to ℚ and elliptic `E`. Continuation is asserted, avoiding vacuity. Its `weakBSD`
uses `sorry`; the local `EllipticCurveRank.mordell_weil` instance also has a `sorry` proof.
These are statements to inspect, **not proofs to import**.
[BSD.lean](https://github.com/google-deepmind/formal-conjectures/blob/2befc3a33248a785a9e0839d5d2fba300bb07863/FormalConjectures/Millennium/BSD.lean#L50),
[Mordell–Weil placeholder](https://github.com/google-deepmind/formal-conjectures/blob/2befc3a33248a785a9e0839d5d2fba300bb07863/FormalConjectures/Wikipedia/EllipticCurveRank.lean#L68).

LeanDojo commit `603053dc267cf3efe422f438eb78098c0ececd6f` states
`ClayBirchSwinnertonDyer.Formulations.Rank.Existence`: each nonsingular integral model has
`LSeriesData` and `analyticOrderAt data.L 1 = WeierstrassCurve.rank (W.baseChange ℚ)`.
Its final `clay_prize_birch_swinnerton_dyer` also uses `sorry`.
[Millennium.lean](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053dc267cf3efe422f438eb78098c0ececd6f/Problems/BirchSwinnertonDyer/Millennium.lean#L781).

## Revised goal: a structural bridge, not just GRH as a premise

The former `GOAL-CODEX.md` broadened the investigation to an independently
meaningful structural conjecture. The live goal is now
[GOAL.md](https://github.com/near-research-org/FTN/blob/main/src/GOAL.md).
Two existing programs clarify what such a conjecture would need:

- **Deninger:** a functorial arithmetic cohomology with a flow, cup product, trace, and positive
  Hodge pairing. The flow law makes its generator minus the appropriate half-weight
  skew-symmetric. A conjectural regularized-determinant comparison then connects eigenvalues
  to L-function zeros. For elliptic BSD, an additional Abel–Jacobi isomorphism identifies
  `E(ℚ) ⊗ ℂ` with the central eigenspace. Positivity alone does not give that isomorphism:
  compatible positive heights can establish injectivity, but surjectivity remains another
  requirement. This is a published conjectural framework, not a new N1 construction.
  [Deninger, Conjecture 2 and Example 5](https://arxiv.org/abs/1001.1621).
- **Connes–Consani–Marcolli:** an independently constructed adèle-class cyclic module and its
  scaling action admit a trace formula. Their Proposition 6.2 identifies trace-pairing
  positivity with RH for the Hecke-character family. Thus simply naming that positivity our
  “missing space” would restate a known equivalent criterion. A new construction of the
  pairing from placement, or a geometric law forcing its positivity, is still needed.
  [Theorem 6.1 and Proposition 6.2](https://arxiv.org/pdf/math/0703392).

Neither framework currently supplies this repository with an independently defined global
N1 space, its spectral comparison, and its cycle realization. Those are mathematical
construction holes, in addition to missing formalizations. In particular, identifying the
central eigenspace with rational points must not be installed as a supposedly proved bridge.

### N1 record before the finite pairing proof

Retain the local point-count record above. Its coefficient flowers are
`()` (1), `(())` (2), `(()())` (4), and `(((())))` (5). The proposed local law is:
**a move built from these coefficients multiplies a positive two-direction pairing by the
ring-size flower**. This is a finite semantic record, not a new bracket operator.

Its precise scalar reading is the move `(x,y) ↦ (−5y, x−2y)` and the pairing
`Q(x,y) = |x−y|² + 4|y|²` on complex pairs. Signed scalars, pairs, and squared norms are
declared interpretation data (`SCALAR_PAIRING_READING`); bare tree isomorphism does not check
them. The N proof consists of these steps:

1. Repeat composition to form the squares. Pair each direction with its conjugate. Each such
   pair has nonnegative reading; both vanish only when their directions vanish. Hence `Q`
   is positive away from `(0,0)`. Laws: scalar conjugation, nonnegative squared norm, and
   `4 > 0` on the agreeing line.
2. Substitute the move. The first squared direction becomes `−x−3y`; the other becomes
   `x−2y`. Expand both pairings and merge equal terms using distributivity. The result is
   `5|x|² − 10 Re(x·conj(y)) + 25|y|² = 5Q(x,y)`.
   Laws: distributivity, conjugation, and agreeing-line coefficient arithmetic. The latter
   still belongs to `LINE5_ARITHMETIC`, not to tree equality alone.
3. If a nonzero pair reproduces itself scaled by `z` under the move, pairing it multiplies
   `Q` by `|z|²`. Step 2 multiplies it by 5. Cancel the strictly positive pairing from step 1:
   `|z|² = 5`. Laws: norm multiplicativity and cancellation of a nonzero scalar.

Classically the matrices are `A = [[0,−5],[1,−2]]`, `G = [[1,−1],[−1,5]]`;
the record proves `G > 0`, `A* G A = 5G`, and square-root-size eigenvalues. Its polynomial
`det(I−TA) = 1+2T+5T²` is exactly the local factor computed above.

The same algebra works for `A = [[0,−q],[1,a]]` and
`Q(x,y) = |x+(a/2)y|² + (q−a²/4)|y|²`, provided `a² < 4q`:
`Q(A v) = q Q(v)`, so every eigenvalue has squared norm `q`. This condition is a premise
of the general finite lemma; the mod-5 record verifies it with `a = −2`, `q = 5`.
Here `a,q` are real. The positive coefficient `q−a²/4` makes `Q(v)>0` for `v≠0`:
if both squared terms vanish then first `y=0`, then `x=0`. Distributivity gives
`Q(−qy,x+ay)=qQ(x,y)`; norm multiplicativity gives `Q(zv)=|z|²Q(v)`.
Combining them for `Av=zv` and canceling `Q(v)>0` proves the general assertion.

This is an exact finite positive-pairing mechanism, not evidence that the corresponding
global cohomology exists. No global GRH or BSD implication follows from this local identity.
The finite interpretation is now written in [FiniteRecord.lean](FiniteRecord.lean),
including `companion_energy` and `companion_eigenvalue_normSq`.

## Status

[FiniteRecord.lean](FiniteRecord.lean) contains the mod-5 point count, local
polynomial and finite positive-pairing lemmas, with `#print axioms` commands.
The [November 4 AWS source check](../../provenance/check-20261104.json) fails at
`curve_euler_lin` (line 116); its dependent `curve_reciprocal_determinant`
diagnostic contains `sorryAx`. The complete file is not certified by this run,
regardless of its older local compiled artifact.
The general N record still needs its declared line/scalar interpretation.
`ELLIPTIC_READING`, `CENTRAL_SELMER` and `SHA_DEFECT` remain open requirements;
there is no global GRH-to-BSD implication or BSD proof.
