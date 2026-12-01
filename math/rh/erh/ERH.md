# Totally real and CM norm twists

The local development proves a field-theoretic conjugation dichotomy, an analytic transfer for norm-composed characters, and the one-sided remainder estimate given a funded determinant inequality and two prime-number-theorem tails. Instantiating these results with the ideal arithmetic and Hecke functions of a general number field remains open here. [ERHCore.lean](ERHCore.lean)

## Field and character scope

* **Central conjugation.** Assume a field has an injective complex embedding and for every element there is a single conjugate that works under every embedding. The conjugate is then unique and defines an involution preserving sums and products. If it moves an element $t$, then $u=t-\bar t$ is nonzero and purely imaginary in every embedding, with totally negative square. Every element has unique coordinates in the basis $1,u$ over the elements fixed in every embedding. Lean proves spanning and linear independence explicitly. The fixed elements form a subfield. A complex square root extends each embedding of that subfield across the quadratic basis. Thus every faithful field presentation of the fixed subfield is totally real in its own embeddings. This proves the field-theoretic CM dichotomy. [Quadratic basis](ERHCore.lean) · [Fixed-field embedding extension](CMFixedField.lean) · [Source scope reduction](../../../../erh-totally-real/lean/New/Reduction/OneSidedBound.lean)
* **CM norm twists.** For $K=k(\sqrt{-δ})$, the comparison uses two totally real fields, $k$ and $F=k(\sqrt{δ})$. The character χ is inflated to modulus $4q$. At an odd good place, let $e=χ₄(Nv)$, $h$ be the residue sign of δ, and $z=χ'(Nv)(Nv)^{-s}$. With $Q(h,z)=(1-z)(1-hz)$, Lean proves $Q(eh,z)(1-ez)=(1-z)Q(h,ez)$, including the split and inert formulas. The identity passes to finite truncations, then to the independent limits for the two cleared products in Re(s)>1. The Phase 1 identity theorem extends the comparison to Re(s)>½. The nonzero totally real factors imply the CM conclusion after finite-factor cancellation and change of level. The argument at $s=1$ uses a separate pole-removed nonvanishing input, as in the source. [Local transfer](ERHCore.lean) · [Source comparison](../../../../erh-totally-real/lean/New/Reduction/OneSidedBound.lean)
* **Required arithmetic realizations.** The caller identifies the two totally real fields, the good places and their splitting signs, the actual pole-removed Hecke products, their convergence on Re(s)>1, their holomorphy after clearing, and the nonvanishing of the finite corrections. The local proof transfers the identity analytically from inside the Euler region. It does not construct the number-field or ideal dictionaries. [CMNormComparison](ERHCore.lean)
* **Non-CM cubic and dihedral fields.** The power basis of α=exp(log(2)/3) realizes ℚ(∛2) as the smallest real subfield containing α. Evaluation at α and at (−1+i√3)α/2 gives two complex embeddings and rules out both total reality and a CM basis. The table below gives the complete local Euler comparison for this cubic. For a dihedral vertex field of general degree, the Fourier decomposition gives the constant line, an alternating line in even degree, and the induced character pairs. The continued dihedral factorization requires the local inertia factors for the chosen extension and analytic realizations of its constituents. A CM ray-character reduction requires an imaginary quadratic resolvent. [Pure cubic field](PureCubicField.lean) · [Cubic Artin induction](NonCMFrontier.lean) · [Dihedral decomposition](DihedralEuler.lean)

## The maximal order in the pure cubic field

In the embedded field ℚ(∛2), an element satisfies a positive-degree monic polynomial over ℤ if and only if its three power-basis coefficients are integers. The proof starts with the finite span of the powers below the monic degree. Clearing the span's denominators shows that the norm of every translate by ℤ[∛2] is integral. Taking differences of these norms gives integral values of 6a, 6b, and 6c. For the cubic norm N(a,b,c)=a³+2b³+4c³−6abc, divisibility by 8 forces all three coordinates even. Divisibility by 27 forces all three coordinates divisible by 3, as is seen in the shifted basis 1, 1+α, (1+α)². These two tests remove the possible index at both primes. A concrete monic characteristic cubic proves the converse. [Ring of integers](CubicIntegers.lean)

The two ramified ideals have explicit generators and residue maps. Membership in (α) is 2∣a, and membership in (1+α) is 3∣a−b+c. Using the ideal product defined by finite sums of pairwise products, Lean proves (α)³=(2) and (1+α)³=(3). The unit (1+α)³/3 is 1+α+α², with inverse α−1. The coordinate reduction of the full ring identifies these kernels with the unique primes over 2 and 3 and proves both residue degrees equal one. For good primes the same reduction classifies every maximal ideal above p by the distinct factors of X³−2. [Principal ideals and their products](CubicIntegers.lean) · [Prime ideals and residue degrees](CubicPrimeIdeals.lean)

## The signed prime-error ledger

`ERHStarBound` requires a witness at every sufficiently large primary scale for each permitted ε. One witness supplies every allowed secondary shift. `rational_star_iff` identifies its rational instance with the existing Phase 1 `StarBound`. The totally real instance takes the source budget $f a(\log b)^5$ and the signed remainder. `star_of_ledger` discharges the inequality when the budget funds a posting and the negative signed remainder funds its inverse. Existence of those postings and of the admissible data remains a separate obligation. [ERHCore.lean](ERHCore.lean) · [Phase 1 endpoint](../grh/Endgame.lean)

In the totally real case, write $d=[k:ℚ]$, $e=[k:k^{ab}]$, and $φ=φ(q₀)$. Given $⋆$, the balance identity, and the density bound $\#A≤\#B\log b$, if both absolute tails at $x₁$ are at most $T$, the signed remainder at $x$ satisfies

```text
R(x) ≤ d e φ (log b)^6 / m + T + d (log b) T.
```

`eventually_pnt_at_x₁` starts with the two $y^{-1/33}$ PNT bounds beyond a common threshold. For any $A>0$ it constructs a primary threshold and proves both tails at $\exp l$ are at most $x^{-A}$ whenever $l≥33A\log x$. The PNT for the number-field remainder functions is an input here. [Local reduction](ERHCore.lean) · [Upstream remainder identity and PNT](../../../../erh-totally-real/lean/New/Reduction/OneSidedBound.lean)

## The three literature hypotheses

`ERHLiteratureInputs I` is a structure parameterized by a dictionary of fields, CM models, and layers. There are no global mathematical assumptions in the local module. The predicates expose the following readings.

| Source hypothesis | Local statement | Arithmetic supplied by the dictionary |
| --- | --- | --- |
| Yuan–Zhang, averaged Colmez, Thm. 1.1 | Sum of all $2^{[k:ℚ]}$ heights divided by that cardinality equals $-\tfrac12\Re(L'(0)/L(0))-\tfrac14\log(\lvert d_{CM}\rvert/\lvert d_k\rvert)$. | Geometric models, heights and the host quadratic Hecke function. |
| Dasgupta–Kakde, strong Brumer–Stark, Thm. 1.3 (6) | For every odd-prime Ribet layer on a unit-substar host, the sharp involution of the smoothed word maps into the zeroth Fitting ideal of the extended ray-class dual. | The full contragredient dual, its Fitting ideal in the minus ring over ℤ[1/2], and the actual group-ring word. |
| Dasgupta–Kakde–Silliman–Wang, Thm. 1.1 (3) | At a completely split prime away from two and the smoothing prime, one field unit has zero additive orders off the selected fibre, absolute value one at every complex embedding, all prescribed character readings on inverse translates, and congruence one at the smoothing prime. | Dyadic layer, quotient action, orders, residue characteristics, and the Euler reading at zero. |

All three literature conclusions and the faithful interpretation of their arithmetic data are explicit hypotheses. In particular, the odd-layer dictionary supplies a Fitting-ideal membership predicate, and the dyadic dictionary supplies orders, group operations and Euler readings. The local development does not derive a totally real ERH endpoint from these interfaces. Their arithmetic interpretations and the adapters from those conclusions to integral Brumer–Stark input are additional work. The upstream top-level proofs call those adapters for both prime branches. [Source assumptions](../../../../erh-totally-real/external.lean) · [Upstream assembly](../../../../erh-totally-real/main.lean)

## Exact import delta

The Ruby slicer compares compact revision `72fead1` with totally-real revision `c578e9b`. Each closure is the least set of local modules containing the stated entry and closed under its declared imports. Code lines exclude blanks and comments. Physical lines count all lines. The ERH source directory contains 2,611 modules and 1,332,287 physical lines. Its additional root files are `main.lean` and `external.lean`.

| Local scope | Modules | Physical lines | Code lines |
| --- | ---: | ---: | ---: |
| Compact `Main` | 794 | 112,827 | 76,149 |
| Totally-real `main` | 2,612 | 1,332,374 | 1,039,450 |
| Totally-real full tree with its two root files | 2,613 | 1,332,471 | 1,039,511 |

Matching the two entry closures by case-sensitive module name and exact content gives the following partition.

| Membership | Modules | Compact physical lines | ERH physical lines |
| --- | ---: | ---: | ---: |
| ERH only | 2,540 | 0 | 1,286,040 |
| Compact only | 722 | 101,269 | 0 |
| Same name, changed content | 71 | 11,542 | 46,318 |
| Identical | 1 | 16 | 16 |

The net increase is **1,219,547 physical lines**. The one identical module is `Statements`. The ERH-only module outside the `main` closure is `New.LiteratureInputs.Endpoints`. Among the ERH directory totals, `New.Derivatives` accounts for 434,482 physical lines, `New.Congruences` for 127,766, `New.Reduction` for 80,308, and `New.Colmez` for 27,997. Run `ruby /tmp/ton_codemod/slice_refs.rb` from N to regenerate the module lists, content hashes, entry closures, and boundary declaration signatures. These are source-graph measurements. Renamed or rewritten modules may implement shared mathematics.

## What a congruence bypass would change

Replacing only the outgoing imports of ERH's `New.Congruences.FitTwistsExist` with the single interface `New.Determinant.Twist.FitTwists` removes **57 modules, 38,430 physical lines and 25,272 code lines** from the entry closure in the simulated graph. The compact cut removes 60 modules and 8,655 physical lines. The ERH endpoint still reaches `external.lean`. The odd input is used in `New.LiteratureInputs.DasguptaKakde`, and the dyadic input is used in `main`. A complete replacement theorem with the required hypotheses would be needed to turn either simulated cut into a source change.

**A sharp local clearing threshold.** Let U be an integral frame with nonsingular Gram matrix G for an integral diagonal pairing. In frame coordinates, choosing the clearing endomorphism Λ=G sends the projected vector with coordinates G⁻¹ UᵀWy to UᵀWy. Its image in the ambient lattice has integral coordinates, and its pairing with every integral test vector is integral. Its determinant costs exactly one factor |det G| at every rank. If two integral test families have mixed determinants of unit norm, Lean proves the converse for every alternative Λ. The clearing predicate holds **if and only if** its lower threshold is at most |det G|. At every odd prime p and every n, a definite quaternion line with integral coordinates violates the proposed threshold p⁻ⁿ even after optimizing over all clearing endomorphisms. Numerical positivity and a unit test pairing therefore do not supply a uniform determinant budget. Applying the theorem to Hecke forms would require an integral frame for the actual lattice, controlled pairing weights, and the required lower bound for its Gram discriminant. [ClearingOperator.lean](ClearingOperator.lean)

Compact `DenominatorLe` bounds projected Gram minors for all specified test families. The ERH predicate instead asks for a clearing endomorphism satisfying integral projection and pairing constraints plus a determinant lower bound. A unit Fourier reading for some character gives no such endomorphism. On quaternion lines the projected denominator has arbitrarily large odd-prime loss. For the four-square pairing at 2, the sharp tested norm bounds in ranks one, two and three are respectively 4, 8 and 4. These dyadic bounds alone supply neither the Hecke clearing operator nor the required units in the dyadic literature input. Neither Brumer–Stark branch is removed by these results. [Congruence Wall theorems and counterexamples](../grh/CONGRUENCE_WALL.md) · [ERH projection interface](../../../../erh-totally-real/lean/New/OneLift/TestedForms.lean)

## The cubic ray character on Eisenstein ideals

For ℤ[ω], where ω²+ω+1=0, rounding the two coordinates of z/w gives a quotient q with 4N(z−qw) ≤ 3N(w). Descent on positive integer norm then proves that every nonzero integral ideal is principal. The proof works with arbitrary ideal carriers closed under subtraction and multiplication by ring elements. It defines the product as the smallest ideal containing all pairwise products. An ideal has a generator of norm prime to six exactly when it satisfies the Bezout identity I+(6)=(1). [Euclidean division, principality and coprimality](EisensteinIdeals.lean)

On these ideals, evaluating the cubic residue character on any generator gives the same label in ℤ/3 because it kills all six units. Two ideal labels agree exactly when there are a,b prime to six with a ≡ b mod 6 and (a)I=(b)J. Lean constructs the quotient by this relation and proves its label map is a bijection taking ideal multiplication to addition modulo three. The two conjugate principal ideals above 7 yield different labels at equal generator norm, so the character cannot factor through the norm. This character lies beyond the CM norm-twist theorem. [Residue character and split prime](EisensteinRay.lean) · [Ideal ray quotient and character](EisensteinIdeals.lean)

## The cubic Euler factors for X³−2

For each prime p ≡ 1 modulo 3, choose a primitive cubic residue character χ on the nonzero residues. Its integral Jacobi sum J=J(χ,χ) has norm p. The two distinct prime ideals above p in ℤ[ω] are (J) and (conj J), both of residue degree one. The mod-six ray label of J equals the exponent of χ(2). Thus it vanishes exactly when 2 is a cube modulo p, and the label on the conjugate prime is its negative. Every generator of norm p is a unit multiple of J or its conjugate. For p ≡ 2 modulo 3, (p) is the unique Eisenstein prime above p and has residue degree two. Its ray label is zero for p>3. [Cubic residue characters](CubicCharacters.lean) · [Jacobi norm](CubicJacobi.lean) · [Jacobi residues](JacobiResidues.lean) · [Eisenstein prime ideals](EisensteinPrimes.lean)

The full ring of integers of ℚ(∛2) is ℤ[∛2]. The prime-ideal classification gives all distinct maximal ideals above p and a residue field of size pᶠ for each one. Write X=p⁻ˢ. Multiplying 1−Xᶠ over these ideals gives the Dedekind denominator in the last column. [Ring of integers](CubicIntegers.lean) · [Prime ideals and residue fields](CubicPrimeIdeals.lean) · [Dedekind local product](RationalEuler.lean)

| Rational prime | Cubic residue degrees | Ray denominator | Cubic denominator |
| --- | --- | --- | --- |
| p=2 or p=3 | 1, with a triple root | 1 | 1−X |
| p>3, p ≡ 2 mod 3 | 1, 2 | 1−X² | (1−X)(1−X²) |
| p ≡ 1 mod 3, 2 a cube | 1, 1, 1 | (1−X)² | (1−X)³ |
| p ≡ 1 mod 3, 2 a noncube | 3 | 1+X+X² | 1−X³ |

For example, 5 has degrees 1 and 2, 7 has degree 3, and 31 has three degree-one factors. Lean proves the relation for each prime and multiplies it over any finite list of primes. The Euler products use the actual character on Eisenstein ideals and omit the two primes dividing its modulus. [Residue factorization](CubicPrimes.lean) · [Prime-by-prime and finite Euler identities](CubicEuler.lean)

For Re(s)>1, the three explicit products converge to nonzero values. If |X|≤½, each cubic denominator and its reciprocal differ from 1 by at most 14|X|. The convergent series $\sum_{n\ge1} n^{-\Re(s)}$ bounds the sum of these deviations. The finite identity gives the factorization of the limits, with the cubic and rational zeta products both multiplied by s−1. Sieving the Phase 1 Dirichlet series at every prime below a growing cutoff identifies the rational product with the existing pole-removed Riemann zeta function. A holomorphic continuation of the ray function agreeing with its Euler product on Re(s)>1 therefore gives a holomorphic continuation of the pole-cleared Dedekind zeta to Re(s)>½. By uniqueness, every cubic continuation there agrees with this product. The zero-free reduction on Re(s)>½ assumes rational RH and general CM ray-class nonvanishing for a family containing this non-norm character. [Convergence on Re(s)>1](EulerConvergence.lean) · [Riemann zeta identification and Dedekind reduction](RationalEuler.lean) · [Uniqueness of continued factorization](CubicEuler.lean)
