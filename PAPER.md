# A Proof of the Mathematical Quasi-Theory of Everything

Pedro Antonio Villanueva Juarez  
Near Research  
https://github.com/near-research-org/N

## Abstract

We prove, in one constructive type theory with no axioms, a theorem that joins a dependent type-theoretic foundation to semialgebraic geometry over the Hurwitz quaternions. We call it the Fundamental Theorem of N (`FTN`). On the logical side, polarized Chu spaces pair constructible witnesses with refutable counter-witnesses under an exact involution, every proposition satisfies double-negated excluded middle, and the initial object, the terminal object, and the natural numbers object are each unique up to unique isomorphism. On the algebraic side, the Hurwitz quaternions are pinned from above by octonion non-associativity in dimension 8 and sedenion norm failure in dimension 16, and from below by the commutativity of the complex numbers in dimension 2; a diagonal metric on them has no continuous deformation freedom. The quaternionic flow `dq/dt = -gamma * q + omega * q` satisfies `dV/dt = -2 * gamma * ||q||^2`, with a Hopf cycle and a hyperbolic saddle as boundary cases. A predicative universe tower `U(0) : U(1) : U(2) : U(3) : U(4)` checks each lower stage by reflection along a strict stage lag `s < t`, so no stage reflects into itself and the tower never closes. The formalization `nlang/ftn/FTN.n` compiles deterministically to a `prelude`-only Lean 4.34.1 file, `nlang/lean_out/FTN.lean`, with no imports and no axioms; `#print axioms` reports none for any of its 235 declarations. Physical and empirical questions lie outside this proof.

## 1. Introduction

Dependent type theory (topos structure, syntactic forcing, universe hierarchies) and semialgebraic geometry over division algebras (norm multiplicativity, ideal elimination, sum-of-squares positivity, Lyapunov dynamics) are usually formalized in separate systems. Both kinds of development normally depend on classical choice, propositional extensionality, quotient axioms, and an ambient library of real numbers.

Here both are developed in one constructive foundation with no axioms, over the exact rationals `Q` and the 4D Hurwitz quaternions `HQ`. The main theorem, which we call the Fundamental Theorem of N (`FTN`), is stated in `nlang/ftn/FTN.n`. The phrase Mathematical Quasi-Theory of Everything refers to this mathematical statement alone. Whether physical reality has the same structure is an empirical question, and Section 7 keeps it apart from what is proved here.

The two sides meet through an explicit lifting constructor that carries `Prop`-valued algebraic certificates to `Type`-valued terms in the predicative hierarchy `U(0) : U(1) : U(2) : U(3) : U(4)`. Reflection is allowed only from a stage `s` to a strictly later stage `t`, with `s < t`. The development also contains negative probes, statements the kernel is required to reject. Girard self-typing (`U(k) : U(k)`), same-stage Lob reflection, a false equality, and broken positivity inequalities are all rejected.

The formalization occupies four source files. Each file is split into `space` blocks, which hold polynomial claims over `Q` and `HQ`, and `theory` blocks, which hold dependent type theory.

| Source file (`nlang/ftn/`) | Blocks (`space` / `theory`) | Proved declarations | Negative probes |
|---|---|---:|---:|
| `01_logic_topos_forcing.n` | 0 `space`, 3 `theory` | 69 (67 theorems, 2 reflections) | 5 (`4 paradox`, `1 lob`) |
| `02_omega_woodin_continuum.n` | 0 `space`, 2 `theory` | 47 (47 theorems) | 0 |
| `03_continuum_spine_and_universes.n` | 5 `space`, 3 `theory` | 62 (41 `space`, 13 `theory`, 8 reflections) | 11 (`4 saddle`, `4 paradox`, `3 lob`) |
| `FTN.n` | 3 `space`, 1 `theory` | 57 (26 `space`, 11 `theory`, 20 reflections) | 8 (`3 tear`, `3 saddle`, `1 paradox`, `1 lob`) |
| Total | 8 `space`, 9 `theory` | 235 | 24 |

The algebraic definitions of 8D octonions (`HQ x HQ`), 16D sedenions (`HQ^4`), and the alternating polynomials `alt2..alt4` are written in user space in `nlang/lib/categories.n`.

Sections 2 to 5 contain the mathematics. Section 6 describes how the proof is checked and how to reproduce the check, and Section 7 states what the proof does not cover.

## 2. Polarized Chu duality, categorical rigidity, and forcing

The type-theoretic half is developed in `nlang/ftn/01_logic_topos_forcing.n`, in the blocks `FTN_Logic_And_Boundary`, `FTN_Topos_NNO_Yoneda`, and `FTN_Syntactic_Forcing`, and completed in `FTN_Synthesis` (`nlang/ftn/FTN.n`).

### 2.1 Identity, Lawvere fixed points, Cantor, and Russell

In `FTN_Logic_And_Boundary` (Stage 0), negation is `Not(P) := P -> Empty` and bi-implication is `Iff(P, Q) := Pair(P -> Q, Q -> P)`. From the structural recursors `eq_ind`, `unit_ind`, and `bool_ind` alone we prove symmetry, transitivity, congruence, and transport for `Eq` (`eq_sym`, `eq_trans`, `eq_cong`, `transport`), uniqueness of `Unit` (`unit_eta`, `unit_eq`, `unit_ne_empty_iff`), and the separation of the Booleans by large elimination `BoolIsTrue : Bool -> U(0)` (`btrue_ne_bfalse`, `bool_neg_involution`, `bool_neg_no_fixpoint`).

**Theorem 2.1 (Lawvere fixed point, Cantor, and Russell).**
Let `A, B : U(0)`.
1. (`FTN_Logic_And_Boundary.lawvere_fixed_point`, `lawvere_fixed_point_pointwise`) If `f : A -> A -> B` is surjective (or pointwise surjective) onto `A -> B`, then every endomorphism `g : B -> B` has a fixed point `Sig(b : B) => Eq(B, g(b), b)`.
2. (`FTN_Logic_And_Boundary.cantor_no_surjection`, `cantor_nat_no_surjection`) Taking `B = Bool` and `g = bool_neg`, no map `f : A -> A -> Bool` is surjective. In particular no `f : Nat -> Nat -> Bool` is surjective.
3. (`FTN_Logic_And_Boundary.russell_no_naive_comprehension`) For any `A : U(0)` and `mem : A -> A -> U(0)`, naive comprehension `Pi(P : A -> U(0)) => Sig(r : A) => Pi(x : A) => Iff(mem(r, x), P(x))` yields `Empty` via `prop_not_no_fixpoint : Not(Iff(Not(P), P))`.

Stage 0 also verifies the cumulative typings `U(0) : U(1)`, `U(1) : U(2)`, and `U(0) : U(2)`. It rejects `U(0) : U(0)` (`girard_flat_u0`), `U(1) : U(1)` (`girard_flat_u1`), `refl : Eq(Bool, btrue, bfalse)` (`false_bool_eq_refl`), and `tt : Empty` (`empty_inhabited_by_tt`).

### 2.2 Polarized Chu duality and constructive completeness

In `FTN_Synthesis` (Stage 4), a polarized Chu space over `Empty` is the following type in `U(1)`:

```
Chu := Sig(P : U(0)) => Sig(N : U(0)) => (P -> N -> Empty)
```

Its positive witnesses `CPos(X) = P` are constructible truths, its negative witnesses `CNeg(X) = N` are refutations, and the clash pairing is `CClash(X) : P -> N -> Empty`. The dual `cperp(X)` swaps `P` and `N` and flips the pairing. A morphism `CMor(X, Y)` consists of `f : CPos(X) -> CPos(Y)`, `b : CNeg(Y) -> CNeg(X)`, and a proof of `Pi(p, r) => Eq(Empty, CClash(Y, f(p), r), CClash(X, p, b(r)))`.

**Theorem 2.2 (Polarized Chu involution and double-negation completeness).**
1. (`FTN_Synthesis.chu_perp_involution`) For every `X : Chu`, `CPos(cperp(cperp(X))) = CPos(X)` and `CNeg(cperp(cperp(X))) = CNeg(X)` hold definitionally, with proof `dpair(refl, refl)`.
2. (`FTN_Synthesis.chu_lift_bidirectional`) Every `f : A -> B` lifts to a Chu morphism from `(A, Not(A))` to `(B, Not(B))` by pairing `f` with its contrapositive `lam(nb, a) => nb(f(a))`.
3. (`FTN_Synthesis.no_third_witness`, `polarized_dn_completeness`) For every `P : U(0)`, both `Not(Pair(Not(P), Not(Not(P))))` and `Not(Not(Sum(P, Not(P))))` hold constructively.

### 2.3 Categorical rigidity, elementary topos primitives, and Yoneda

`FTN_Topos_NNO_Yoneda` (Stage 1) reflects `lawvere_fixed_point` and `cantor_no_surjection` from Stage 0 across `0 < 1`, while `lob_same_stage_blocked` confirms that same-stage reflection fails. It then defines small categories `SmallCat : U(1)`.

**Theorem 2.3 (Categorical rigidity, classifiers, NNO, and Yoneda).**
1. (`FTN_Topos_NNO_Yoneda.terminal_iso_unique`) Any two terminal objects in a `SmallCat` are isomorphic by a unique isomorphism.
2. (`FTN_Synthesis.explosion_initial_rigid`) Any two initial objects `E1, E2 : U(0)` admitting maps to `Empty` are canonically isomorphic, and every map `E1 -> E2` agrees pointwise with the canonical one.
3. (`FTN_Topos_NNO_Yoneda.pullback_universal`, `true_bool_pullback_square`, `omega_subobject_classifier_pullback`, `omega_classifier_unique_iff`) Constructive sigma-pullbacks satisfy the universal property of pullbacks. The arrow `true_arrow : Unit -> Bool` classifies decidable subobjects `SubBool(B, chi)`, and `Omega := U(0)` classifies general predicates `Sub(B, P) := Sig(b : B) => P(b)`, uniquely up to pointwise bi-implication.
4. (`FTN_Topos_NNO_Yoneda.nno_universal`, `lambek_nat_iso`; `FTN_Synthesis.nno_unique_up_to_unique_iso`) `Nat` satisfies the universal property of a natural numbers object and Lambek's isomorphism `Sum(Unit, Nat) ~= Nat`. Any `N : U(0)` with `IsNNO(N)` is isomorphic to `Nat` by a unique isomorphism.
5. (`FTN_Topos_NNO_Yoneda.yoneda_lemma`, `yoneda_preserves_id`, `yoneda_preserves_comp`, `yoneda_faithful`, `yoneda_full`, `yoneda_full_faithful`) Natural transformations `NatTrans(C, HomFunctor(C, A), F)` are in explicit bijection with `FObj(C, F, A)` modulo pointwise `NatEq`, and the Yoneda embedding is full and faithful.
6. (`FTN_Synthesis.stage0_consistency_shield`, `stage0_nontrivial_shield`) At Stage 4 there are explicit proofs of `Not(Unit -> Empty)` and `Not(Unit -> Eq(Bool, btrue, bfalse))`.

### 2.4 Double-negation logic and syntactic forcing

`FTN_Syntactic_Forcing` (Stage 1) develops the double-negation monad `DN(P) := Not(Not(P))` (`dn_inflationary`, `dn_monotone`, `dn_elim_on_neg`, `dn_idempotent`, `dn_preserves_and`, `dn_lem`, `dn_peirce`, `dn_de_morgan`, `dn_contraposition`). It then builds the 3-element Kripke splitting poset `SplitPoset` (`Root = 0`, `Left = 1`, `Right = 2`) with partial order `SplitLe` (`split_le_refl`, `split_le_trans`, `split_le_irrel`), an atomic forcing relation `Forces(cond, G)` that holds at `Left` and fails at `Root` and `Right`, and its negation `ForcesNot`.

**Theorem 2.4 (Syntactic forcing independence and Yoneda embedding).**
1. (`forces_mono`, `forces_not_mono`, `split_no_contradiction`) Atomic and negated forcing are downward monotone along `SplitLe`, and no condition forces both `G` and `Not G`.
2. (`left_forces_G`, `right_forces_not_G`, `root_forcing_independent`) `Left` forces `G`, `Right` forces `Not G`, and `Root` forces neither.
3. (`split_root_dense_decides_G`, `split_root_bforces_lem_G`) Every extension of `Root` has a further extension deciding `G` or `Not G`, so `Root` double-negation forces excluded middle for `G`.
4. (`split_root_is_terminal`, `split_poset_embeds_via_yoneda`) `SplitPosetCat` is a `SmallCat` with terminal object `SplitRootObj`, and it embeds fully and faithfully by `yoneda_full_faithful`.

## 3. Internal omega-completeness and the continuum dichotomy

Both blocks of `nlang/ftn/02_omega_woodin_continuum.n`, `FTN_Omega_Maximality` and `FTN_Woodin_Continuum_CH`, sit at Stage 0.

### 3.1 Constructive Peano arithmetic and internal omega-maximality

`FTN_Omega_Maximality` defines addition (`add`), predecessor (`pred`), and zero-discrimination (`IsZero`) by `nat_ind`, and proves `nat_zero_ne_succ`, `nat_succ_ne_zero`, `nat_succ_inj`, `add_zero`, `add_succ`, `add_comm`, `add_assoc`, and decidable equality `nat_eq_dec : Pi(a, b : Nat) => Sum(Eq(Nat, a, b), Not(Eq(Nat, a, b)))`.

On the object-level formula space `Form : U(1) = U(0)`, standard truth is `HoldsInN(f) := f` and the internal omega-proof predicate is `OmegaProof(f) := Pi(k : Nat) => f`. A theory `T : Form -> U(0)` is sound if `Pi(f) => T(f) -> HoldsInN(f)` and omega-complete if `Pi(f) => HoldsInN(f) -> T(f)`.

**Theorem 3.1 (Internal omega-rule and maximality).**
1. (`omega_rule`, `omega_sound`, `omega_complete`, `omega_consistent`, `omega_no_contradiction`, `omega_cut`) `OmegaProof` admits the infinitary omega-rule `(Pi(n : Nat) => OmegaProof(P(n))) -> OmegaProof(Pi(n : Nat) => P(n))`. It is sound, omega-complete, and consistent (`Not(OmegaProof(Empty))`), it proves no contradiction, and it is closed under cut.
2. (`sound_theory_embeds_in_omega`, `omega_no_proper_sound_extension`, `omega_maximality`, `omega_vs_truth_unique`) Every sound theory embeds into `OmegaProof`, and no sound extension of `OmegaProof` is proper. Any two sound, omega-complete theories are pointwise equivalent, and `Iff(OmegaProof(f), HoldsInN(f))`.
3. (`qf_nat_eq_syntactic_dichotomy`) For all `a, b : Nat`, either `OmegaProof(Eq(Nat, a, b))` or `OmegaProof(Not(Eq(Nat, a, b)))`.

### 3.2 Boolean forcing, Shoenfield absoluteness, and the continuum dichotomy

`FTN_Woodin_Continuum_CH` encodes the 3-element splitting poset as `SplitCond := Sum(Unit, Bool)`, with `Root = inl(tt)`, `Left = inr(btrue)`, `Right = inr(bfalse)`, and preorder `SplitLe`. Predicates are `FPred := SplitCond -> U(0)`. Double-negation forcing is

```
BForces(p, Phi) := Pi(q : SplitCond) => SplitLe(q, p) -> DN(Sig(r : SplitCond) => Pair(SplitLe(r, q), Phi(r)))
```

and universal forcing validity is `OmegaValid(Phi) := Pi(p : SplitCond) => BForces(p, Phi)`.

**Theorem 3.2 (Forcing validity and Shoenfield absoluteness for constant predicates).**
1. (`bforces_monotone`, `bforces_lem`, `omega_valid_lem`, `woodin_omega_consistent`) `BForces` is monotone, every `Phi : FPred` satisfies `OmegaValid(FOr(Phi, FNot(Phi)))`, and `Not(OmegaValid(ConstPred(Empty)))`.
2. (`shoenfield_upward_absoluteness`, `shoenfield_downward_absoluteness`, `shoenfield_qf_exact_absoluteness`, `shoenfield_extension_invariance`) Let `P : U(0)` and `ConstPred(P) := lam(_) => P`. Then `P -> OmegaValid(ConstPred(P))` and `BForces(p, ConstPred(P)) -> DN(P)`. If `Sum(P, Not(P))` is decidable, then `BForces(p, ConstPred(P)) -> P`, and `Iff(BForces(p, ConstPred(P)), BForces(q, ConstPred(P)))` for all `p, q : SplitCond`.

Let `ZoomPath := Nat -> Bool` be the type of Cantor-space paths. For a subset `S : ZoomPath -> U(0)`, `EnumerableTree(S)` holds when some `enum : Nat -> ZoomPath` surjects onto all `p` with `S(p)`, and `PerfectMitosisKernel(S)` holds when there are `embed, decode : ZoomPath -> ZoomPath` with `S(embed(p))` and `Eq(ZoomPath, decode(embed(p)), p)` for all `p : ZoomPath`.

**Theorem 3.3 (Uncountability and exclusive continuum dichotomy on `PhaseSubset`).**
1. (`zoom_path_diag`, `zoom_path_uncountable`) Every `f : Nat -> ZoomPath` omits its diagonal `zoom_diag(f)(n) = bnot(f(n, n))`, so `ZoomPath` is not enumerable.
2. (`perfect_kernel_injective`, `dichotomy_exclusive`) In any `PerfectMitosisKernel(S)` the map `embed` is injective, and `EnumerableTree(S)` and `PerfectMitosisKernel(S)` exclude each other.
3. (`scale_phase_continuum_dichotomy`, `scale_phase_exclusive_dichotomy`) Let `MitosisPhase := Sum(Nat, ZoomPath)`, with `PhaseSubset(inl(k))(p) := Eq(ZoomPath, p, pulse_path(k))` and `PhaseSubset(inr(_))(p) := Unit`. Every `ph : MitosisPhase` satisfies `Sum(EnumerableTree(PhaseSubset(ph)), PerfectMitosisKernel(PhaseSubset(ph)))` and `Not(Pair(EnumerableTree(PhaseSubset(ph)), PerfectMitosisKernel(PhaseSubset(ph))))`.

Theorem 3.3 is an internal constructive dichotomy in MLTT for the rule-generated family `PhaseSubset`. It does not decide the classical Continuum Hypothesis in ZFC (Section 7).

## 4. Hurwitz quaternions, metric rigidity, and Lyapunov flow

The algebraic and analytic results are the eight `space` blocks of `nlang/ftn/03_continuum_spine_and_universes.n` and `nlang/ftn/FTN.n`.

### 4.1 Monotone potential and arrow of time

In `FTN_ArrowOfTime`, take rational potentials `phi_A >= phi_B >= phi_C` and `eps >= 0`, and set `erased_f = phi_A - phi_B`, `erased_g = phi_B - phi_C`, and `erased_gf = phi_A - phi_C`.

**Proposition 4.1 (`FTN_ArrowOfTime`).**
`erased_f >= 0` (`cat_erased_nonneg`), `erased_gf == erased_f + erased_g` (`erasure_comp_additive`), and `phi_A - phi_A == 0` (`iso_forces_zero_erasure`). The inequality `-(1 + eps) >= 0` is refuted (`strict_erasure_blocks_inverse`).

### 4.2 Two-sided 4D Hurwitz pinch, chiral compass, and metric rigidity

In `nlang/lib/categories.n`, an 8D octonion is a pair in `HQ x HQ` with the Cayley-Dickson product `(aL, aR) * (bL, bR) = (aL * bL - conj(bR) * aR, bR * aL + aR * conj(bL))`, and a 16D sedenion is a 4-tuple in `HQ^4`. For a Hurwitz quaternion `q = w + xi + yj + zk` we write `norm_sq(q) = w^2 + x^2 + y^2 + z^2`. The tetrahedral `A_4` compass operator acts on a pure imaginary `v` by `compass(q, v)`, with scalar eigenvalue `compass_eig(q) = (4 w^2 - norm_sq(q)) / 3`.

**Theorem 4.2 (Two-sided 4D Hurwitz pinch and 3-step chiral ordering).**
1. (`prime_norm_multiplicative`, `prime_comp_associative`) In 4D `HQ`, `norm_sq(a * b) == norm_sq(a) * norm_sq(b)` and `(a * b) * c == a * (b * c)`.
2. (`pinch_2d_chiral_dead`) In 2D the 3-step real trace is symmetric: for complex `z1, z2, z3 : C`, `re((z1 * z2) * z3) == re((z2 * z1) * z3)`. This is the lower boundary.
3. (`two_step_trace_symmetric`, `two_step_compass_symmetric`, `three_step_chiral_order_alive`, `arity_3_chiral_invariant_nonzero`) In 4D `HQ`, the 2-step trace `re(a * b)` and the 2-step compass eigenvalue `compass_eig(a * b)` are symmetric in `(a, b)`, while `re((a * b) * c) == re((b * a) * c)` and `re(alt3) == 0` both fail. For the Hurwitz primes `P3 = quat(1,1,1,0)`, `P5 = quat(2,1,0,0)`, `P7 = quat(2,1,1,1)`, the products `(P3 * P5) * P7` and `(P5 * P3) * P7` both have norm `105` (`hurwitz_primes_3_5_7_norm_105`, `hurwitz_primes_swapped_norm_105`), and `compass_eig((P5 * P3) * P7) - compass_eig((P3 * P5) * P7) == 16` (`ascending_worm_beats_swapped_compass_by_16`).
4. (`pinch_8d_assoc_explode`, `pinch_8d_assoc_nonzero`) In 8D, for the octonions `A = (i, 0)`, `B = (j, 0)`, `C = (0, r8)`, the associator `(ocL, ocR) = (A * B) * C - A * (B * C)` satisfies `norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`, and `ocR == 0` is refuted. This is the first upper boundary.
5. (`pinch_16d_norm_explode`) In 16D, the sedenions `X = (k, 0, j, 0)` and `Y = (0, j, 0, -k)` violate norm multiplicativity, with `sed_norm_diff(X, Y) == -4`. This is the second upper boundary.

**Theorem 4.3 (Zero diagonal metric deformation freedom, `FTN_Continuous_Rigidity`).**
Let `g0, g1, g2, g3 >= 0` and `inv0` in `R` define `N_g(q) = g0 * w^2 + g1 * x^2 + g2 * y^2 + g3 * z^2` on `HQ`. Assume `g0 * inv0 == 1` and norm multiplicativity on `1, i, j, k`, that is, `g0 * g0 == g0`, `g1 * g1 == g0`, `g2 * g2 == g0`, `g3 * g3 == g0`, and `g1 * g2 == g3`. Then `g0 == 1` (`rigid_g0_eq_1`), and for `k = 1, 2, 3` we have `(g_k - 1) * (g_k + 1) == 0` (`rigid_g1_lock`, `rigid_g2_lock`, `rigid_g3_lock`) and `g_k + 1 >= 1` (`rigid_g1_pos`, `rigid_g2_pos`, `rigid_g3_pos`). Hence `g0 = g1 = g2 = g3 = 1`, and the metric has no continuous deformation parameters. Moreover `(9/4) * mu_k == 3` fixes `mu_k == 4/3` (`rigid_compass_mu_exact_4_3`).

### 4.3 Continuous 4D Lyapunov trichotomy and nonlinear boundaries

In `FTN_Polarized_Continuum_Pinch`, let `q : HQ`, `omega : PureHQ` (so `re(omega) = 0`), and `gamma : R_nonneg`. Consider the flow `dq/dt = -gamma * q + omega * q` and the quadratic potential `V(q) = norm_sq(q)`, with `dV = 2 * <q, dq>`.

**Theorem 4.4 (Continuous 4D Lyapunov split and nonlinear boundaries).**
1. (`su2_unitary_boundary_zero`) Left multiplication by a pure quaternion is tangent to `S^3`: `<q, omega * q> == 0`.
2. (`lyapunov_4d_exact_split`) Along `dq = -gamma * q + omega * q`, `dV == -2 * gamma * norm_sq(q)`.
3. (`lyapunov_forward_contracts_sos`, `lyapunov_reverse_explodes_sos`, `lyapunov_reverse_fails_contraction`) At `gamma = 4/3`, `-dV_fwd = (8/3) * norm_sq(q) >= 0`. With the sign reversed to `+4/3`, `dV_rev >= 0`, and `-dV_rev >= 0` is refuted.
4. (`hopf_cycle_potential_contracts_sos`) For `r : R` and `mu : R_nonneg`, the radial dissipation of the Hopf limit cycle satisfies `4 * r^2 * (r^2 - mu)^2 >= 0`.
5. (`hyperbolic_saddle_not_contract`, `hyperbolic_saddle_not_explode`, `hyperbolic_stable_branch_sos`, `hyperbolic_unstable_branch_sos`) For `dV_sad = 2 * (y^2 - x^2)`, neither `-dV_sad >= 0` nor `dV_sad >= 0` holds globally. On the stable branch `2 * x^2 >= 0` and on the unstable branch `2 * y^2 >= 0`, and both are sums of squares.

### 4.4 Compass shells, Bochner/Lichnerowicz bounds, async `T7/T5` fusion, and the `q = 163` RVW recurrence

The remaining four `space` blocks of `nlang/ftn/03_continuum_spine_and_universes.n` give the discrete spectral results.

**Theorem 4.5 (`FTN_Hurwitz_4D_Spine`).**
Let `p : HQ`, let `q : HQ` be a unit (`norm_sq(q) == 1`), let `v : PureHQ` and `beta >= 9/4`, and let `(f1, f2, f3, f4)` be zero-mean and of unit norm on `K4` (`sum f_i = 0`, `sum f_i^2 = 1`).
1. (`a4_shell_commutes`, `four_axis_eig_cancellation`, `four_axis_shell_cancellation`) `compass(p, compass(q, v)) == compass(q, compass(p, v))`. Summing over the four cyclic coordinate permutations of `q` annihilates both `compass_eig` and `compass(q, v)`.
2. (`s3_compass_lower_slab`, `s3_compass_upper_slab`) On `S^3`, `-1/3 <= compass_eig(q) <= 1`.
3. (`t3_compass_gap_four_thirds`, `t3_hits_k4_birth_three`, `k4_1plus3_prime_above_9_4`, `k4_splits_at_beta_2`) For `q_T3 = i + j + k`, `gap_T3 == 4/3` and `(9/4) * gap_T3 == 3`. On `K4`, `beta * lap_k4 >= 9` for all `beta >= 9/4`, while `2 * lap_k4 - 9 >= 0` fails at `beta = 2`.
4. (`cubic_mitosis_laplacian_bridge`, `two_prime_fusion_identity`) `(vA + vB)^3 - (vA^3 + vB^3 + beta * (vA + vB)^2 * wCut) == 3 * vA * vB * (vA + vB) - beta * (vA + vB)^2 * wCut`. At `vA = vB = V` this becomes `2 * V^2 * (3 * V - 2 * beta * g)`.

**Theorem 4.6 (`FTN_Bochner_2Cell_Lichnerowicz`).**
1. (`bochner_pair_pos`, `bochner_pair_neg`) For `c_abs >= 0`, `c_abs * (a^2 + b^2) +/- 2 * c_abs * a * b >= 0`.
2. (`k4_bochner_gap_exact_four`, `k4_bochner_gap_ge_four`) On `K4` with `sum f_i = 0` and `sum f_i^2 = 1`, `lap_k4 == 4`.
3. (`q3_zero_mean`, `q3_bochner_gap_ge_two`, `q3_birth_threshold_three`) For any zero-mean function on the 8 vertices of `Q3`, expanded in the 7 non-constant Walsh-Hadamard modes `(c1..c123)`, `q3_lap - 2 * q3_norm_sq >= 0`. Also `(9/2) * (2/3) == 3`.
4. (`k4_prism_euler_char_six`, `k4_prism_faces_decomp`) For the `K4` prism complex, `8 - 16 + 14 == 6`, with `8 + 6 == 14`.
5. (`lichnerowicz_gap_ge_kappa`, `lichnerowicz_operator_factor`, `lichnerowicz_forces_mitosis`) Let `kappa, d_gap, beta_l, d_thr >= 0` with `mu = kappa + d_gap` and `beta_l * kappa == 3 + d_thr`. Then `mu - kappa >= 0`, `mu^2 - kappa * mu == mu * (mu - kappa)`, and `beta_l * mu - 3 >= 0`.

**Theorem 4.7 (Asynchronous `T7/T5` fusion, `FTN_Async_T7_T5_Fusion`).**
Let `d >= g0 >= 0` and `x, y : R`, and set `sum_vol = d * (x^2 + y^2) + 2 * g0 * x * y` and `cross_v = (d * x + g0 * y) * (d * y + g0 * x)`.
1. (`async_fusion_exact_shift`, `async_desync_catalyzes_nonneg`, `async_critical_zero_shift`) `(d + g0) * sum_vol - 2 * cross_v == d * (d - g0) * (x - y)^2 >= 0`, with equality to zero at `g0 = d`.
2. (`k4_sync_beta_six`, `k4_t7_t5_exact_2343_571`, `k4_t7_t5_fuses_at_five`, `k4_sync_splits_at_five`) At `x7 = 3/7` and `y5 = 1/15`, `571 * num_75 == 2343 * den_75`, so the threshold is `2343/571 < 5`. Hence `5 * den_75 - num_75 >= 0` and the system fuses at `beta = 5`, whereas with the synchronous threshold `beta_sync = 6` it splits at `beta = 5`.

**Theorem 4.8 (Pure-rational `q = 163` RVW expander recurrence, `FTN_RVW_163_ContinuumTower`).**
Let `s_G, d_G, d_H >= 0`, `q >= 160`, `beta >= 6`, `B_rad = s_G + d_G`, and `s_H = B_rad^2 - d_H`.
1. (`rvw_cloud_lift_10_over_q`, `rvw_fixed_point_quarter`, `rvw_tower_laplacian_gap_half`) `2 * (2 * (1 + 1) + 1) == 10`, `4 * (1/4)^2 == 1/4`, and `mu_tower = 1 - 1/2 == 1/2`.
2. (`rvw_q_ge_160_bound`, `rvw_q163_hss_le_sixteenth`, `rvw_q163_g0_le_quarter`, `rvw_tower_invariant_quarter`) At `q = 163`, `s_ss_163 = 10/163 <= 1/16` and `(10/163)^2 <= 1/4`, and `4 * B_rad^2 - 2 * (s_G^2 + s_H) >= 0` holds over `Q`.
3. (`rvw_tower_mitosis_prime_beta6`, `rvw_tower_beta5_below_three`) `beta * mu_tower - 3 >= 0` for `beta >= 6`, while `5 * mu_tower - 3 >= 0` fails at `beta = 5`.

## 5. Stratified universe tower and the main theorem

`03_continuum_spine_and_universes.n` and `FTN.n` assemble a predicative reflection hierarchy in four stages, with the strict stage lag `s < t` enforced at every reflection.

Stage 1 (`FTN_Universe_Tower`) certifies `U(0) : U(1)`, `U(1) : U(2)`, `U(2) : U(3)`, and `russian_doll_e0_e1_e2_e3 : Pair(U(1), Pair(U(2), U(3)))` in `U(4)`. It lifts 18 continuous `space` certificates into `FTN_ContinuousSpine_U0 : U(0)`, forms `stage1_unified_record` in `U(2)`, and reflects five Stage-0 theorems across `0 < 1`. It rejects `U(0):U(0)`, `U(1):U(1)`, `U(2):U(2)`, and Stage-1 self-reflection.

Stage 2 (`FTN_Universe_Stage2`) reflects `stage1_unified_record` and `stage1_ref_rvw163` across `1 < 2`, forms `stage2_unified_record` in `U(3)`, and rejects Stage-2 self-reflection.

Stage 3 (`FTN_Universe_Stage3`) reflects `stage2_unified_record` across `2 < 3`, forms `stage3_unified_record` in `U(4)`, and rejects `U(3):U(3)` and Stage-3 self-reflection.

Stage 4 (`FTN_Synthesis`) reflects 20 theorems from lower stages (`0 < 4`, `1 < 4`, `3 < 4`). It forms `CompassPinch_U0 : U(0)` from five lifted continuous certificates (`prime_norm_multiplicative`, `ascending_worm_beats_swapped_compass_by_16`, `pinch_16d_norm_explode`, `pinch_8d_assoc_explode`, `lyapunov_4d_exact_split`) with witness `compass_pinch_witness`, and it forms `RussianDollStack_U4 : U(5) = Pair(U(4), Pair(U(3), Pair(U(2), U(1))))` with witness `ftn_russian_doll_u4 = dpair(U(3), dpair(U(2), dpair(U(1), U(0))))`. These combine into the main theorem.

**Theorem 5.1 (Fundamental Theorem of N, `FTN_Synthesis.ftn_theorem`).**
In `U(5)` (`Type 5` in `nlang/lean_out/FTN.lean`) there is an explicit proof term, using no axioms,

```
ftn_theorem :
  Pair(CompassPinch_U0,
       Pair(Pi(P : U(0)) => Not(Not(Sum(P, Not(P)))),
            RussianDollStack_U4))
```

namely `dpair(compass_pinch_witness, dpair(polarized_dn_completeness, ftn_russian_doll_u4))`. At the same stage the kernel rejects `girard_flat_u4_blocked` (`U(4) : U(4)`) and `lob_stage4_self_blocked` (`reflect` from Stage 4 to Stage 4).

The first component collects the quaternionic results of Section 4, the second is the double-negation completeness of Theorem 2.2, and the third is the universe tower of this section.

## 6. Machine verification and reproduction

The proof is checked by two independent kernels: the self-hosted prover `nc`, and Lean 4.34.1 running on an exported file that uses only `prelude`.

### 6.1 The self-hosted prover `nc`

`nc` is written in the `.n` language, in `nlang/src/01_ast_lex.n` through `08_lean_theory_export.n`. The bootstrap script `./nlang/bootstrap.sh` compiles the eight `.n` source files with `stage0_boot.py` to `stage1.c`, then lets the compiler rebuild itself, `stage1.c -> stage2.c -> stage3.c`, and checks that `stage1.c == stage2.c == stage3.c` bit for bit. Line 1 of each stage embeds the `--rt` path to `nlang/runtime/n_rt.h`, so the three stages agree in any checkout directory.

Inside `nc`, a `space` claim is first given a synthesized certificate, which is then checked independently. Polynomial identities are normalized in `PolyHQ` (`CertRefl`). Equalities on a constraint manifold come with polynomial cofactors (`CertIdeal`). Inequalities come with exact-rational sum-of-squares certificates (`CertSOS`, `CertArtinSOS`), found by pivoted `LDL^T` factorization and a Gram-nullspace Douglas-Rachford SDP. Negative probes (`probe_tear`, `probe_saddle`) check that the refuted statements fail on the constraint manifold. `theory` blocks go to the bidirectional MLTT kernel `06_mltt_kernel.n`, which has only total structural recursors, cumulative universes `U(i) <= U(j)`, and the strict `s < t` rule for reflection.

### 6.2 The `prelude`-only Lean 4.34.1 export

`./nlang/bin/nc export-lean nlang/ftn/FTN.n` reproduces `nlang/lean_out/FTN.lean` (7,546 lines) byte for byte. Its first line is `prelude`, so Lean's `Init` library and Mathlib are never loaded, and `propext`, `Quot.sound`, and `Classical.choice` are absent from the environment. The file declares its own raw CIC types and builds binary arithmetic (`Pos`, `ZInt`, `QRat`, `QPoly`, `HQ`) whose operations reduce in `O(log n)` depth. Ring laws are proved through a unary bridge (`Pos.toNat`, `ZInt.toPair`) used only in proofs, which avoids axioms, while the certificate checkers (`verify_refl_hq`, `verify_refl_uhq`, `verify_ideal_hq`, `verify_ideal_stepped`, `verify_sos_ge`, `verify_artin_sos_ge`) evaluate by kernel reduction on the binary representation. The MLTT layer is connected to these `Prop`-valued results by a single inductive type:

```lean
inductive NPropLift.{mu} (P : Prop) : Type mu where
  | mk (proof : P) : NPropLift P
```

The file has no `import` statements, no `axiom` declarations, no `sorry`, and no `NCadLink` stubs. Lean 4.34.1 checks all 235 exported declarations (`36 CertRefl + 6 CertIdeal + 25 CertSOS + 138 CertMLTT + 30 CertReflected`), and `#print axioms` prints `does not depend on any axioms` for each of the 235.

### 6.3 Theorem-to-symbol index

Table 2 lists 46 of the theorems from `nlang/ftn/*.n` with their certificate kind and the corresponding declaration in `nlang/lean_out/FTN.lean`. Each declaration sits in the Lean namespace named after its block and has a companion `<name>_staged` term.

| Source file | `.n` Block & Symbol | Certificate | Exported `FTN.lean` Declaration |
|---|---|---|---|
| `01_logic_topos_forcing.n` | `FTN_Logic_And_Boundary.lawvere_fixed_point` | `CertMLTT` (`U(1)`) | `def FTN_Logic_And_Boundary.lawvere_fixed_point` |
| `01_logic_topos_forcing.n` | `FTN_Logic_And_Boundary.cantor_no_surjection` | `CertMLTT` (`U(1)`) | `def FTN_Logic_And_Boundary.cantor_no_surjection` |
| `01_logic_topos_forcing.n` | `FTN_Logic_And_Boundary.russell_no_naive_comprehension` | `CertMLTT` (`U(1)`) | `def FTN_Logic_And_Boundary.russell_no_naive_comprehension` |
| `01_logic_topos_forcing.n` | `FTN_Topos_NNO_Yoneda.terminal_iso_unique` | `CertMLTT` (`U(1)`) | `def FTN_Topos_NNO_Yoneda.terminal_iso_unique` |
| `01_logic_topos_forcing.n` | `FTN_Topos_NNO_Yoneda.omega_subobject_classifier_pullback` | `CertMLTT` (`U(1)`) | `def FTN_Topos_NNO_Yoneda.omega_subobject_classifier_pullback` |
| `01_logic_topos_forcing.n` | `FTN_Topos_NNO_Yoneda.nno_universal` | `CertMLTT` (`U(1)`) | `def FTN_Topos_NNO_Yoneda.nno_universal` |
| `01_logic_topos_forcing.n` | `FTN_Topos_NNO_Yoneda.lambek_nat_iso` | `CertMLTT` (`U(0)`) | `def FTN_Topos_NNO_Yoneda.lambek_nat_iso` |
| `01_logic_topos_forcing.n` | `FTN_Topos_NNO_Yoneda.yoneda_full_faithful` | `CertMLTT` (`U(1)`) | `def FTN_Topos_NNO_Yoneda.yoneda_full_faithful` |
| `01_logic_topos_forcing.n` | `FTN_Syntactic_Forcing.dn_lem` | `CertMLTT` (`U(1)`) | `def FTN_Syntactic_Forcing.dn_lem` |
| `01_logic_topos_forcing.n` | `FTN_Syntactic_Forcing.root_forcing_independent` | `CertMLTT` (`U(0)`) | `def FTN_Syntactic_Forcing.root_forcing_independent` |
| `01_logic_topos_forcing.n` | `FTN_Syntactic_Forcing.split_poset_embeds_via_yoneda` | `CertMLTT` (`U(0)`) | `def FTN_Syntactic_Forcing.split_poset_embeds_via_yoneda` |
| `02_omega_woodin_continuum.n` | `FTN_Omega_Maximality.omega_maximality` | `CertMLTT` (`U(1)`) | `def FTN_Omega_Maximality.omega_maximality` |
| `02_omega_woodin_continuum.n` | `FTN_Omega_Maximality.omega_vs_truth_unique` | `CertMLTT` (`U(1)`) | `def FTN_Omega_Maximality.omega_vs_truth_unique` |
| `02_omega_woodin_continuum.n` | `FTN_Woodin_Continuum_CH.omega_valid_lem` | `CertMLTT` (`U(1)`) | `def FTN_Woodin_Continuum_CH.omega_valid_lem` |
| `02_omega_woodin_continuum.n` | `FTN_Woodin_Continuum_CH.shoenfield_extension_invariance` | `CertMLTT` (`U(1)`) | `def FTN_Woodin_Continuum_CH.shoenfield_extension_invariance` |
| `02_omega_woodin_continuum.n` | `FTN_Woodin_Continuum_CH.dichotomy_exclusive` | `CertMLTT` (`U(1)`) | `def FTN_Woodin_Continuum_CH.dichotomy_exclusive` |
| `02_omega_woodin_continuum.n` | `FTN_Woodin_Continuum_CH.scale_phase_exclusive_dichotomy` | `CertMLTT` (`U(0)`) | `def FTN_Woodin_Continuum_CH.scale_phase_exclusive_dichotomy` |
| `03_continuum_spine_and_universes.n` | `FTN_ArrowOfTime.erasure_comp_additive` | `CertRefl` | `theorem FTN_ArrowOfTime.erasure_comp_additive` |
| `03_continuum_spine_and_universes.n` | `FTN_Hurwitz_4D_Spine.a4_shell_commutes` | `CertRefl` | `theorem FTN_Hurwitz_4D_Spine.a4_shell_commutes` |
| `03_continuum_spine_and_universes.n` | `FTN_Hurwitz_4D_Spine.four_axis_shell_cancellation` | `CertRefl` | `theorem FTN_Hurwitz_4D_Spine.four_axis_shell_cancellation` |
| `03_continuum_spine_and_universes.n` | `FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4` | `CertSOS` | `theorem FTN_Hurwitz_4D_Spine.k4_1plus3_prime_above_9_4` |
| `03_continuum_spine_and_universes.n` | `FTN_Bochner_2Cell_Lichnerowicz.k4_bochner_gap_exact_four` | `CertIdeal` | `theorem FTN_Bochner_2Cell_Lichnerowicz.k4_bochner_gap_exact_four` |
| `03_continuum_spine_and_universes.n` | `FTN_Bochner_2Cell_Lichnerowicz.q3_bochner_gap_ge_two` | `CertSOS` | `theorem FTN_Bochner_2Cell_Lichnerowicz.q3_bochner_gap_ge_two` |
| `03_continuum_spine_and_universes.n` | `FTN_Bochner_2Cell_Lichnerowicz.lichnerowicz_forces_mitosis` | `CertSOS` | `theorem FTN_Bochner_2Cell_Lichnerowicz.lichnerowicz_forces_mitosis` |
| `03_continuum_spine_and_universes.n` | `FTN_Async_T7_T5_Fusion.async_fusion_exact_shift` | `CertRefl` | `theorem FTN_Async_T7_T5_Fusion.async_fusion_exact_shift` |
| `03_continuum_spine_and_universes.n` | `FTN_Async_T7_T5_Fusion.k4_t7_t5_fuses_at_five` | `CertSOS` | `theorem FTN_Async_T7_T5_Fusion.k4_t7_t5_fuses_at_five` |
| `03_continuum_spine_and_universes.n` | `FTN_RVW_163_ContinuumTower.rvw_tower_mitosis_prime_beta6` | `CertSOS` | `theorem FTN_RVW_163_ContinuumTower.rvw_tower_mitosis_prime_beta6` |
| `03_continuum_spine_and_universes.n` | `FTN_Universe_Tower.stage1_unified_record` | `CertMLTT` (`U(2)`) | `def FTN_Universe_Tower.stage1_unified_record` |
| `03_continuum_spine_and_universes.n` | `FTN_Universe_Stage2.stage2_unified_record` | `CertMLTT` (`U(3)`) | `def FTN_Universe_Stage2.stage2_unified_record` |
| `03_continuum_spine_and_universes.n` | `FTN_Universe_Stage3.stage3_unified_record` | `CertMLTT` (`U(4)`) | `def FTN_Universe_Stage3.stage3_unified_record` |
| `FTN.n` | `FTN_RecursiveCompass_Chain.prime_norm_multiplicative` | `CertRefl` | `theorem FTN_RecursiveCompass_Chain.prime_norm_multiplicative` |
| `FTN.n` | `FTN_RecursiveCompass_Chain.ascending_worm_beats_swapped_compass_by_16` | `CertRefl` | `theorem FTN_RecursiveCompass_Chain.ascending_worm_beats_swapped_compass_by_16` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.pinch_2d_chiral_dead` | `CertRefl` | `theorem FTN_Polarized_Continuum_Pinch.pinch_2d_chiral_dead` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.pinch_8d_assoc_explode` | `CertRefl` | `theorem FTN_Polarized_Continuum_Pinch.pinch_8d_assoc_explode` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.pinch_16d_norm_explode` | `CertRefl` | `theorem FTN_Polarized_Continuum_Pinch.pinch_16d_norm_explode` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.lyapunov_4d_exact_split` | `CertRefl` | `theorem FTN_Polarized_Continuum_Pinch.lyapunov_4d_exact_split` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.lyapunov_forward_contracts_sos` | `CertSOS` | `theorem FTN_Polarized_Continuum_Pinch.lyapunov_forward_contracts_sos` |
| `FTN.n` | `FTN_Polarized_Continuum_Pinch.hopf_cycle_potential_contracts_sos` | `CertSOS` | `theorem FTN_Polarized_Continuum_Pinch.hopf_cycle_potential_contracts_sos` |
| `FTN.n` | `FTN_Continuous_Rigidity.rigid_g0_eq_1` | `CertIdeal` | `theorem FTN_Continuous_Rigidity.rigid_g0_eq_1` |
| `FTN.n` | `FTN_Continuous_Rigidity.rigid_compass_mu_exact_4_3` | `CertIdeal` | `theorem FTN_Continuous_Rigidity.rigid_compass_mu_exact_4_3` |
| `FTN.n` | `FTN_Synthesis.chu_perp_involution` | `CertMLTT` (`U(1)`) | `def FTN_Synthesis.chu_perp_involution` |
| `FTN.n` | `FTN_Synthesis.polarized_dn_completeness` | `CertMLTT` (`U(1)`) | `def FTN_Synthesis.polarized_dn_completeness` |
| `FTN.n` | `FTN_Synthesis.explosion_initial_rigid` | `CertMLTT` (`U(1)`) | `def FTN_Synthesis.explosion_initial_rigid` |
| `FTN.n` | `FTN_Synthesis.nno_unique_up_to_unique_iso` | `CertMLTT` (`U(1)`) | `def FTN_Synthesis.nno_unique_up_to_unique_iso` |
| `FTN.n` | `FTN_Synthesis.stage0_consistency_shield` | `CertMLTT` (`U(0)`) | `def FTN_Synthesis.stage0_consistency_shield` |
| `FTN.n` | `FTN_Synthesis.ftn_theorem` | `CertMLTT` (`U(5)`) | `def FTN_Synthesis.ftn_theorem` |

### 6.4 Reproduction

The repository is https://github.com/near-research-org/N.

On plain Linux or macOS with `python3`, `clang` (or `cc`), and Lean 4.34.1, one script runs the bootstrap, the `nc` check, the export comparison, the Lean check, and the axiom audit:

```bash
./nlang/verify_ftn.sh
```

The same steps by hand:

```bash
./nlang/bootstrap.sh
./nlang/bin/nc check nlang/ftn/FTN.n
./nlang/bin/nc export-lean nlang/ftn/FTN.n -o /tmp/FTN_check.lean
cmp -s nlang/lean_out/FTN.lean /tmp/FTN_check.lean
lean nlang/lean_out/FTN.lean
./nlang/bin/nc export-lean nlang/ftn/FTN.n --print-axioms -o /tmp/FTN_axioms.lean
lean /tmp/FTN_axioms.lean
```

With Nix or on NixOS, using the pinned flake:

```bash
nix run .#verify-ftn
nix flake check
```

On an AWS NixOS EC2 instance (`x86_64` by default, or `--arch arm64`):

```bash
nix develop --command lean-aws up --yes
nix develop --command lean-aws sync
nix develop --command lean-aws verify-ftn
nix develop --command lean-aws down --yes
```

The GitHub Actions workflow `.github/workflows/verify-ftn.yml` runs `nix flake check` and `nix run .#verify-ftn` on every push to `main` and on every pull request.

## 7. Scope

What is proved here is the mathematical content of `nlang/ftn/FTN.n` and `nlang/lean_out/FTN.lean`. Two related questions are left open.

The first is physical. Whether this mathematical structure matches laboratory particle physics, quantum field theory, gravity, and cosmology is an empirical question, pursued separately in `nlang/toe/ToE.n` and `NEARS_HYPOTHESIS.md`. The open problems there include the 4-loop QED value of `a_e`, the 23 continuous parameters of the Standard Model (among them `1/alpha(0) = 137.035999206(11)`), the continuum 4D `SU(3)` Yang-Mills mass gap, and General Relativity together with observational cosmology. Theorem 4.8 concerns a discrete expander recurrence and does not imply the Yang-Mills mass gap.

The second is set-theoretic. Theorem 3.3 is an internal constructive dichotomy for `PhaseSubset` in MLTT, and it does not decide the classical Continuum Hypothesis in ZFC.
