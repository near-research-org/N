# A Proof of the Mathematical Quasi-Theory of Everything: The Fundamental Theorem of N (`FTN`) in a Self-Hosted Prover and Zero-Axiom `prelude`-Only Lean 4

Pedro Antonio Villanueva Juarez  
Near Research  
Repository: https://github.com/near-research-org/N

## Abstract

We present the Fundamental Theorem of N (`FTN`), a 1,004-line formalization across four source files (`nlang/ftn/01_logic_topos_forcing.n`, `02_omega_woodin_continuum.n`, `03_continuum_spine_and_universes.n`, and `FTN.n`) containing 235 proved claims, theorems, and stage-lagged reflections together with 24 negative soundness and boundary probes. We refer to `FTN` as a Mathematical Quasi-Theory of Everything because it joins, inside one constructive formal system without axioms, six mathematical components: (i) dependent type theory with polarized Chu duality, categorical rigidity, elementary topos primitives, and syntactic forcing; (ii) internal omega-completeness and an exclusive continuum dichotomy for a rule-generated family of Cantor-space paths; (iii) a two-sided 4D Hurwitz quaternionic dimension pinch from 16D sedenions, 8D octonions, and 2D complex numbers, together with zero diagonal metric deformation freedom; (iv) a continuous 4D Lyapunov flow law `dV/dt = -2 * gamma * ||q||^2` with Hopf cycle and hyperbolic saddle boundaries; (v) discrete spectral-gap bounds on `K4`, `Q3`, asynchronous `T7/T5` fusion, and a constant-degree `q = 163` Reingold-Vadhan-Wigderson expander tower; and (vi) a predicative cumulative universe tower `U(0) : U(1) : U(2) : U(3) : U(4)` with strict time-staged reflection `s < t`. Physical and empirical claims (Near's Hypothesis / Quasi-Hilbert's Sixth Problem in `nlang/toe/ToE.n`) are kept strictly outside this proof.

Verification runs across two independent kernels. First, the self-hosted compiler and prover `nc` (`nlang/src/01_ast_lex.n` through `08_lean_theory_export.n`, 11,568 lines) reaches a bit-for-bit bootstrap fixed point (`stage1.c == stage2.c == stage3.c`) and checks all 235 proved items and 24 negative probes in 0.10 s. Second, `nc export-lean` compiles `nlang/ftn/FTN.n` deterministically into `nlang/lean_out/FTN.lean` (7,546 lines), a standalone Lean 4.34.1 file starting with `prelude` on line 1, with zero imports, zero `Init`, zero Mathlib, zero `sorry`, and zero `NCadLink` stubs. Standalone Lean 4.34.1 checks all 235 exported declarations in about 11 to 14 s, and `#print axioms` reports `does not depend on any axioms` on all 235 of 235 declarations, excluding `propext`, `Quot.sound`, and `Classical.choice`.

## 1. Problem statement and structure of the formalization

Formal developments usually separate dependent type theory (topos constructions, forcing, universe hierarchies) from continuous algebraic and semialgebraic geometry over division algebras (norm multiplicativity, ideal elimination, sum-of-squares positivity, Lyapunov flows). Combining them inside a standard proof assistant typically imports classical choice, propositional extensionality, quotient axioms, and real-number libraries.

The Fundamental Theorem of N (`FTN`) formalizes both sides in one constructive system over exact rationals (`Q`) and 4D Hurwitz quaternions (`HQ`) without axioms. An explicit lifting constructor connects `Prop`-valued algebraic certificates to `Type`-valued terms in a predicative universe stack `U(0) : U(1) : U(2) : U(3) : U(4)`, while strict stage ordering `s < t` blocks same-stage reflection.

We use the name "Mathematical Quasi-Theory of Everything" for the proved mathematical core `nlang/ftn/FTN.n` to distinguish it from a physical Theory of Everything. Whether this mathematical structure reproduces laboratory particle physics, quantum field theory, gravity, and cosmology is a separate empirical question, formulated as Near's Hypothesis in `NEARS_HYPOTHESIS.md` and tested in `nlang/toe/ToE.n`. Section 7 states the boundary between what is proved unconditionally here and what remains open empirically.

Table 1 lists the four source files of `FTN` and their verified counts in `nc` and `nlang/lean_out/FTN.lean`.

| Source file (`nlang/ftn/`) | Lines | Blocks (`space` / `theory`) | Claims / Theorems | Reflections | Negative probes |
|---|---:|---|---:|---:|---:|
| `01_logic_topos_forcing.n` | 394 | 0 `space`, 3 `theory` | 67 | 2 | 5 (`4 paradox`, `1 lob`) |
| `02_omega_woodin_continuum.n` | 183 | 0 `space`, 2 `theory` | 47 | 0 | 0 |
| `03_continuum_spine_and_universes.n` | 200 | 5 `space`, 3 `theory` | 54 (`41 space`, `13 theory`) | 8 | 11 (`4 saddle`, `4 paradox`, `3 lob`) |
| `FTN.n` | 227 | 3 `space`, 1 `theory` | 37 (`26 space`, `11 theory`) | 20 | 8 (`3 tear`, `3 saddle`, `1 paradox`, `1 lob`) |
| **Total** | **1,004** | **8 `space`, 9 `theory`** | **205** (`67` + `138`) | **30** | **24** (`9 paradox`, `5 lob`, `7 saddle`, `3 tear`) |

The sum of proved declarations is `67 + 138 + 30 = 235`. In addition, `FTN.n` and `03_continuum_spine_and_universes.n` import user-space algebraic definitions (Cayley-Dickson 8D octonions `HQ x HQ`, 16D sedenions `HQ^4`, alternating polynomials `alt2..alt4`) from `nlang/lib/categories.n` (115 lines).

## 2. Dual-kernel verification architecture

### 2.1 Self-hosted compiler and prover (`nc`)

The prover `nc` is written in `.n` across eight source files totaling 11,568 lines:

1. `01_ast_lex.n` (329 lines): lexer and AST definitions.
2. `02_parser_emit.n` (1,300 lines): parser and C99 code generator.
3. `03_poly_hq.n` (1,037 lines): exact arbitrary-precision rational arithmetic and multivariate 4D quaternionic polynomial algebra (`PolyHQ`).
4. `04_sos_cad_kernel.n` (3,495 lines): semialgebraic certificate search, independent certificate verification, and CAD tear/saddle analysis.
5. `05_driver.n` (882 lines): CLI driver (`compile`, `check`, `cad-json`, `export-lean`).
6. `06_mltt_kernel.n` (1,147 lines): bidirectional Martin-Lof dependent type theory kernel.
7. `07_lean_export.n` (1,565 lines): standalone `prelude` Lean 4.34.1 exporter for `space` blocks.
8. `08_lean_theory_export.n` (1,813 lines): standalone `prelude` Lean 4.34.1 exporter for `theory` blocks and `NPropLift` fusion.

The bootstrap script `nlang/bootstrap.sh` compiles these eight files in three stages:

1. `python3 nlang/stage0_boot.py` compiles `nlang/src/*.n` to `nlang/build/stage1.c`, and `clang -O2` builds `nlang/bin/nc_stage1`.
2. `nc_stage1 compile` compiles the same eight `.n` files to `nlang/build/stage2.c`, and `clang -O2` builds `nlang/bin/nc`.
3. `nc compile` compiles the same eight `.n` files to `nlang/build/stage3.c`.
4. `cmp -s` confirms `stage1.c == stage2.c == stage3.c` bit-for-bit.

Because `bootstrap.sh` passes `--rt "$(pwd)/nlang/runtime/n_rt.h"`, line 1 of `stage1.c`, `stage2.c`, and `stage3.c` contains the absolute `#include` path to `n_rt.h`. The fixed-point identity `stage1.c == stage2.c == stage3.c` therefore holds bit-for-bit in every checkout directory, while the raw file SHA-256 depends on the checkout path passed to `--rt`.

Inside `nc`, algebraic `space` claims are proved by certificate synthesis followed by independent kernel checking (`kernel_verify_eq`, `kernel_verify_ge`):

- Exact polynomial identities normalize both sides in `PolyHQ` (`CertRefl`).
- Manifold equalities modulo `where` equations produce explicit polynomial cofactors (`CertIdeal`).
- Semialgebraic inequalities (`lhs >= rhs`) synthesize exact-rational sum-of-squares certificates (`CertSOS`, `CertArtinSOS`) via a pipeline of Newton-filtered Gram matrices with pivoted `LDL^T` factorization (`exact_sos_poly`), Gram-nullspace Douglas-Rachford semidefinite projection (`drs_proj_gram_affine`, `exact_sos_gram_sdp`), and Putinar/Schmudgen/Artin Positivstellensatz search (`exact_putinar_sdp`, `prove_ge_sos`).
- Negative probes (`probe_tear`, `probe_saddle`) run counterexample search over the constraint manifold (`cad_find_min_on_manifold`, `cad_analyze_tear`) and fail the build if a probe is unexpectedly provable.
- Empirical suites (used in `nlang/toe/ToE.n`, not needed by `FTN.n`) evaluate exact-rational `data`, `bound`, and `audit` checks.

Dependent type theory `theory` blocks are checked by `06_mltt_kernel.n`, which implements bidirectional type checking (`t_check`, `t_infer`), weak head normal form reduction (`t_whnf`), alpha-beta-iota conversion (`t_conv`), cumulative universe subtyping `U(i) <= U(j)` for `i <= j` (`t_subtype`), and strict stage ordering `s < t` for `reflect`. Only total structural recursors exist (`empty_elim`, `unit_ind`, `bool_ind`, `nat_ind`, `sum_ind`, `eq_ind`); there is no general recursion and no axiom declaration syntax. The primitives `cad_prop("Space.claim")` and `cad_wit("Space.claim")` lift a previously verified `space` claim into `U(0)` of a `theory` block.

Running `./nlang/bin/nc check nlang/ftn/FTN.n` checks all 235 proved items and 24 probes in 0.10 s real time with 0 unexpected failures.

### 2.2 Pure `prelude`, zero-axiom Lean 4.34.1 export (`nlang/lean_out/FTN.lean`)

Running `./nlang/bin/nc export-lean nlang/ftn/FTN.n -o nlang/lean_out/FTN.lean` emits a single self-contained Lean 4.34.1 module (7,546 lines, 1,415,958 bytes). Re-exporting from `nc` reproduces the committed `nlang/lean_out/FTN.lean` byte-for-byte.

Line 1 of `nlang/lean_out/FTN.lean` is `prelude`. Bypassing Lean's `Init` library is required to achieve literal zero axioms in Lean 4.34.1: Lean's standard `Init` environment declares `propext`, `Quot.sound`, and `Classical.choice`, and standard arithmetic types (`Int`, `Rat`), quotient APIs, or tactics (`simp`, `omega`, `ac_rfl`) introduce transitive dependencies on `propext` and `Quot.sound`. Starting with `prelude` strips `Init` entirely, so Lean's kernel accepts only raw inductive types, definitions, and proof terms declared in the file itself.

The exported file has four layers:

1. Raw CIC bootstrap (lines 1 to 130). Declares `PUnit`, `Unit`, `Empty`, `Eq` (with `Eq.ndrec`, `Eq.subst`, `cast`, `Eq.symm`, `Eq.trans`, `congrArg`, `congr`, `congrArg2`), `HEq`, `Bool`, `Ordering`, `True`, `False`, `And`, `Or`, `Not`, `Ne`, `Prod`, `PProd`, `PSigma`, `PSum`, `PNat`, and `List`.
2. Logarithmic binary arithmetic with a proof-only unary bridge (`namespace NCLean`, lines 133 to 3945). Evaluating polynomial certificates in unary Peano arithmetic (`PNat`) is exponential in coefficient size. The exporter defines binary positive integers `Pos` (`xH`, `xO`, `xI`) and signed binary integers `ZInt` (`zero`, `pos`, `neg`), whose `add`, `sub`, `mul`, and `beq` run in `O(log n)` depth during kernel reduction. To prove the ring laws of `Pos` and `ZInt` without axioms, the file defines proof-only maps `Pos.toNat : Pos -> PNat` and `ZInt.toPair : ZInt -> Prod PNat PNat` with setoid equivalence `pairEq`, proving injectivity (`Pos.toNat_inj`, `ZInt.eq_of_pairEq`) and homomorphisms once. The kernel never evaluates `toNat` or `toPair` when checking a certificate. On top of `ZInt` and `Pos`, the file builds exact rationals `QRat`, sparse multivariate polynomials `QPoly`, 4D quaternions `HQ`, polynomial quaternions `QPoly4`, and reified ASTs (`HQExpr`, `UHQExpr`, `IdealExpr`).
3. Proof-by-reflection verifiers and staged `space` proofs (lines 3475 to 5847). Six reflection theorems inside `NCLean` verify continuous certificates directly by kernel reduction of decidable checkers:
   - `verify_refl_hq` and `verify_refl_uhq` for exact 4D quaternionic polynomial identities (`CertRefl`: 36 claims in `FTN.lean`).
   - `verify_ideal_hq` and `verify_ideal_stepped` for cofactor-tracked ideal elimination modulo manifold equations (`CertIdeal`: 6 claims in `FTN.lean`).
   - `verify_sos_ge` for Positivstellensatz sum-of-squares certificates checking positive rational weights, hypothesis-weighted squares, and ideal cofactors (`CertSOS`: 25 claims in `FTN.lean`).
   - `verify_artin_sos_ge` for Artin Hilbert-17th rational SOS certificates with zero-locus boundary reduction (available in the kernel for rational certificates).
   Each proved `space` claim exports a Lean `theorem` in `Prop` and a companion `<name>_staged` term of type `Staged <stage> <P>`, where `Staged.reflect` requires a proof of `PNat.lt s t`.
4. Fused MLTT layer and zero-axiom `NPropLift` bridge (lines 5854 to 7546). Defines raw inductive types `NEmpty`, `NUnit`, `NBool`, `NNat`, `NSum`, `NSig`, `NEq`, `NULift`, `NNatLe`, `NNatLt`, `NStaged`, total recursors in `namespace NMLTT`, and the single bridge type:

```lean
inductive NPropLift.{mu} (P : Prop) : Type mu where
  | mk (proof : P) : NPropLift P
```

Every `cad_prop("Space.claim")` translates to `NPropLift.{0} (Space.claim_staged.prop)` and every `cad_wit("Space.claim")` translates to `NPropLift.mk (Space.claim_staged.proof)`. There are 0 `NCadLink` axioms or stubs, 0 `import` lines, 0 `axiom` declarations, and 0 `sorry` occurrences.

Across all 235 proved items (`36 CertRefl + 6 CertIdeal + 25 CertSOS + 138 CertMLTT + 30 CertReflected = 235`), standalone `lean nlang/lean_out/FTN.lean` succeeds in Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`) in 11 to 14 s, and running `nc export-lean nlang/ftn/FTN.n --print-axioms` followed by `lean` yields 235 lines of `<Namespace>.<name> does not depend on any axioms` with 0 non-zero axiom reports.

## 3. Pillar I: Constructive logic, polarized Chu duality, categorical rigidity, and syntactic forcing

Pillar I spans `nlang/ftn/01_logic_topos_forcing.n` (394 lines: `FTN_Logic_And_Boundary`, `FTN_Topos_NNO_Yoneda`, `FTN_Syntactic_Forcing`) and the polarized Chu, rigidity, and Stage-0 shield theorems in `FTN_Synthesis` (`nlang/ftn/FTN.n`).

### 3.1 Identity, Lawvere fixed points, Cantor, and Russell obstructions

In `FTN_Logic_And_Boundary` (Stage 0), negation is `Not(P) := P -> Empty` and bi-implication is `Iff(P, Q) := Pair(P -> Q, Q -> P)`. Using only `eq_ind`, `unit_ind`, and `bool_ind`, the module proves symmetry, transitivity, congruence, and transport for `Eq` (`eq_sym`, `eq_trans`, `eq_cong`, `transport`), `Unit` uniqueness (`unit_eta`, `unit_eq`, `unit_ne_empty_iff`), and Boolean discrimination via large elimination `BoolIsTrue : Bool -> U(0)` (`btrue_ne_bfalse`, `bool_neg_involution`, `bool_neg_no_fixpoint`).

**Theorem 3.1 (Lawvere fixed point, Cantor, and Russell).**
Let `A, B : U(0)`.
1. (`FTN_Logic_And_Boundary.lawvere_fixed_point`) If `f : A -> A -> B` is surjective onto `A -> B` (or pointwise surjective, `lawvere_fixed_point_pointwise`), then every endomorphism `g : B -> B` has a fixed point: `Sig(b : B) => Eq(B, g(b), b)`.
2. (`FTN_Logic_And_Boundary.cantor_no_surjection`, `cantor_nat_no_surjection`) Taking `B = Bool` and `g = bool_neg`, no `f : A -> A -> Bool` is surjective (or pointwise surjective); in particular no `f : Nat -> Nat -> Bool` is surjective.
3. (`FTN_Logic_And_Boundary.russell_no_naive_comprehension`) For any `A : U(0)` and `mem : A -> A -> U(0)`, naive comprehension `Pi(P : A -> U(0)) => Sig(r : A) => Pi(x : A) => Iff(mem(r, x), P(x))` implies `Empty`, via `prop_not_no_fixpoint : Not(Iff(Not(P), P))`.

Four negative probes verify that Stage 0 rejects `U(0) : U(0)` (`girard_flat_u0`), `U(1) : U(1)` (`girard_flat_u1`), `refl : Eq(Bool, btrue, bfalse)` (`false_bool_eq_refl`), and `tt : Empty` (`empty_inhabited_by_tt`), while confirming cumulative typing `U(0) : U(1)`, `U(1) : U(2)`, and `U(0) : U(2)`.

### 3.2 Polarized Chu duality and constructive completeness

In `FTN_Synthesis` (Stage 4), a polarized Chu space over `Empty` is defined in `U(1)` as

```
Chu := Sig(P : U(0)) => Sig(N : U(0)) => (P -> N -> Empty)
```

with projections `CPos(X) = P` (constructible witnesses), `CNeg(X) = N` (refutations), and `CClash(X) : P -> N -> Empty`. The dual `cperp(X)` swaps positive and negative witnesses and flips the clash pairing. A Chu morphism `CMor(X, Y)` consists of a forward map `f : CPos(X) -> CPos(Y)`, a backward map `b : CNeg(Y) -> CNeg(X)`, and an adjointness witness `Eq(Empty, CClash(Y, f(p), r), CClash(X, p, b(r)))`.

**Theorem 3.2 (Polarized Chu involution and double-negation completeness).**
1. (`FTN_Synthesis.chu_perp_involution`) For every `X : Chu`, `CPos(cperp(cperp(X))) = CPos(X)` and `CNeg(cperp(cperp(X))) = CNeg(X)` definitionally (`dpair(refl, refl)`).
2. (`FTN_Synthesis.chu_lift_bidirectional`) Every function `f : A -> B` lifts to a Chu morphism from `(A, Not(A))` to `(B, Not(B))` by pairing `f` with its contrapositive `lam(nb, a) => nb(f(a))`.
3. (`FTN_Synthesis.no_third_witness`, `polarized_dn_completeness`) For every `P : U(0)`, `Not(Pair(Not(P), Not(Not(P))))` and `Not(Not(Sum(P, Not(P))))` hold constructively with zero classical axioms.

### 3.3 Elementary topos primitives, categorical rigidity, Yoneda, and Stage-0 shield

`FTN_Topos_NNO_Yoneda` (Stage 1) first reflects `lawvere_fixed_point` and `cantor_no_surjection` from Stage 0 across `0 < 1`, and blocks same-stage reflection via `probe_lob lob_same_stage_blocked`. It then defines `SmallCat : U(1)` (objects in `U(0)`, hom-sets in `U(0)`, identity, composition, left/right unit laws, and associativity) and proves:

**Theorem 3.3 (Categorical rigidity, classifiers, NNO, and Yoneda).**
1. (`FTN_Topos_NNO_Yoneda.terminal_iso_unique`) Any two terminal objects `T1, T2` in a `SmallCat` are isomorphic via a unique isomorphism.
2. (`FTN_Synthesis.explosion_initial_rigid`) Any two initial objects `E1, E2 : U(0)` admitting maps `E1 -> Empty` and `E2 -> Empty` are canonically isomorphic, and every morphism `E1 -> E2` equals the canonical one pointwise.
3. (`FTN_Topos_NNO_Yoneda.pullback_universal`, `true_bool_pullback_square`, `omega_subobject_classifier_pullback`, `omega_classifier_unique_iff`) Constructive sigma-pullbacks satisfy the pullback universal property; `true_arrow : Unit -> Bool` classifies decidable subobjects `SubBool(B, chi)`; and `Omega := U(0)` with `omega_true : Unit -> Omega` classifies general predicates `Sub(B, P) := Sig(b : B) => P(b)` uniquely up to pointwise bi-implication.
4. (`FTN_Topos_NNO_Yoneda.nno_universal`, `lambek_nat_iso`; `FTN_Synthesis.nno_unique_up_to_unique_iso`) `Nat` with `zero` and `succ` satisfies the Natural Numbers Object universal property, satisfies Lambek's isomorphism `Sum(Unit, Nat) ~= Nat`, and any object `N : U(0)` satisfying `IsNNO(N)` is uniquely isomorphic to `Nat`.
5. (`FTN_Topos_NNO_Yoneda.yoneda_lemma`, `yoneda_preserves_id`, `yoneda_preserves_comp`, `yoneda_faithful`, `yoneda_full`, `yoneda_full_faithful`) For any `C : SmallCat`, `A : CatObj(C)`, and covariant functor `F : CovFunctor(C)`, natural transformations `NatTrans(C, HomFunctor(C, A), F)` are in explicit bijection with `FObj(C, F, A)` (modulo pointwise `NatEq`), and the Yoneda map into presheaves is full and faithful.
6. (`FTN_Synthesis.stage0_consistency_shield`, `stage0_nontrivial_shield`) At Stage 4, `Not(Unit -> Empty)` and `Not(Unit -> Eq(Bool, btrue, bfalse))` are proved as explicit type-theoretic terms.

### 3.4 Double-negation logic and syntactic forcing on `SplitPoset`

`FTN_Syntactic_Forcing` (Stage 1) develops the double-negation monad `DN(P) := Not(Not(P))`, proving `dn_inflationary`, `dn_monotone`, `dn_elim_on_neg`, `dn_idempotent`, `dn_preserves_and`, `dn_lem`, `dn_peirce`, `dn_de_morgan`, and `dn_contraposition`.

It then constructs the 3-element Kripke splitting poset `SplitPoset` encoded on `Nat` (`Root = 0`, `Left = 1`, `Right = 2`) with partial order `SplitLe` (proving reflexivity `split_le_refl`, transitivity `split_le_trans`, and proof irrelevance `split_le_irrel`), atomic forcing `Forces(cond, G)` holding at `Left` and failing at `Root` and `Right`, and `ForcesNot`.

**Theorem 3.4 (Syntactic forcing independence and Yoneda embedding).**
1. (`forces_mono`, `forces_not_mono`, `split_no_contradiction`) Atomic and negated forcing are downward monotone along `SplitLe`, and no condition forces both `G` and `Not G`.
2. (`left_forces_G`, `right_forces_not_G`, `root_forcing_independent`) `Left` forces `G`, `Right` forces `Not G`, and `Root` forces neither `G` nor `Not G`.
3. (`split_root_dense_decides_G`, `split_root_bforces_lem_G`) Every extension of `Root` has a further extension deciding `G` or `Not G`, so `Root` double-negation forces excluded middle for `G`.
4. (`split_root_is_terminal`, `split_poset_embeds_via_yoneda`) `SplitPosetCat` is an instance of `SmallCat` with terminal object `SplitRootObj` and embeds fully and faithfully via `yoneda_full_faithful`.

## 4. Pillar II: Internal omega-maximality, Shoenfield absoluteness, and constructive continuum dichotomy

Pillar II is formalized in `nlang/ftn/02_omega_woodin_continuum.n` (183 lines, 47 theorems across `FTN_Omega_Maximality` and `FTN_Woodin_Continuum_CH`, both at Stage 0).

### 4.1 Constructive Peano arithmetic and internal omega-maximality

`FTN_Omega_Maximality` builds addition (`add`), predecessor (`pred`), and zero-discrimination (`IsZero`) by `nat_ind`, proving `nat_zero_ne_succ`, `nat_succ_ne_zero`, `nat_succ_inj`, `add_zero`, `add_succ`, `add_comm`, `add_assoc`, and decidable equality `nat_eq_dec : Pi(a, b : Nat) => Sum(Eq(Nat, a, b), Not(Eq(Nat, a, b)))`.

It then defines an internal object-level formula space `Form : U(1) = U(0)`, standard truth `HoldsInN(f) := f`, and the internal omega-proof predicate `OmegaProof(f) := Pi(k : Nat) => f`. A theory `T : Form -> U(0)` is sound (`TheorySound(T)`) if `Pi(f) => T(f) -> HoldsInN(f)`, and omega-complete (`TheoryOmegaComplete(T)`) if `Pi(f) => HoldsInN(f) -> T(f)`.

**Theorem 4.1 (Internal omega-rule and maximality).**
1. (`omega_rule`, `omega_sound`, `omega_complete`, `omega_consistent`, `omega_no_contradiction`, `omega_cut`) `OmegaProof` admits the infinitary omega-rule `(Pi(n : Nat) => OmegaProof(P(n))) -> OmegaProof(Pi(n : Nat) => P(n))`, is sound and omega-complete, is consistent (`Not(OmegaProof(Empty))`), avoids contradiction, and is closed under cut.
2. (`sound_theory_embeds_in_omega`, `omega_no_proper_sound_extension`, `omega_maximality`, `omega_vs_truth_unique`) Every sound theory embeds into `OmegaProof`; no sound extension of `OmegaProof` is proper; any two theories that are both sound and omega-complete are pointwise equivalent (`Iff(T1(f), T2(f))`); and in particular `Iff(OmegaProof(f), HoldsInN(f))`.
3. (`qf_nat_eq_syntactic_dichotomy`) For all `a, b : Nat`, either `OmegaProof(Eq(Nat, a, b))` or `OmegaProof(Not(Eq(Nat, a, b)))`.

### 4.2 Boolean forcing, Shoenfield absoluteness, and the constructive continuum dichotomy

`FTN_Woodin_Continuum_CH` represents the 3-element splitting poset directly as `SplitCond := Sum(Unit, Bool)` (`Root = inl(tt)`, `Left = inr(btrue)`, `Right = inr(bfalse)`) with preorder `SplitLe`, forcing predicates `FPred := SplitCond -> U(0)`, double-negation Boolean forcing

```
BForces(p, Phi) := Pi(q : SplitCond) => SplitLe(q, p) -> DN(Sig(r : SplitCond) => Pair(SplitLe(r, q), Phi(r)))
```

and universal forcing validity `OmegaValid(Phi) := Pi(p : SplitCond) => BForces(p, Phi)`.

**Theorem 4.2 (Forcing validity and Shoenfield absoluteness for constant predicates).**
1. (`bforces_monotone`, `bforces_lem`, `omega_valid_lem`, `woodin_omega_consistent`) `BForces` is monotone, every predicate `Phi : FPred` satisfies `OmegaValid(FOr(Phi, FNot(Phi)))`, and `Not(OmegaValid(ConstPred(Empty)))`.
2. (`shoenfield_upward_absoluteness`, `shoenfield_downward_absoluteness`, `shoenfield_qf_exact_absoluteness`, `shoenfield_extension_invariance`) For any `P : U(0)` lifted as `ConstPred(P) := lam(_) => P`: `P -> OmegaValid(ConstPred(P))`; `BForces(p, ConstPred(P)) -> DN(P)`; if `Sum(P, Not(P))` is decidable then `BForces(p, ConstPred(P)) -> P` and `Iff(BForces(p, ConstPred(P)), BForces(q, ConstPred(P)))` for all `p, q : SplitCond`.

To formulate a constructive continuum dichotomy without classical cardinality axioms, the module defines Cantor-space paths `ZoomPath := Nat -> Bool` and two properties of a subset `S : ZoomPath -> U(0)`:

- `EnumerableTree(S)`: there exists `enum : Nat -> ZoomPath` surjecting onto all `p` satisfying `S(p)`.
- `PerfectMitosisKernel(S)`: there exist `embed, decode : ZoomPath -> ZoomPath` such that `S(embed(p))` and `Eq(ZoomPath, decode(embed(p)), p)` for all `p : ZoomPath`.

**Theorem 4.3 (Diagonal uncountability and exclusive continuum dichotomy on `PhaseSubset`).**
1. (`zoom_path_diag`, `zoom_path_uncountable`) Every `f : Nat -> ZoomPath` omits its diagonal `zoom_diag(f)(n) = bnot(f(n, n))`, so `ZoomPath` is not enumerable.
2. (`perfect_kernel_injective`, `dichotomy_exclusive`) Any `PerfectMitosisKernel(S)` has injective `embed`, and `EnumerableTree(S)` and `PerfectMitosisKernel(S)` are mutually exclusive (`EnumerableTree(S) -> PerfectMitosisKernel(S) -> Empty`).
3. (`scale_phase_continuum_dichotomy`, `scale_phase_exclusive_dichotomy`) For the explicit phase parameter space `MitosisPhase := Sum(Nat, ZoomPath)` and subset family `PhaseSubset(inl(k))(p) := Eq(ZoomPath, p, pulse_path(k))`, `PhaseSubset(inr(_))(p) := Unit`, every phase `ph : MitosisPhase` satisfies `Sum(EnumerableTree(PhaseSubset(ph)), PerfectMitosisKernel(PhaseSubset(ph)))` and `Not(Pair(EnumerableTree(PhaseSubset(ph)), PerfectMitosisKernel(PhaseSubset(ph))))`.

Remark: Theorem 4.3 is an internal constructive dichotomy proved in MLTT for the explicit rule-generated family `PhaseSubset`; it does not decide the classical Continuum Hypothesis in ZFC (see Section 7).

## 5. Pillar III: 4D Hurwitz pinch, metric rigidity, Lyapunov flow, and discrete spectral spine

Pillar III consists of the eight `space` blocks in `nlang/ftn/03_continuum_spine_and_universes.n` and `nlang/ftn/FTN.n` (67 continuous claims, 7 `probe_saddle` refutations, and 3 `probe_tear` refutations), all verified over exact `Q` and 4D `HQ` in both `nc` and `FTN.lean`.

### 5.1 Monotone potential and arrow of time

In `FTN_ArrowOfTime`, given rational potentials `phi_A >= phi_B >= phi_C` and `eps >= 0`, define erasure `erased_f = phi_A - phi_B`, `erased_g = phi_B - phi_C`, and `erased_gf = phi_A - phi_C`.

**Proposition 5.1 (`FTN_ArrowOfTime`).**
1. (`cat_erased_nonneg`, `CertSOS`) `erased_f >= 0`.
2. (`erasure_comp_additive`, `CertRefl`) `erased_gf == erased_f + erased_g`.
3. (`iso_forces_zero_erasure`, `CertRefl`) `phi_A - phi_A == 0`.
4. (`strict_erasure_blocks_inverse`, `probe_saddle`) `-(1 + eps) >= 0` is refuted.

### 5.2 Two-sided 4D Hurwitz pinch, chiral 3-step compass, and metric rigidity

In `FTN_RecursiveCompass_Chain` and `FTN_Polarized_Continuum_Pinch`, higher Cayley-Dickson algebras are encoded inside user space (`nlang/lib/categories.n`) as pairs `HQ x HQ` (8D octonions with product `(aL, aR) * (bL, bR) = (aL * bL - conj(bR) * aR, bR * aL + aR * conj(bL))`) and 4-tuples `HQ^4` (16D sedenions). For any quaternion `q = w + xi + yj + zk`, `norm_sq(q) = w^2 + x^2 + y^2 + z^2`, the tetrahedral `A_4` compass operator acts on pure imaginary `v` by `compass(q, v)`, and its scalar eigenvalue is `compass_eig(q) = (4 w^2 - norm_sq(q)) / 3` (on unit `S^3`, `(4 w^2 - 1) / 3`).

**Theorem 5.2 (Two-sided 4D Hurwitz pinch and 3-step chiral ordering).**
1. (`prime_norm_multiplicative`, `prime_comp_associative`, `CertRefl`) In 4D `HQ`, `norm_sq(a * b) == norm_sq(a) * norm_sq(b)` and `(a * b) * c == a * (b * c)`.
2. Lower boundary at 2D (`pinch_2d_chiral_dead`, `CertRefl`): For complex numbers `z1, z2, z3 : C`, 3-step real trace is order-blind: `re((z1 * z2) * z3) == re((z2 * z1) * z3)`.
3. 4D chiral wake-up at arity 3 (`two_step_trace_symmetric`, `two_step_compass_symmetric`, `CertRefl`; `three_step_chiral_order_alive`, `arity_3_chiral_invariant_nonzero`, `probe_tear`): In 4D `HQ`, 2-step trace `re(a * b)` and 2-step compass eigenvalue `compass_eig(a * b)` are symmetric in `(a, b)`, whereas 3-step trace `re((a * b) * c) == re((b * a) * c)` and `re(alt3) == 0` fail. On the ascending Hurwitz prime chain `P3 = quat(1,1,1,0)`, `P5 = quat(2,1,0,0)`, `P7 = quat(2,1,1,1)`, both `(P3 * P5) * P7` and `(P5 * P3) * P7` have norm `105` (`hurwitz_primes_3_5_7_norm_105`, `hurwitz_primes_swapped_norm_105`), while `compass_eig((P5 * P3) * P7) - compass_eig((P3 * P5) * P7) == 16` (`ascending_worm_beats_swapped_compass_by_16`).
4. Upper boundary at 8D (`pinch_8d_assoc_explode`, `CertRefl`; `pinch_8d_assoc_nonzero`, `probe_tear`): For octonions `A = (i, 0)`, `B = (j, 0)`, `C = (0, r8)` in `HQ x HQ`, the associator `(ocL, ocR) = (A * B) * C - A * (B * C)` satisfies `norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`, and `ocR == 0` is refuted.
5. Upper boundary at 16D (`pinch_16d_norm_explode`, `CertRefl`): In 16D sedenions `HQ^4`, the explicit zero-divisor pair `X = (k, 0, j, 0)` and `Y = (0, j, 0, -k)` violates norm multiplicativity with `sed_norm_diff(X, Y) == -4`.

**Theorem 5.3 (Zero diagonal metric deformation freedom, `FTN_Continuous_Rigidity`).**
Let `g0, g1, g2, g3 >= 0` and `inv0` in `R` define a diagonal quadratic form `N_g(q) = g0 * w^2 + g1 * x^2 + g2 * y^2 + g3 * z^2` on `HQ` satisfying invertibility `g0 * inv0 == 1` and norm multiplicativity on the basis `1, i, j, k`: `g0 * g0 == g0`, `g1 * g1 == g0`, `g2 * g2 == g0`, `g3 * g3 == g0`, and `g1 * g2 == g3`. Then:
1. (`rigid_g0_eq_1`, `CertIdeal`) `g0 == 1`.
2. (`rigid_g1_lock`, `rigid_g2_lock`, `rigid_g3_lock`, `CertIdeal`) `(g_k - 1) * (g_k + 1) == 0` for `k = 1, 2, 3`.
3. (`rigid_g1_pos`, `rigid_g2_pos`, `rigid_g3_pos`, `CertSOS`) `g_k + 1 >= 1` for `k = 1, 2, 3`, forcing `g0 = g1 = g2 = g3 = 1` with zero continuous deformation parameters.
4. (`rigid_compass_mu_exact_4_3`, `CertIdeal`) The threshold relation `(9/4) * mu_k == 3` fixes `mu_k == 4/3`.

### 5.3 Continuous 4D Lyapunov trichotomy and nonlinear boundaries

In `FTN_Polarized_Continuum_Pinch`, let `q : HQ`, `omega : PureHQ` (`re(omega) = 0`), and `gamma : R_nonneg`, and define the linear 4D flow `dq/dt = -gamma * q + omega * q` and quadratic Lyapunov potential `V(q) = norm_sq(q)` with time derivative `dV = 2 * <q, dq>`.

**Theorem 5.4 (Continuous 4D Lyapunov split and nonlinear boundaries).**
1. (`su2_unitary_boundary_zero`, `CertRefl`) Pure-quaternion left multiplication is strictly tangent to `S^3`: `<q, omega * q> == 0`.
2. (`lyapunov_4d_exact_split`, `CertRefl`) Along `dq = -gamma * q + omega * q`, `dV == -2 * gamma * norm_sq(q)`.
3. (`lyapunov_forward_contracts_sos`, `lyapunov_reverse_explodes_sos`, `CertSOS`; `lyapunov_reverse_fails_contraction`, `probe_saddle`) At `gamma = 4/3`, `-dV_fwd = (8/3) * (w^2 + x^2 + y^2 + z^2) >= 0`; reversing sign to `+4/3` yields `dV_rev >= 0` while `-dV_rev >= 0` is refuted.
4. (`hopf_cycle_potential_contracts_sos`, `CertSOS`) For `r : R` and `mu : R_nonneg`, the Hopf limit-cycle radial dissipation `4 * r^2 * (r^2 - mu)^2 >= 0`.
5. (`hyperbolic_saddle_not_contract`, `hyperbolic_saddle_not_explode`, `probe_saddle`; `hyperbolic_stable_branch_sos`, `hyperbolic_unstable_branch_sos`, `CertSOS`) For the hyperbolic saddle `dV_sad = 2 * (y^2 - x^2)`, neither `-dV_sad >= 0` nor `dV_sad >= 0` holds globally, while the stable (`2 * x^2 >= 0`) and unstable (`2 * y^2 >= 0`) branch restrictions are sums of squares.

### 5.4 Discrete 4D compass shells, Bochner/Lichnerowicz bounds, async `T7/T5` fusion, and the `q = 163` RVW tower

Four `space` blocks in `nlang/ftn/03_continuum_spine_and_universes.n` establish the discrete spectral spine:

**Theorem 5.5 (`FTN_Hurwitz_4D_Spine`).**
For `p : HQ`, unit `q : HQ` (`norm_sq(q) == 1`), `v : PureHQ`, `beta >= 9/4`, and zero-mean unit-norm vector `(f1, f2, f3, f4)` on `K4` (`sum f_i = 0`, `sum f_i^2 = 1`):
1. (`a4_shell_commutes`, `CertRefl`) `compass(p, compass(q, v)) == compass(q, compass(p, v))`.
2. (`four_axis_eig_cancellation`, `four_axis_shell_cancellation`, `CertRefl`) Summing over the four cyclic coordinate permutations of `q` annihilates both `compass_eig` and `compass(q, v)`.
3. (`s3_compass_lower_slab`, `s3_compass_upper_slab`, `CertSOS`) On `S^3`, `-1/3 <= compass_eig(q) <= 1`.
4. (`t3_compass_gap_four_thirds`, `t3_hits_k4_birth_three`, `CertRefl`; `k4_1plus3_prime_above_9_4`, `CertSOS`; `k4_splits_at_beta_2`, `probe_saddle`) For `q_T3 = i + j + k`, `gap_T3 == 4/3` and `(9/4) * gap_T3 == 3`. On `K4`, `beta * lap_k4 >= 9` for all `beta >= 9/4`, while `2 * lap_k4 - 9 >= 0` fails at `beta = 2`.
5. (`cubic_mitosis_laplacian_bridge`, `two_prime_fusion_identity`, `CertRefl`) Exact algebraic bridge `(vA + vB)^3 - (vA^3 + vB^3 + beta * (vA + vB)^2 * wCut) == 3 * vA * vB * (vA + vB) - beta * (vA + vB)^2 * wCut`, specializing at `vA = vB = V` to `2 * V^2 * (3 * V - 2 * beta * g)`.

**Theorem 5.6 (`FTN_Bochner_2Cell_Lichnerowicz`).**
1. (`bochner_pair_pos`, `bochner_pair_neg`, `CertSOS`) For `c_abs >= 0`, `c_abs * (a^2 + b^2) +/- 2 * c_abs * a * b >= 0`.
2. (`k4_bochner_gap_exact_four`, `CertIdeal`; `k4_bochner_gap_ge_four`, `CertSOS`) On `K4` with `sum f_i = 0`, `sum f_i^2 = 1`, `lap_k4 == 4`.
3. (`q3_zero_mean`, `CertRefl`; `q3_bochner_gap_ge_two`, `CertSOS`; `q3_birth_threshold_three`, `CertRefl`) For any zero-mean function on the 8 vertices of the 3-cube `Q3` expanded in the 7 non-constant Walsh-Hadamard modes `(c1..c123)`, `q3_lap - 2 * q3_norm_sq >= 0`, and `(9/2) * (2/3) == 3`.
4. (`k4_prism_euler_char_six`, `k4_prism_faces_decomp`, `CertRefl`) For the `K4` prism complex, `8 - 16 + 14 == 6` with `8 + 6 == 14`.
5. (`lichnerowicz_gap_ge_kappa`, `lichnerowicz_forces_mitosis`, `CertSOS`; `lichnerowicz_operator_factor`, `CertRefl`) For `kappa, d_gap, beta_l, d_thr >= 0` with `mu = kappa + d_gap` and `beta_l * kappa == 3 + d_thr`, `mu - kappa >= 0`, `mu^2 - kappa * mu == mu * (mu - kappa)`, and `beta_l * mu - 3 >= 0`.

**Theorem 5.7 (Asynchronous `T7/T5` fusion, `FTN_Async_T7_T5_Fusion`).**
For `d >= g0 >= 0` and `x, y : R`, with `sum_vol = d * (x^2 + y^2) + 2 * g0 * x * y` and `cross_v = (d * x + g0 * y) * (d * y + g0 * x)`:
1. (`async_fusion_exact_shift`, `CertRefl`; `async_desync_catalyzes_nonneg`, `CertSOS`; `async_critical_zero_shift`, `CertRefl`) `(d + g0) * sum_vol - 2 * cross_v == d * (d - g0) * (x - y)^2 >= 0`, vanishing identically at `g0 = d`.
2. (`k4_sync_beta_six`, `k4_t7_t5_exact_2343_571`, `CertRefl`; `k4_t7_t5_fuses_at_five`, `CertSOS`; `k4_sync_splits_at_five`, `probe_saddle`) At `x7 = 3/7`, `y5 = 1/15`, the asynchronous critical threshold satisfies `571 * num_75 == 2343 * den_75` (`2343/571 < 5`), so `5 * den_75 - num_75 >= 0` fuses at `beta = 5`, whereas the synchronous threshold `beta_sync = 6` splits at `beta = 5`.

**Theorem 5.8 (Pure-rational `q = 163` RVW expander recurrence, `FTN_RVW_163_ContinuumTower`).**
For `s_G, d_G, d_H >= 0`, `q >= 160`, `beta >= 6`, `B_rad = s_G + d_G`, and `s_H = B_rad^2 - d_H`:
1. (`rvw_cloud_lift_10_over_q`, `rvw_fixed_point_quarter`, `rvw_tower_laplacian_gap_half`, `CertRefl`) `2 * (2 * (1 + 1) + 1) == 10`, `4 * (1/4)^2 == 1/4`, and `mu_tower = 1 - 1/2 == 1/2`.
2. (`rvw_q_ge_160_bound`, `rvw_q163_hss_le_sixteenth`, `rvw_q163_g0_le_quarter`, `rvw_tower_invariant_quarter`, `CertSOS`) At `q = 163`, `s_ss_163 = 10/163 <= 1/16`, `(10/163)^2 <= 1/4`, and the zig-zag recurrence invariant `4 * B_rad^2 - 2 * (s_G^2 + s_H) >= 0` holds purely over `Q`.
3. (`rvw_tower_mitosis_prime_beta6`, `CertSOS`; `rvw_tower_beta5_below_three`, `probe_saddle`) `beta * mu_tower - 3 >= 0` for all `beta >= 6`, while `5 * mu_tower - 3 >= 0` fails at `beta = 5`.

## 6. Stratified universe tower and master assembly

### 6.1 Russian-doll universe stack (`Stages 1 to 4`)

`03_continuum_spine_and_universes.n` and `FTN.n` build a four-stage predicative reflection tower enforcing `s < t` at every reflection:

- Stage 1 (`FTN_Universe_Tower`) certifies `U(0) : U(1)`, `U(1) : U(2)`, `U(2) : U(3)`, and `russian_doll_e0_e1_e2_e3 : Pair(U(1), Pair(U(2), U(3)))` in `U(4)`. It lifts 18 continuous `space` certificates via `cad_prop`/`cad_wit` into `FTN_ContinuousSpine_U0 : U(0)`, packs `stage1_unified_record : Stage1_ReflectedRecord` in `U(2)`, reflects five Stage-0 theorems across `0 < 1`, and rejects `U(0):U(0)`, `U(1):U(1)`, `U(2):U(2)`, and Stage-1 self-reflection.
- Stage 2 (`FTN_Universe_Stage2`) reflects `stage1_unified_record` and `stage1_ref_rvw163` across `1 < 2`, builds `stage2_unified_record : Stage2_ReflectedRecord` in `U(3)`, and rejects Stage-2 self-reflection.
- Stage 3 (`FTN_Universe_Stage3`) reflects `stage2_unified_record` across `2 < 3`, builds `stage3_unified_record : Stage3_ReflectedRecord` in `U(4)`, and rejects `U(3):U(3)` and Stage-3 self-reflection.
- Stage 4 (`FTN_Synthesis`) reflects 20 theorems spanning all lower stages (`0 < 4`, `1 < 4`, `3 < 4`), defines `CompassPinch_U0 : U(0)` combining five lifted continuous certificates (`prime_norm_multiplicative`, `ascending_worm_beats_swapped_compass_by_16`, `pinch_16d_norm_explode`, `pinch_8d_assoc_explode`, `lyapunov_4d_exact_split`) with witness `compass_pinch_witness`, defines `RussianDollStack_U4 : U(5) = Pair(U(4), Pair(U(3), Pair(U(2), U(1))))` with witness `ftn_russian_doll_u4 = dpair(U(3), dpair(U(2), dpair(U(1), U(0))))`, and assembles the master theorem:

**Theorem 6.1 (Fundamental Theorem of N, `FTN_Synthesis.ftn_theorem`).**
In `U(5)` (`Type 5` in `nlang/lean_out/FTN.lean`), there exists an explicit zero-axiom proof term

```
ftn_theorem :
  Pair(CompassPinch_U0,
       Pair(Pi(P : U(0)) => Not(Not(Sum(P, Not(P)))),
            RussianDollStack_U4))
```

constructed as `dpair(compass_pinch_witness, dpair(polarized_dn_completeness, ftn_russian_doll_u4))`. At the same stage, `girard_flat_u4_blocked` (`U(4) : U(4)`) and `lob_stage4_self_blocked` (`reflect` from Stage 4 to Stage 4) are rejected by the kernel.

### 6.2 Theorem-to-symbol verification table

Table 2 maps representative theorems from all four `.n` files to their certificate kind and exported Lean 4 declaration in `nlang/lean_out/FTN.lean`.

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

## 7. Scope boundaries and non-claims

1. Unconditionally proved (`nlang/ftn/FTN.n` and `nlang/lean_out/FTN.lean`): all 235 declarations and 24 negative probes in Sections 2 to 6 are proved from zero axioms in both `nc` and `prelude`-only Lean 4.34.1.
2. Empirical physics (`nlang/toe/ToE.n`, `NEARS_HYPOTHESIS.md`) is not proved here. The separate physics suite `nlang/toe/ToE.n` checks 794 claims and 174 probes/audits in `nc` (1.19 s) against laboratory measurements. Several physical frontiers remain open and can still falsify Near's Hypothesis:
   - Higher-order quantum field theory loops, including 4-loop electron anomalous magnetic moment `a_e` against Penning-trap measurements.
   - The 23 continuous parameters of the Standard Model, including the low-energy fine-structure constant `1/alpha(0) = 137.035999206(11)` (for which the bare `137` and threshold-adjusted audits in `ToE.n` currently report `FAIL (exp)`), the 12 fermion masses, Higgs parameters, CKM/PMNS mixing angles, and strong-CP `theta_QCD`.
   - The continuum 4D `SU(3)` Yang-Mills mass gap and hadron spectrum. The discrete `q = 163` RVW spectral-gap recurrence in Theorem 5.8 does not prove continuum 4D Yang-Mills confinement or mass gap.
   - General Relativity and observational cosmology audited against replicated observations.
3. ZFC independence problems are not decided here. `FTN_Woodin_Continuum_CH` proves an internal double-negation forcing calculus on the 3-element poset `SplitCond`, Shoenfield absoluteness for constant predicates, and an exclusive continuum dichotomy for the explicitly parameterized family `PhaseSubset` in MLTT. It does not prove or refute the Continuum Hypothesis in ZFC.

## 8. Independent reproduction

All source files, the self-hosted compiler, and the exported Lean 4 module are hosted at:

https://github.com/near-research-org/N

### 8.1 Plain Linux or macOS (no Nix required)

Prerequisites: `python3`, `clang` (or `cc`), and Lean 4.34.1 (`elan` / `lean`).

Run the combined verification script:

```bash
./nlang/verify_ftn.sh
```

Or run each verification step directly:

```bash
# 1. Self-hosted bootstrap fixed point (stage1.c == stage2.c == stage3.c)
./nlang/bootstrap.sh

# 2. Check all 235 FTN theorems and 24 negative probes in nc (~0.10 s)
./nlang/bin/nc check nlang/ftn/FTN.n

# 3. Verify deterministic Lean 4 export matches committed nlang/lean_out/FTN.lean
./nlang/bin/nc export-lean nlang/ftn/FTN.n -o /tmp/FTN_check.lean
cmp -s nlang/lean_out/FTN.lean /tmp/FTN_check.lean

# 4. Type-check nlang/lean_out/FTN.lean in standalone prelude-only Lean 4.34.1 (~11-14 s)
lean nlang/lean_out/FTN.lean

# 5. Audit #print axioms on all 235 exported declarations (expect 235 zero-axiom lines)
./nlang/bin/nc export-lean nlang/ftn/FTN.n --print-axioms -o /tmp/FTN_axioms.lean
lean /tmp/FTN_axioms.lean
```

### 8.2 Pinned Nix / NixOS

```bash
nix run .#verify-ftn
nix flake check
```

### 8.3 AWS NixOS EC2 verification

```bash
nix develop --command lean-aws up --yes
nix develop --command lean-aws sync
nix develop --command lean-aws verify-ftn
nix develop --command lean-aws down --yes
```

### 8.4 GitHub Actions CI

The workflow `.github/workflows/verify-ftn.yml` executes the bootstrap fixed-point check, `nc check nlang/ftn/FTN.n`, deterministic export comparison against `nlang/lean_out/FTN.lean`, standalone Lean 4.34.1 checking, and the 235-declaration `#print axioms` audit on every push and pull request.
