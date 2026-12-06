# N1, FTN & 𝒩-Theory: Mathematical Foundation, Architecture, and Proving Guide

## Single-Language FTN Architecture & Anti-Drift Rules

N constructs programs and proofs recursively in one mathematical language. The canonical session rules
are in the [root AGENTS.md](../../../../../AGENTS.md). The stage-8 witness inhabits
$\mathsf{Irr}\times\mathsf{Dec}_u\times\mathsf{Phase}\times\mathsf{Front}_u$ in $U_{u+1}$ for every $u$,
with zero axioms. It carries the quaternionic pinch through the stage-7 certificate in decomposition.
See [PAPER_v2.md, Theorem 7.9](../../../../../PAPER_v2.md#77-the-four-pillars).

- Define pure maps in predicative $\mathcal T$ by equations, composition and structural recursion.
  Use the fixed Four-Pillar `Nat` for prime multiplicities and semiring reflection. Reflect only across $s<t$.
- Use polarized Chu morphisms for effects and IO. Map valid witnesses forward and faults backward,
  preserving the pairing. Generate the algebra with $\top_0,(\cdot)^\perp,\otimes,\circ,\uparrow$.
- Keep real and complex polynomial algebra in 4D `HQ` using `space`, `PolyHQ` and `CertSOS`.
  Post-FTN `theory` forbids parallel continuum types, unary-`Nat` continuum encodings and duplicate Chu structures.
- Apply the root syntax rules as legacy code migrates. Historical syntax and stage tables below document
  existing constructions. New work must reuse checked N terms and exclude C-style control flow and Lean/Mathlib ports.

---

## 1. The Architecture of N1 and `nc`

N1 is a single unified proof and computation system backed by one 100% self-hosted ARM64 compiler (`nc`), written purely in `.n` (`nc/src/*.n`). `nc` emits native ARM64 Mach-O executables directly—with zero C, zero Python, zero Node.js, and zero shell wrappers—and verifies a deterministic 3-stage native ARM64 self-hosted bootstrap fixed point (SHA-256 identical).

- **Foundational kernel root:** `nc/ftn/FTN.n` (Stages 0–7, including `01_logic_topos_forcing.n` through `04_n_theory_ceiling.n`) verifies at **302 proved, 30 CAD tear/saddle/Lob probes verified, 0 unexpected failures**, with byte-for-byte standalone `prelude` zero-axiom Lean 4 parity in `nc/lean_out/FTN.lean`.
- **Two cooperating proof engines:**
  1. `space` — exact symbolic `PolyHQ` algebra (`03_poly_hq.n`) plus exact rational `LDLT` Sum-of-Squares and CAD boundary witness engine (`04_sos_cad_kernel.n`).
  2. `theory` — zero-axiom bidirectional predicative Martin-Löf Type Theory kernel (`06_mltt_kernel.n`) with cumulative universes `U(0) : U(1) : U(2) : ...`, universe polymorphism, mandatory structural termination, and Löb/Girard paradox probes.
- **Native chalkboard & Universal IO:** `nc_core` directly checks N1 chalkboard files (`category Name @ U₀`, Unicode math, quarantined `obs`/`matches`, and graded-effect Universal IO) and compiles Universal IO modules to native binaries.

---

## 2. Mathematical Philosophy of FTN (`nc/ftn/FTN.n`, Stages 0–7)

Five interlocking mathematical structures govern everything built above FTN:

### 2.1 The Two-Sided 4D Hurwitz-Quaternion Continuum Pinch (`16D -> 8D -> 4D <- 2D`)
In `FTN_Polarized_Continuum_Pinch` and `FTN_RecursiveCompass_Chain` (Stage 0), FTN proves symbolically why 4D Hurwitz quaternions (`HQ`) are the unique algebraic arena that supports both norm-preserving factorization and chiral ordering:
- **From below (`2D -> 4D`):** Complex numbers `C` are commutative, so 3-step chiral trace collapses (`pinch_2d_chiral_dead`: `re((z1 * z2) * z3) == re((z2 * z1) * z3)`).
- **From above (`8D -> 4D`):** 8D Cayley-Dickson Octonions (`HQ × HQ`) lose associativity (`pinch_8d_assoc_explode`: `norm_sq(ocL) + norm_sq(ocR) == 4 * norm_sq(r8)`, `probe_tear pinch_8d_assoc_nonzero`).
- **From further above (`16D -> 4D`):** 16D Sedenions (`HQ⁴`) lose norm multiplicativity (`pinch_16d_norm_explode`: `sed_norm_diff(...) == -4`).
- **At 4D (`HQ`):** Both associativity (`prime_comp_associative`) and Euler 4-square norm multiplicativity (`prime_norm_multiplicative`: `norm_sq(a * b) == norm_sq(a) * norm_sq(b)`) hold identically; 2-step trace and compass remain symmetric (`two_step_trace_symmetric`, `two_step_compass_symmetric`), while 3-step composition wakes up chiral order (`probe_tear three_step_chiral_order_alive`, `ascending_worm_beats_swapped_compass_by_16` on Hurwitz primes `[P3, P5, P7]` of norm product `105`).
- **Metric Rigidity (`FTN_Continuous_Rigidity`, Stage 0):** Any positive-definite 4D diagonal metric `N_g(q) = g0*w^2 + g1*x^2 + g2*y^2 + g3*z^2` preserving norm multiplicativity on `1, i, j, k` has zero deformation parameters (`g0 = g1 = g2 = g3 = 1`), and the continuous compass constant `mu_0 = 4/3` locks the `K4` `1+3` mitosis threshold `beta* = 9/4` (`(9/4) * (4/3) == 3`).

### 2.2 The Continuous 4D Lyapunov Trichotomy
Under the 4D quaternionic flow `dq/dt = -gamma * q + omega * q` (with `omega : PureHQ`, `gamma : R_nonneg`), pure-quaternion rotation is strictly orthogonal to `q` (`su2_unitary_boundary_zero`: `dot_rot == 0`), yielding the exact split (`lyapunov_4d_exact_split`):
- `dV/dt = -2 * gamma * norm_sq(q)`

This partitions continuous dynamics into three sharp regions:
1. **`dV/dt < 0` (Constructible / Forward Sink):** Forward flow contracts (`lyapunov_forward_contracts_sos`: `-dV_fwd >= 0`).
2. **`dV/dt = 0` (Unitary Boundary):** Pure `SU(2)` precession (`dot_rot == 0`), alongside the nonlinear Hopf limit-cycle potential (`hopf_cycle_potential_contracts_sos`: `4 * r^2 * (r^2 - mu)^2 >= 0`).
3. **`dV/dt > 0` (Refutable / Reverse Explosion):** Reverse flow explodes (`lyapunov_reverse_explodes_sos`, `probe_saddle lyapunov_reverse_fails_contraction`), alongside hyperbolic saddle boundaries (`probe_saddle hyperbolic_saddle_not_contract`, `hyperbolic_saddle_not_explode`).

### 2.3 Polarized Chu Duality (`Pos <-> Neg`, Exact Involution)
In `FTN_Synthesis` (Stage 4) and generalized across all universes in `FTN_NTheory_Ceiling` (Stage 6, `NAlg.{u} : U(u + 1)`), every mathematical object or proposition is a polarized pair `(Pos, Neg, clash : Pos -> Neg -> Empty)`:
- **`Pos`** holds constructive witnesses; **`Neg`** holds refutation witnesses; **`clash`** certifies they can never coexist.
- **Morphism adjunction (`CMor` / `NHom.{u}`):** A morphism `X -> Y` pairs a forward witness map `f : Pos(X) -> Pos(Y)` with a contravariant refutation map `b : Neg(Y) -> Neg(X)` preserving `clash`. Forward proofs travel along `X -> Y`; counterexamples travel backward from `Y` to `X`.
- **Exact duality involution:** Polarity reversal (`cperp` in Stage 4, `NDual.{u}` in Stage 6) swaps `Pos` and `Neg` with definitional involution on carriers (`chu_perp_involution`, `NDual_involution.{u}`).
- **Constructive completeness without classical LEM:** Both `no_third_witness : Not(Pair(Not(P), Not(Not(P))))` and `polarized_dn_completeness : Not(Not(Sum(P, Not(P))))` hold constructively with zero axioms.

### 2.4 Predicative Cumulative Universes (`U(0) : U(1) : U(2) : ...`)
N1 enforces strict predicative stratification (`U(0) : U(1) : U(2) : U(3) : U(4)` across Stages 1–3, `RussianDollStack_U4 : U(5)` in Stage 4, and universe-polymorphic `NAlg.{u} : U(u + 1)` in Stage 6). Self-typing (`U(k) : U(k)`) is rejected at compile time (`probe_paradox girard_flat_u4_blocked`, `N_girard_all_u.{u}`). In N1 chalkboards, pure mathematics stays at the lowest universe `@ U₀`; annotating a pure `U₀` module as `@ U₆` is rejected as universe inflation.

### 2.5 Strict Löb Arrow-of-Time Reflection Barrier (`s < t`) & `FTN-GUARD`
Every `space` and `theory` carries an integer stage (`stage t`), and `reflect` enforces a strict temporal ordering `s < t`:
- A stage-`t` block may reflect declarations only from strictly lower stages `s < t`; self-reflection (`s == t`) and backward reflection (`s > t`) are blocked as Löb paradoxes (`probe_lob lob_stage4_self_blocked`, `ftn_ceiling_lob_blocked`).
- For every post-FTN module (`nc/src/05_driver.n`), `FTN-GUARD` guarantees structural continuity with the foundation:
  1. Stage strictly exceeds FTN Stage 4 (`stage >= 5`).
  2. Every post-FTN `space` or `theory` reflects at least one verified claim from FTN (or an FTN-grounded lower stage)—detached algebra is rejected.
  3. Every post-FTN `theory` consumes at least one grounded witness in a theorem—dead-code `reflect` is rejected.
  4. `FTN_Synthesis.ftn_theorem` is verified as the kernel root.
  5. Post-FTN `space` blocks remain inside FTN's 4D `HQ` / `PureHQ` closure (Section 4).

### 2.6 FTN Stage Map (Stages 0–7)
| Stage | File | Modules & Core Results |
|---|---|---|
| **0** | `nc/ftn/01_logic_topos_forcing.n` | `FTN_Logic_And_Boundary` (`cantor_no_surjection`, Lawvere fixed-point boundary) |
| **0** | `nc/ftn/02_omega_woodin_continuum.n` | `FTN_Omega_Maximality` (`Not`, `Iff`, `sym`, `trans`, `cong`, `subst`, `add`, `pred`, `nat_zero_ne_succ`, `nat_succ_inj`, `add_comm`, `add_assoc`, `nat_eq_dec`, `omega_maximality`), `FTN_Woodin_Continuum_CH` (Cohen forcing, `kripke_ch_undecidable_at_every_stage`, `cohen_support_escape_obstruction`, `cantor_bendixson_perfect_tree_uncountable`) |
| **0** | `nc/ftn/03_continuum_spine_and_universes.n` | `FTN_ArrowOfTime` (`erasure_comp_additive`), `FTN_Hurwitz_4D_Spine` (`a4_shell_commutes`), `FTN_Bochner_2Cell_Lichnerowicz` (`k4_bochner_gap_exact_four`), `FTN_Async_T7_T5_Fusion` (`k4_t7_t5_fuses_at_five`), `FTN_RVW_163_ContinuumTower` (`rvw_tower_mitosis_prime_beta6`) |
| **0** | `nc/ftn/FTN.n` | `FTN_RecursiveCompass_Chain`, `FTN_Polarized_Continuum_Pinch`, `FTN_Continuous_Rigidity` |
| **1** | `nc/ftn/01_logic_topos_forcing.n`, `03_...` | `FTN_Topos_NNO_Yoneda` (`yoneda_full_faithful`, `lambek_nat_iso`), `FTN_Syntactic_Forcing` (`root_forcing_independent`, `split_poset_embeds_via_yoneda`), `FTN_Universe_Tower` (`stage1_unified_record`) |
| **2–3** | `nc/ftn/03_continuum_spine_and_universes.n` | `FTN_Universe_Stage2` (`stage2_unified_record`), `FTN_Universe_Stage3` (`stage3_unified_record`) |
| **4** | `nc/ftn/FTN.n` | `FTN_Synthesis` (`Chu`, `cperp`, `CMor`, `chu_perp_involution`, `no_third_witness`, `polarized_dn_completeness`, `explosion_initial_rigid`, `IsNNO`, `nno_unique_up_to_unique_iso`, `ftn_theorem`) |
| **5** | `nc/ftn/04_n_theory_ceiling.n` | `FTN_HQ_Ceiling_Spine` (`hq_24cell_unit`, `hq_24cell_integral`, `hq_euclid_1plus3_split`, `hq_minkowski_disc_bridge`, `hq_curv_eq_disc`, `hq_s3_ijk_exact`, `hq_s4_amitsur_levitzki`, `hq_laver_self_dist`, `hq_hopf_s1_fiber`, `hq_lyap_contraction_sos`) |
| **6** | `nc/ftn/04_n_theory_ceiling.n` | `FTN_NTheory_Ceiling` (`NAlg.{u}`, `NHom.{u}`, `NTop`, `NBot`, `NDual.{u}`, `NTensor.{u}`, `NPlus.{u}`, `NLift.{u}`, `NId.{u}`, `NComp.{u}`, `NComp_assoc.{u}`, `NDualHom.{u}`, `NLiftHom.{u}`, `NLift_commutes_dual.{u}`, `NBuild.{u}`, `NKill.{u}`, `unrefutable_u0_proves_pi01`, `N_generators_irreducible`, `N2`/`NOmega`/`NCont`/`NUniv.{u}`, `ftn_ceiling_stage6_core`) |
| **7** | `nc/ftn/04_n_theory_ceiling.n` | `FTN_Ceiling_Synthesis` (`ftn_ceiling_consistent`, `ftn_ceiling_explosion`, `ftn_ceiling_theorem`, polymorphic Girard & Stage-7 Löb guards) |

---

## 3. Canonical `𝒩`-Theory (`nc/nt/NTheory.n` & `nc/nt/NTheory_Closure.n`)

`𝒩`-Theory unifies FTN's 4D Hurwitz-quaternion geometry with a minimal, all-universe polarized algebra in a single canonical import (`use "nc/nt/NTheory.n"`, built on `nc/ftn/FTN.n` and `nc/lib/n_theory.n`):

### 3.1 The 4D `HQ` Geometric Core (`𝒩_Geometry_Foundation`, Stage 5)
Using `nc/lib/n_theory.n` (which defines the `1+3` `SO(3)` quadratic basis `𝒩_time`, `𝒩_space`, `𝒩_ds2`, `compass_disc`, `lyap_unit`/`lyap_fwd`/`lyap_rev`, `s3_alt`/`s4_alt`, and the Eisenstein subring `Z[omega_hq]` via `omega_hq`, `pi7_chiral`, `pi7_bar`), `𝒩_Geometry_Foundation` certifies:
- **`1+3` Euclidean / Minkowski / Compass split:** `norm_sq(q) == 𝒩_time(q) + 𝒩_space(q)`, `𝒩_ds2(q) == norm_sq(q) - (1/2) * compass_disc(q)`, `compass_disc(q) == 4 * 𝒩_space(q) >= 0`.
- **Near's Master Identity (`𝒩_nears_master_identity`):**
  `norm_sq(P + Q) * norm_sq(P - Q) == (norm_sq(P) - norm_sq(Q))^2 + compass_disc(P * conj(Q))`
- **Quadruple Collision (`𝒩_quadruple_collision`):** On pure quaternions `u, w : PureHQ`, the compass discriminant equals the squared commutator norm: `compass_disc(u * w) == norm_sq(u * w - w * u)`.
- **Laver/Hopf Spin Self-Distributivity & Amitsur-Levitzki Refolding Ceiling:**
  `spin_act(spin_act(a, b), spin_act(a, c)) == norm_sq(a)^2 * spin_act(a, spin_act(b, c))`, while arity-3 alternation `s3_alt` is alive (`re(hq_s3_alt(i, j, k)) == -6`) and arity-4 alternation refolds identically to zero (`s4_alt(a, b, c, d) == quat(0, 0, 0, 0)`).
- **Hurwitz Prime Atoms & Polarized Lyapunov Mirror:** `norm_sq((P3 * P5) * P7) == 105`, `lyap_unit(q, om) == 0`, `lyap_fwd(q, om) + lyap_rev(q, om) == 0`, and `-lyap_fwd(q, om) >= 0`.

### 3.2 The 5 Irreducible Generators (`𝒩_Theory_Foundation`, Stage 6)
Across every universe `u`, an `𝒩`-object `X : 𝒩.{u} : U(u + 1)` is a polarized triple `(𝒩⁺.{u}(X), 𝒩⁻.{u}(X), 𝒩⚡.{u}(X))` with adjoint morphisms `𝒩→.{u}(X, Y)`. The entire algebra is generated by **five irreducible primitives** `{𝒩⊤, 𝒩⊥, 𝒩⊗, 𝒩∘, 𝒩↑}`:
1. **`𝒩⊤.{u}` (Truth / Unit):** `Pos = Unit`, `Neg = Empty`.
2. **`𝒩⊥.{u}` (Polarity Duality):** Swaps `Pos` and `Neg` with exact involution.
3. **`𝒩⊗.{u}` (Polarized Tensor):** `Pos = Pair(𝒩⁺(X), 𝒩⁺(Y))`, `Neg = Sum(𝒩⁻(X), 𝒩⁻(Y))`.
4. **`𝒩∘.{u}` (Adjoint Composition):** Composes morphisms forward on `Pos` and backward on `Neg`.
5. **`𝒩↑.{u}` (Universe Elevator)** lifts `𝒩.{u} -> 𝒩.{u + 1}` and commutes strictly with duality. The equality `↑(X⊥) = (↑X)⊥` holds by reflexivity (`𝒩↑_strict_commutation.{u}`).

From these five generators, everything else is derived:
- **Annihilation (`𝒩₀ = 𝒩⊥(𝒩⊤)`)** and **Polarized Sum (`𝒩⊕(X, Y) = 𝒩⊥(𝒩⊗(𝒩⊥(X), 𝒩⊥(Y)))`)**.
- **Dual Transport Engines:** `𝒩Build.{u}` transports double-negation-stable positive witnesses forward (`X -> Y`); `𝒩Kill.{u}` transports refutation obstructions backward (`Y -> X`).
- **Forced `𝒩`-Numbers, `𝒩`-Primes & Transfinite Cardinals:** Finite `ℕ_𝒩`, `𝒩_2`, `𝒩_3`, multiplicative prime witness `𝒩_6 = 𝒩_2 ⊗ 𝒩_3` (`𝒩_prime_factor_2x3`), countable `𝒩_ω` (`Nat`), continuum `𝒩_𝔠` (`Nat -> Bool`), and universe-primes `𝒩_U.{u} : 𝒩.{u + 1}` (carrying `U(u)`).

### 3.3 Foundation Closure vs. Inexhaustible Openness (`nc/nt/NTheory_Closure.n` & `nc/nt/FTN_v2_Scaffold.n`)
`𝒩_Foundation_Closure_Cert` (Stage 7) and the unified staging scaffold `nc/nt/FTN_v2_Scaffold.n` (`FTN_V2_HQ_Spine`, `FTN_V2_NTheory_Core`, `FTN_V2_Synthesis`, which directly parallels Paper 1's `04_n_theory_ceiling.n`) prove the exact sense in which the foundation is **closed as a rulebook** yet **open as mathematics**:
- **All-Universe Consistency (`1 != 0`):** `𝒩_consistent_truth_ne_annihilation.{u} : Not.{u}(𝒩→.{u}(𝒩⊤.{u}, 𝒩₀.{u}))` — Truth never reduces to Annihilation at any universe `u`.
- **Initiality / Explosion (`0 -> 1`):** `𝒩_explosion_0_to_1.{u} : 𝒩→.{u}(𝒩₀.{u}, 𝒩⊤.{u})`.
- **Internal Hom Closure (`𝒩⊸.{u}`):** `𝒩.{u}` contains its own polarized function spaces (`Pos = 𝒩→(X, Y)`, `Neg = Pair(𝒩⁺(X), 𝒩⁻(Y))`).
- **Markov-Free `Pi^0_1` Decision and Level-0 Generator Separation.** In `FTN_NTheory_Ceiling` and `FTN_V2_NTheory_Core`, `unrefutable_u0_proves_pi01` proves that if a decidable `Nat -> Bool` predicate has no counterexample, it holds for all `n : Nat`. The level-0 generator certificate (`N_generators_irreducible` / `𝒩_generators_irreducible`) refutes the claims that both carriers of `⊤` are empty, that `⊥` is purely positive, and that both carriers of `⊤ ⊕ ⊤` are subsingletons.
- **Inexhaustible Openness:** Every universe `u` mints a strictly higher universe-prime `𝒩_U.{u} : 𝒩.{u + 1}` that cannot collapse into `U(u)` (`probe_paradox 𝒩_U_cannot_drop.{u}`), and self-reflection at Stage 7 stays blocked (`probe_lob`).

---

## 4. 4D `HQ` Closure: Native `R` and `C` Embedding

Because FTN proves that 4D `HQ` is the minimal arena where norm multiplicativity, associativity, and chiral dynamics coexist, `nc`'s `FTN-GUARD` enforces **4D `HQ` closure** on every post-FTN `space` block (`stage >= 5`):
- Declare variables as `HQ` or `PureHQ` (`var a : HQ; var om : PureHQ`). Bare `R`, `R_nonneg`, or `C` variables in post-FTN `space` blocks are rejected by `FTN-GUARD`.
- **Real slice (`R`) inside `HQ`:** Project a single real coordinate via `let x = re(q)` or a nonnegative scalar via `let s = re(q)^2` (or `norm_sq(q)`), and a strictly positive denominator via `let c = 1 + re(q)^2`.
- **Complex slice (`C`) inside `HQ`:** Embed complex numbers directly in `HQ` rather than defining a parallel `Complex` record in `theory`:
  - `let one = quat(1, 0, 0, 0)` and `let im = quat(0, 1, 0, 0)`
  - `let z = x * one + y * im` (or `quat(re(a), re(b), 0, 0)`)
  - Real part `re(z)`, imaginary part `qx(z)`, conjugate `conj(z)`, squared modulus `norm_sq(z) == x^2 + y^2`
  - Exact imaginary law `im * im == (-1) * one` (`GRH_HQ_Floor.hq_i_sq_neg_one`) and exact multiplicativity `norm_sq(a * b) == norm_sq(a) * norm_sq(b)` (`N_LFunction_HQ.hq_norm_multiplicative`).

Prove real, complex, and quaternionic identities and inequalities symbolically in `space` over `HQ`, then `reflect` those verified certificates into `theory` for inductive and structural reasoning.

---

## 5. How to Think and Prove in N1 (`space` + `theory`)

N1 separates continuous/algebraic verification from discrete/inductive logic so each engine does what it is exact at:

| Layer | Engine | Ideal Workload | Certificates & Boundary Probes |
|---|---|---|---|
| **`space`** | Symbolic `PolyHQ` + Groebner ideal reduction + exact rational `LDLT` SOS + CAD witnesses | Polynomial identities, ideal reductions under `where` equations, SOS inequalities (`>= 0`), 4D `HQ`/`C`/`R` algebra, Euler factors, Cauchy-Schwarz, Lyapunov flows, non-commutativity and sign-change probes. | `CertRefl` (exact polynomial equality), `CertIdeal` (modulo `where` ideal), `CertSOS` / `CertArtinSOS` (exact rational sum-of-squares), `probe_tear` (certifies `A == B` fails), `probe_saddle` (certifies `P >= 0` changes sign). |
| **`theory`** | Zero-axiom predicative MLTT with mandatory structural termination | Inductive proofs over `Nat`/`Bool`/`Sum`, finite sums & products (`partial_sum`, `partial_prod`, `n_sum`, `q_sum`), `ZInt`/`Rat` arithmetic, divisibility/primality, Cauchy convergence, polarized `NAlg`/`𝒩` bridges, universal `Pi`/`forall` theorems, and combining reflected `space` witnesses. | Type-checked terms via `nat_ind`, `bool_ind`, `sum_ind`, `eq_ind`, `empty_elim`; strict `s < t` reflection via `reflect` + `cad_prop`/`cad_wit` (or `@Space.claim`/`auto`); `unconditional theorem` gate. |

### The N1 Proof Design Loop
1. **Locate the right stage and existing foundation:** Check whether your result belongs above `nc/ftn/FTN.n` (Stages 0–7), `nc/nt/NTheory.n` (Stages 5–6), or an existing `nc/lib/` layer (Stages 8–51), and `use` + `reflect` from it so you build on verified ground.
2. **Split continuous algebra from discrete induction:** Put polynomial identities, norm/discriminant splits, and SOS inequalities into a `space` block over `HQ`/`PureHQ`; reflect them into a higher-stage `theory` block that handles induction, quantifiers, and polarized bridges.
3. **Probe boundaries early:** Use `probe_tear` and `probe_saddle` (or `? <stmt>` on the chalkboard) to discover exact failure surfaces before trying to force an invalid claim.
4. **Verify honesty and generality:** Declare main theorems with `unconditional theorem` (when using the ergonomic frontend) and prefer universally quantified `Pi`/`forall` statements over finite numerical spot-checks.

---

## 6. Proof Honesty & Generality

- **`unconditional theorem` vs `lemma`:** Use `unconditional theorem` for main results—`nc` hard-gates it with `[FAIL | COND-BLK]` if any outer parameter is an uninstantiated hypothesis, abstract `U(k)` type, or hypothesis-bearing `record`. Use `lemma` for helper implications that legitimately take hypotheses (e.g., transitivity `n_le_trans(a, b, c : Nat, hab : NLe(a, b), hbc : NLe(b, c)) : NLe(a, c)`). Keep every conditional theorem explicitly labeled as conditional rather than presenting it as an unconditional proof.
- **Universal theorems over finite-case numerology:** Concrete evaluations (like `q_half_plus_half_eq_one` or `s3_id_euler_at_half`) are useful sanity checks and base cases, not substitutes for general theorems. Aim for universally quantified `Pi(n : Nat) => ...` / `forall(a, b : Rat). ...` proofs in `theory` and symbolic `var q : HQ` claims in `space`.
- **Honest boundaries:** When a statement fails past a mathematical threshold (such as `1 - u^2 >= 0` failing for `|u| > 1`), certify the boundary explicitly via `probe_saddle`, `probe_tear`, or a clearly stated conditional `lemma`.

---

## 7. Verified Standard Library & Reuse Map

Import (`use`) and `reflect` from existing verified modules before writing fresh definitions of basic arithmetic, primes, series, or quaternion operators.

### 7.1 Core Foundation & `𝒩`-Theory (Committed on `main`)
| File | Stage(s) | Module(s) | Key Reusable Definitions & Proved Theorems |
|---|---|---|---|
| `nc/ftn/02_omega_woodin_continuum.n` | 0 | `FTN_Omega_Maximality` | `Not`, `Iff`, `sym`, `trans`, `cong`, `subst`, `bnot`, `btrue_ne_bfalse`, `add`, `pred`, `IsZero`, `nat_zero_ne_succ`, `nat_succ_ne_zero`, `nat_succ_inj`, `add_zero`, `add_succ`, `add_comm`, `add_assoc`, `nat_eq_dec`, `omega_maximality` |
| `nc/ftn/FTN.n` | 0, 4 | `FTN_RecursiveCompass_Chain`, `FTN_Polarized_Continuum_Pinch`, `FTN_Continuous_Rigidity`, `FTN_Synthesis` | `prime_norm_multiplicative`, `prime_comp_associative`, `two_step_trace_symmetric`, `ascending_worm_beats_swapped_compass_by_16`, `lyapunov_4d_exact_split`, `Chu`, `cperp`, `CMor`, `chu_perp_involution`, `no_third_witness`, `polarized_dn_completeness`, `IsNNO`, `nno_unique_up_to_unique_iso`, `ftn_theorem` |
| `nc/ftn/04_n_theory_ceiling.n` | 5, 6, 7 | `FTN_HQ_Ceiling_Spine`, `FTN_NTheory_Ceiling`, `FTN_Ceiling_Synthesis` | `hq_time`, `hq_space`, `hq_ds2`, `hq_compass_disc`, `hq_spin_act`, `hq_s3_alt`, `hq_s4_alt`, `hq_s4_amitsur_levitzki`, `hq_laver_self_dist`, `hq_hopf_s1_fiber`, `NAlg.{u}`, `NHom.{u}`, `NTop`, `NBot`, `NDual.{u}`, `NTensor.{u}`, `NPlus.{u}`, `NLift.{u}`, `NId.{u}`, `NComp.{u}`, `NDual_involution.{u}`, `NBuild.{u}`, `NKill.{u}`, `unrefutable_u0_proves_pi01`, `ftn_ceiling_theorem` |
| `nc/lib/stdlib.n` | top-level `def` | *(macro defs)* | `dot3`, `dot4`, `spin_act`, `cayley_rot`, `compass_gap`, `wilson_action`, `precession_dt`, `lyapunov_dV`, Hurwitz primes `P3`, `P5`, `P7`, 24-cell unit `h1`, `born_prob`, `born_refl`, `sorkin_I3`, `quartic_sorkin_num`, `g2_nno_num`, `hom_exchange_p11`, `hom_visibility`, `em_energy`, `em_I1`, `em_I2`, `bihq_*`, `mitosis_bridge`, `k4_dirichlet` |
| `nc/lib/categories.n` | top-level `def` | *(macro defs)* | `cheb2`, `cheb3`, `cheb5`, `cheb7`; 8D Octonions (`oct_mul_l/r`, `oct_norm_sq`, `oct_assoc_l/r`, `oct_moufang_l/r`); 16D Sedenions (`sed_mul_0..3`, `sed_norm_diff`); `M_2(R)` (`m2_mul`, `m2_tr`, `m2_adj`, `m2_det`, `m2_o2_shell`); `prod_mul_l/r`; `dual_mul_0/1`; `alt2`, `alt3`, `alt4`; `grp_comm`, `hall_witt` |
| `nc/lib/n_theory.n` | top-level `def` | *(macro defs)* | `lyap_unit`, `lyap_fwd`, `lyap_rev`, `𝒩_time`, `𝒩_space`, `𝒩_ds2`, `hyp_saddle`, `compass_disc`, `s3_alt`, `s4_alt`, Eisenstein subring `omega_hq`, `pi7_chiral`, `pi7_bar` |
| `nc/nt/NTheory.n`, `NTheory_Closure.n`, `FTN_v2_Scaffold.n` | 5, 6, 7 | `𝒩_Geometry_Foundation`, `𝒩_Theory_Foundation`, `𝒩_Foundation_Closure_Cert`, `FTN_V2_*` | `𝒩_nears_master_identity`, `𝒩_quadruple_collision`, `𝒩_laver_self_distributive`, `𝒩_amitsur_levitzki_s4_zero`, `{𝒩⊤, 𝒩⊥, 𝒩⊗, 𝒩∘, 𝒩↑}`, `𝒩₀`, `𝒩⊕`, `𝒩⊸`, `𝒩Build`, `𝒩Kill`, `ℕ_𝒩`/`𝒩_2`/`𝒩_3`/`𝒩_6`/`𝒩_ω`/`𝒩_𝔠`/`𝒩_U.{u}`, `𝒩_Foundation_Theorem`, `𝒩_consistent_truth_ne_annihilation.{u}`, `𝒩_Foundation_Done_Cert.{u}` |

### 7.2 Extended Analysis, Number Theory & GRH Library Stack (when present in workspace `nc/lib/`)
| File | Stage(s) | Module(s) | Key Reusable Definitions & Proved Theorems |
|---|---|---|---|
| `nc/lib/analysis.n` | 8 | `N_Constructive_Analysis` | `add`, `LeNat`, `le_refl`, `add_assoc_an`, `le_trans`, `IsCauchy`, `CauchySeq`, `cauchy_modulus_witness`, `partial_sum`, `ConvergentSeries`, `series_comparison_test`, `limit_nonneg_from_partial_sums`, `NAlg0`, `NSeriesObj`, `analysis_grounded_on_ftn` |
| `nc/lib/number_theory.n` | 9 | `N_Number_Theory` | `one_nat`, `two_nat`, `three_nat`, `add_nt`, `mul`, `add_zero_r`, `add_succ_r`, `add_assoc_nt`, `mul_one_l`, `mul_one_r`, `mul_dist_l`, `mul_assoc`, `Divides`, `div_refl`, `div_one`, `div_zero`, `div_trans`, `LeNat_nt`, `GtOne`, `IsPrime`, `partial_prod`, `finite_euler_product_nonvanishing`, `partial_sum_nt`, `DirichletSeries`, `dirichlet_majorant_convergence`, `NEulerObj`, `number_theory_grounded_on_ftn` |
| `nc/lib/l_functions.n` | 9, 10 | `N_LFunction_HQ` (9), `N_GRH_And_NonCM_Foundation` (10) | `hq_norm_multiplicative`, `hq_euler_factor_eq_poly`, `hq_euler_factor_eq_norm_sq`, Non-CM `S_3` Euler positivity (`s3_3cyc_euler_ge_three_quarters_sos`, `s3_id_euler_sos`, `s3_2cyc_sign_change_past_unit`), `GRH_LFunction_Data`, `grh_all_finite_euler_products_nonvanishing`, `grh_to_nalg`, `grh_uniform_cone_limit_nonvanishing`, `noncm_s3_euler_grounded` |
| `nc/lib/grh/01_hq_rat_floor.n` | 10, 11 | `GRH_HQ_Floor` (10), `GRH_Rat_Floor` (11) | Native `HQ` complex slice (`hq_i_sq_neg_one`, `hq_c_cauchy_schwarz_sos`, `strip_mirror_*`, `hdvp_341_sos`); `n_add_comm`, `n_add_left_comm`, `n_mul_zero_r`, `n_mul_succ_r`, `n_mul_comm`, `n_le_refl`, `n_le_trans`; `ZInt` (`z_add`, `z_sub`, `z_mul`, `ZEq`, `ZLe`, `ZLt`); `Rat` (`q_add`, `q_sub`, `q_mul`, `q_sum`, `den_pred_mul`, `QEq`, `QLe`, `QLt`) |
| `nc/lib/grh/02`–`21` | 12–51 | `GRH_*` modular stack | Prime sums (`02`), star-wallet & ABC core (`03`–`04`), Behrend scales & fit twists (`05`–`06`, `14`–`15`), Dirichlet characters & Gauss laws (`08`, `11`), von Mangoldt sums (`09`), finite Euler & determinants (`10`), prime error brackets (`12`, `20`), automorphic lattice core (`13`), universally quantified `Nat` finite sums `n_sum`/`n_sum_const`/`n_sum_add` (`16_general_nat_ring_and_sums.n`, stages 40–41), general `ZInt`/`Rat` ring & order laws (`19_general_rat_ring_and_order.n`, stages 46–47), and discrete Landau contradiction core (`21_discrete_landau_contradiction_core.n`, stages 50–51). |

---

## 8. Practical Authoring Patterns & Architecture Essentials

1. **Keep `CertSOS` polynomials compact (degree `<= 4`) and minimize scalar coordinates:**
   - The symbolic `LDLT` SOS kernel solves fastest on degree `<= 4` polynomials over a small number of scalar coordinates.
   - Extract real scalars from `HQ` via `let x = re(qa)` (1 active coordinate instead of 4), encode nonnegativity via `let s = re(qs)^2`, and encode positive denominators via `let c = 1 + re(qc)^2` (as in `GRH_RatOrder_HQ` in `nc/lib/grh/19_general_rat_ring_and_order.n`).
2. **Certify negative results with `probe_tear` and `probe_saddle`:**
   - `probe_tear name : A == B` certifies that `A == B` is **not** an identity (e.g., `a * b == b * a`).
   - `probe_saddle name : P >= 0` certifies that `P >= 0` changes sign (e.g., `1 - u^2 >= 0` for unconstrained `u`).
3. **Write terminating recursion via structural eliminators:**
   - `theory` enforces mandatory structural termination. Write recursive definitions and inductive proofs with `nat_ind`, `bool_ind`, `sum_ind`, `eq_ind`, and `empty_elim` (for example, `nat_ind(motive, n, base, lam(k, ih) => ...)`).
4. **Annotate expected `Sig` / `Pair` types for `dpair` / tuples:**
   - Constructing `dpair(a, b)` (or `(a, b)` in ergonomic syntax) requires an expected `Sig` or `Pair` type so the bidirectional checker knows the dependent motive. Always annotate the return type on `thm`, `unconditional theorem`, `lemma`, and `let`/`def` bindings returning pairs.
5. **Distinguish setoid equality (`ZEq`, `QEq`) from propositional `Eq`:**
   - `ZInt` encodes integers as Grothendieck differences `pos - neg`, and `Rat` encodes rationals as `num / (den_pred + 1)` (structurally ruling out zero denominators). Because `(1, 0)` and `(2, 1)` represent the same integer `1`, use cross-multiplied setoid equality `ZEq` and `QEq` rather than raw structural `Eq`.
6. **Keep empirical `obs` quarantined from pure mathematics:**
   - Observations (`obs P5_NORM = 5 ± 0`, `obs MAX_ZERO_GAP <= 0`, or zero-keyword `P5_NORM := 5 ± 0`) exist solely to test algebraic predictions on the RHS of `matches` (`≈`) or `refute ... matches` (`≉`). Keeping `obs` out of `math`, `law`, `prove`, `claim`, `let`, and `fn` bodies guarantees that empirical constants can never leak into a proof.
7. **Universal IO graded effects & crash-safe Disk typestate:**
   - Pure functions carry `@ U₀` and are statically guaranteed free of `Ram`, `Disk`, `Sys`, `In`, `Out`, and `Clock` effects.
   - IO functions explicitly declare their effect set (e.g., `fn main() [Ram, Disk, Sys] -> u64`).
   - Disk operations track crash-safety typestate: `disk.write(...)` transitions Disk `Clean -> Dirty`; `disk.fsync()` restores `Dirty -> Clean`; `disk.commit(...)` requires Disk to be `Clean` at compile time, guaranteeing power-loss recoverability.
8. **Lean 4 export (`!lean` / `export_lean`) is opt-in:**
   - Ordinary `n1` `check` already executes the full self-hosted `nc` symbolic prover, MLTT type checker, and guards. Run `!lean` / `export_lean` only when the user explicitly requests Lean 4 export or verification.
