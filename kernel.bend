import Base
import ./categories/rationals.bend as B
import ./categories/polynomials.bend as R
import ./categories/inequalities.bend as I
import ./categories/naturals.bend as N
import ./categories/primes.bend as P
import ./categories/entropy.bend as E
import ./categories/equidynamics.bend as EC
import ./categories/wallets.bend as W
import ./categories/gauge.bend as G
import ./categories/time.bend as T
import ./categories/compass.bend as K
import ./categories/shells.bend as S
import ./categories/convolution.bend as Conv
import ./categories/spin_exchange.bend as SE
import ./categories/mitosis.bend as M
import ./categories/omega_logic.bend as O
import ./categories/graphs.bend as Gr
import ./categories/rewrites.bend as RW
import ./categories/spacetime.bend as ST
import ./categories/fusion_window.bend as FW
import ./categories/solids.bend as Sol
import ./categories/curvature_flow.bend as CF
import ./categories/scales.bend as Sc
import ./categories/vectors.bend as Vec
import ./categories/hurwitz.bend as H
import ./categories/cells.bend as Ce
import ./categories/matrices.bend as Mat
import ./categories/spacetime_coupling.bend as STC
import ./categories/rg_fixed_point.bend as RG
import ./categories/curvature_fta.bend as CFTA
import ./categories/omega_completeness.bend as OC
import ./categories/topos_core.bend as Topos
import ./categories/ramanujan.bend as Ram
import ./categories/rotation_maps.bend as RM
import ./categories/bochner_2cell.bend as Boch

# ============================================================================
# Theory of N (`ToN`) — Unified Bend 2 Kernel (`kernel.bend`)
#
# The single kernel entrypoint at the repo root stitching all pure, zero-axiom
# math, physics, and prover islands in `./categories/` (zero sideways imports
# into `n/`):
#   - `categories/rationals.bend`     (`B`)   : exact binary Q, PosQ, HQ
#   - `categories/polynomials.bend`   (`R`)   : reflective polynomial & ideal solver
#   - `categories/inequalities.bend`  (`I`)   : exact Farkas / Positivstellensatz LP
#   - `categories/naturals.bend`      (`N`)   : arithmetic, Bezout, primality, FTA
#   - `categories/primes.bend`        (`P`)   : 4D Hurwitz quaternions, 24-cell
#   - `categories/entropy.bend`       (`E`)   : calculus, KL divergence, erasure, SDPI
#   - `categories/equidynamics.bend`  (`EC`)  : abstract EquiCat, isos, functors
#   - `categories/wallets.bend`       (`W`)   : adelic heights & product formula
#   - `categories/gauge.bend`         (`G`)   : SU(2) spin frames, Hecke T3 & T5
#   - `categories/time.bend`          (`T`)   : dt^2 = 0 precession, Compass of Time
#   - `categories/compass.bend`       (`K`)   : anti-periodic filter, breaker M+i, T7, H_ω
#   - `categories/shells.bend`        (`S`)   : universal 12-term A_4 shells & 4D->1+3
#                                               four-axis symmetry breaking
#   - `categories/convolution.bend`   (`Conv`): 4D non-multiplicativity & A_4 convolution
#   - `categories/spin_exchange.bend` (`SE`)  : signed compass contractions, compassExchCat,
#                                               2-wire bilateral trade, adelic spin places
#   - `categories/mitosis.bend`       (`M`)   : spatial cubic mitosis, T3 <-> K_4 at 9/4,
#                                               universal two-prime fusion (2*beta*g >= 3*V)
#   - `categories/omega_logic.bend`   (`O`)   : lifted CatH_ω, 4D Bloch collapse, heat death
#   - `categories/graphs.bend`        (`Gr`)  : weighted graph mitosis & spatial FTA obstruction
#   - `categories/rewrites.bend`      (`RW`)  : invariant AST, rewrites, anti-vacuity, solver
#   - `categories/spacetime.bend`     (`ST`)  : Dim 1/2/4/8 Category-forces-1+3-Spacetime
#   - `categories/fusion_window.bend` (`FW`)  : universal Goldilocks coupling window &
#                                               non-monotonic over-coupling tearing
#   - `categories/solids.bend`        (`Sol`) : 3D Platonic & Hurwitz solid mitosis phase table,
#                                               Octahedron/Cube/K_4 & coupled K_4 crossover
#   - `categories/curvature_flow.bend`(`CF`)  : augmented Forman-Ricci curvature, Ricci-surgery
#                                               flow & continuous neck-pinching uniqueness
#   - `categories/scales.bend`        (`Sc`)  : multi-scale renormalization towers, Barrier 3
#                                               & universal LadderBridge conjecture interface
#   - `categories/vectors.bend`       (`Vec`) : rational vectors, dot products, Gaussian
#                                               elimination & ortho_vectors_le_dim bound
#   - `categories/hurwitz.bend`       (`H`)   : Wall 1 Hurwitz 1898 Dimension Exclusion Theorem
#                                               (n in {1, 2, 4, 8}) & non-vacuity witnesses
#   - `categories/cells.bend`         (`Ce`)  : weighted 2D cell complexes & three-regime
#                                               Forman 2003 naturality-curvature unification
#   - `categories/matrices.bend`      (`Mat`) : rational matrix algebra, Frobenius inner product,
#                                               skew trace zero & odd A^2 = -I det obstruction
#   - `categories/spacetime_coupling.bend` (`STC`): global clock invariance, async clock-fusion
#                                               trichotomy & topological core continuum towers
#   - `categories/rg_fixed_point.bend` (`RG`) : hierarchical K_4 RG fixed-point tower vs
#                                               additive coupling collapse (Barrier 3 escape)
#   - `categories/curvature_fta.bend` (`CFTA`): universal Ricci-flow termination, confluence,
#                                               iso-invariance & Ollivier-Lichnerowicz-mitosis
#   - `categories/omega_completeness.bend` (`OC`): full first-order Peano ω-soundness,
#                                               ω-completeness, cut-admissibility & H_ω bridge
#   - `categories/topos_core.bend`    (`Topos`): Lawvere ETCS Elementary Topos + NNO +
#                                               zero-erasure EquiCat embedding
#   - `categories/ramanujan.bend`     (`Ram`) : Hurwitz Hecke algebra, quotient descent,
#                                               X^{5,3} LPS Ramanujan & continuum-gap bridge
#   - `categories/rotation_maps.bend` (`RM`)  : RVW rotation maps, cloud Pythagoras,
#                                               walk contraction & spectral-to-Laplacian gap
#   - `categories/bochner_2cell.bend` (`Boch`): exact 2-cell Hodge-Bochner decomposition,
#                                               H_1 = 0 vanishing & K_4 / Q_3 / K_4-prism gaps
#
# ZERO axioms. ZERO `?TODO`. ZERO `@unsafe`. Mandatory termination.
# ============================================================================

def shells_commute_eq.snd(+q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ, +v: B.HQ,
  p: B.PAnd<&2, &2,
    B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
            B.HQ.scale(B.Q.mul(S.compass_eig(q1, p1), S.compass_eig(q2, p2)), v)),
    B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
            S.compass_shell(q2, p2, S.compass_shell(q1, p1, v)))>) ->
  B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
          S.compass_shell(q2, p2, S.compass_shell(q1, p1, v))):
  B.AndIntro{_, h} = p
  h

def shells_commute_eq(+q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ, +v: B.HQ, +hV: B.HQ.is_pure(v)) ->
  B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
          S.compass_shell(q2, p2, S.compass_shell(q1, p1, v))):
  shells_commute_eq.snd(q1, p1, q2, p2, v, S.compass_shells_commute(q1, p1, q2, p2, v, hV))

# ----------------------------------------------------------------------------
# 1. Cross-Island Compass-Category Unification Theorems
# ----------------------------------------------------------------------------

# Unifies `shells` + `convolution`:
# Commuting 12-term A_4 shells, 4D -> 1+3 four-axis cancellation, single-product
# counterexample, and exact A_4 group convolution multiplicativity.
def ton_compass_shells_unified(
  +q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ,
  +v: B.HQ, +hV: B.HQ.is_pure(v)
) ->
  B.PAnd<&2, &0,
    B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
            S.compass_shell(q2, p2, S.compass_shell(q1, p1, v))),
    B.PAnd<&2, &0,
      B.HQ.eq(S.four_axis_shell_sum(q1, p1, v), B.HQ.zero()),
      B.PAnd<&0, &2,
        B.Not(B.Q.eq(S.compass_eig(B.HQ.mul(S.q_prime3(), S.q_prime7()), Conv.p_twenty_one()),
                     B.Q.mul(S.compass_eig(S.q_prime3(), S.p_three()), S.compass_eig(S.q_prime7(), S.p_seven())))),
        B.Q.eq(Conv.a4_conv_eig(q1, p1, q2, p2),
               B.Q.mul(S.compass_eig(q1, p1), S.compass_eig(q2, p2)))>>>:
  B.AndIntro{
    shells_commute_eq(q1, p1, q2, p2, v, hV),
    B.AndIntro{
      S.four_axis_shell_annihilates_pure_spin(q1, p1, v, hV),
      B.AndIntro{
        Conv.single_product_not_multiplicative(),
        Conv.compass_shell_convolution_eq_comp(q1, p1, q2, p2)
      }
    }
  }

# Unifies `naturals` + `shells` + `spin_exchange`:
# Exact signed Bloch action for T3 (-1/3), T5 (-1/15), and T7 (+3/7),
# constructive prime factorization of any positive composite norm `1 + n`, and
# anti-boredom escape in `compassExchCat`.
def ton_compass_exchange_unified(
  ~L: E.LogSystem,
  +n: Nat,
  +d2: Nat,
  +ps: List<&2, Nat>,
  hIn: K.InBag(2n+d2, ps),
  +s: T.SpinState,
  hOrd: B.Q.pos(T.SpinState.r(s))
) ->
  B.PAnd<&2, &0,
    B.PAnd<&2, &2,
      B.HQ.eq(SE.bloch(SE.applyCompassContraction(SE.compassT3(), s)), G.hecke3(SE.bloch(s))),
      B.PAnd<&2, &2,
        B.HQ.eq(SE.bloch(SE.applyCompassContraction(SE.compassT5(), s)), G.hecke5(SE.bloch(s))),
        B.HQ.eq(SE.bloch(SE.applyCompassContraction(SE.compassT7(), s)), K.hecke7(SE.bloch(s)))>>,
    B.PAnd<&2, &0,
      N.PrimeFactorization<1n+n>,
      B.PAnd<&0, &0,
        B.Not(K.Divides(2n+d2, 1n+Nat.mul(K.bag_period(ps), K.bag_period(ps)))),
        B.PEx<&2, &0,
          SE.CompassContraction,
          cc => B.PAnd<&2, &0,
            B.Q.eq(SE.CompassContraction.c(cc), S.compass_eig(K.hurwitz_breaker(K.bag_period(ps)), S.breaker_norm_posq(K.bag_period(ps)))),
            B.Not(
              B.PEx<&2, &1,
                EC.EquiCat.Hom(SE.compassExchCat(~L), EC.Star{}, EC.Star{}),
                g => @x: T.SpinState -> {
                  EC.EquiCat.apply(SE.compassExchCat(~L), EC.Star{}, EC.Star{}, g,
                    EC.EquiCat.apply(SE.compassExchCat(~L), EC.Star{}, EC.Star{}, SE.CMShell{cc}, x)) == x : T.SpinState}>)>>>>>:
  B.AndIntro{
    B.AndIntro{
      SE.compassT3_matches_hecke3(s),
      B.AndIntro{
        SE.compassT5_matches_hecke5(s),
        SE.compassT7_matches_hecke7(s)
      }
    },
    B.AndIntro{
      SE.compass_norm_factorizes(1n+n, B.ExIntro{n, {==}}),
      SE.compass_cat_anti_boredom_new_prime_morph(~L, d2, ps, hIn, s, hOrd)
    }
  }

# Unifies `time` + `shells` + `mitosis` + `graphs`:
# Compass of Time split, T3 <-> K_4 threshold at 9/4, universal two-prime fusion
# boundary `2*beta*g >= 3*V`, uncoupled mitosis splitting, and spatial FTA
# non-confluence on P4 at beta = 3/2.
def ton_compass_space_time_unified(
  +omega: B.HQ, +v: B.HQ, +hOmega: B.HQ.is_pure(omega), +hV: B.HQ.is_pure(v),
  +vA: B.Q, +vB: B.Q, +beta: B.Q, +hvA: B.Q.pos(vA), +hvB: B.Q.pos(vB),
  +V: B.Q, +g: B.Q, hfuse: B.Q.le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))
) ->
  B.PAnd<&2, &2,
    B.HQ.eq(
      B.HQ.mul(omega, v),
      B.HQ.add(B.HQ.scale(B.Q.neg(B.HQ.dot3(omega, v)), B.HQ.one()),
               B.HQ.scale(B.Q.half(), B.HQ.comm(omega, v)))),
    B.PAnd<&2, &2,
      B.Q.eq(B.Q.mul(S.qNineFourths(), S.compass_gap(S.q_prime3(), S.p_three())), B.Q.three()),
      B.PAnd<&2, &2,
        B.Q.lt(M.spatial_mitosis_cost(vA, vB, B.Q.zero(), beta), M.spatial_unified_cost(vA, vB)),
        B.PAnd<&2, &2,
          B.Q.le(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),
          {Gr.mitosis_branch_sizes(4n, Gr.graph_P(4n, Gr.VolDegree{}), B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.two()}) ==
           Con{Con{1n, Con{1n, Con{2n, Nil{}}}}, Con{Con{2n, Con{2n, Nil{}}}, Nil{}}} : List<&2, List<&2, Nat>>}>>>>:
  B.AndIntro{
    T.compass_of_time_split(omega, v, hOmega, hV),
    B.AndIntro{
      M.compass_T3_birth_equals_K4_tetrahedron(),
      B.AndIntro{
        M.uncoupled_tensor_always_composite(vA, vB, beta, hvA, hvB),
        B.AndIntro{
          M.two_prime_fuses_above_boundary(V, g, beta, hfuse),
          Gr.thm_P4_nonconfluent_at_three_halves()
        }
      }
    }
  }

# Unifies `equidynamics` + `spin_exchange` + `compass` + `omega_logic`:
# Cycling (T3, T5, T7) 4D Bloch collapse, global multi-place Adelic Wallet
# heat death, and lifted categorical CatH_ω completeness & soundness.
def ton_compass_omega_unified(
  ~L: E.LogSystem,
  ~Cat: EC.EquiCat,
  ~A: EC.EquiCat.Obj(Cat),
  ~tower: Nat -> EC.EquiCat.Hom(Cat, A, A),
  ~obs: EC.EquiCat.Hom(Cat, A, A) -> Bool,
  hAll: @k: Nat -> {obs(tower(k)) == True{} : Bool},
  +u1: B.HQ, +u2: B.HQ,
  hBloch: @k: Nat -> B.Q.le(B.HQ.norm_sq(B.HQ.sub(u1, u2)), K.shell_prod(~O.t3_t5_t7_rate, k)),
  +ws: List<&2, SE.PlaceSpin>,
  hWallet: @k: Nat -> B.Q.le(B.Q.sq(SE.adelicNegentropy(~L, ws)), K.shell_prod(~O.t3_t5_t7_rate, k))
) ->
  B.PAnd<&2, &0,
    B.HQ.eq(u1, u2),
    B.PAnd<&2, &0,
      SE.AllPlacesHeatDeath(ws),
      K.Holds(1n, O.CatPi1(~Cat, ~A, ~tower, ~obs))>>:
  B.AndIntro{
    O.compass_t3_t5_t7_bloch_collapse(u1, u2, hBloch),
    B.AndIntro{
      O.adelic_omega_wallet_heat_death(~L, ~O.t3_t5_t7_rate, ~O.t3_t5_t7_rate_nonneg, ~O.t3_t5_t7_rate_le_half, ws, hWallet),
      O.cat_h_omega_sound(~Cat, ~A, ~tower, ~obs, O.cat_h_omega_pi1_complete(~Cat, ~A, ~tower, ~obs, hAll))
    }
  }

# Unifies `spacetime` + `fusion_window` + `solids`:
# Dim 1/2/4/8 Category-forces-1+3-Spacetime certificate, universal Goldilocks
# coupling window fusing both bridge and transverse cuts, inevitability of
# over-coupling tearing at `g' = n*beta`, and exact coupled `K_4 ⊗_w K_4`
# V-shaped crossover.
def ton_spacetime_fusion_solids_unified(
  +n: B.Q, +d: B.Q, +g: B.Q, +beta: B.Q,
  +hdn: B.Q.eq(B.Q.add(d, B.Q.one()), n),
  +hn: B.Q.pos(n),
  +hd: B.Q.pos(d),
  +hg: B.Q.pos(g),
  +hlow: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  +hhigh: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(d, g)), B.Q.mul(n, beta))
) ->
  B.PAnd<&0, &2,
    ST.SpacetimeCert,
    B.PAnd<&2, &2,
      B.PAnd<&2, &2,
        B.Q.le(M.spatial_unified_cost(FW.bridge_vA(n, d, g), FW.bridge_vB(n, d, g)),
               M.spatial_mitosis_cost(FW.bridge_vA(n, d, g), FW.bridge_vB(n, d, g), FW.bridge_wCut(n, g), beta)),
        B.Q.le(M.spatial_unified_cost(FW.trans_vA(d, g), FW.trans_vB(d, g)),
               M.spatial_mitosis_cost(FW.trans_vA(d, g), FW.trans_vB(d, g), FW.trans_wCut(d), beta))>,
      B.PAnd<&2, &2,
        B.PAnd<&2, &2,
          B.Q.pos(B.Q.mul(n, beta)),
          B.PAnd<&2, &2,
            B.Q.le(M.spatial_unified_cost(FW.bridge_vA(n, d, B.Q.mul(n, beta)), FW.bridge_vB(n, d, B.Q.mul(n, beta))),
                   M.spatial_mitosis_cost(FW.bridge_vA(n, d, B.Q.mul(n, beta)), FW.bridge_vB(n, d, B.Q.mul(n, beta)),
                     FW.bridge_wCut(n, B.Q.mul(n, beta)), beta)),
            B.Q.lt(M.spatial_mitosis_cost(FW.trans_vA(d, B.Q.mul(n, beta)), FW.trans_vB(d, B.Q.mul(n, beta)), FW.trans_wCut(d), beta),
                   M.spatial_unified_cost(FW.trans_vA(d, B.Q.mul(n, beta)), FW.trans_vB(d, B.Q.mul(n, beta))))>>,
        {(Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.one()), 15n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.one()), 17n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.two()), 15n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.two()), 17n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.three()), 15n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.three()), 17n),
          Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.four()), 17n)) ==
         (Some{Sol.q_six()},
          Some{B.Q.three()},
          Some{Sol.q_fifteen_fourths()},
          Some{Sol.q_fifteen_fourths()},
          Some{B.Q.three()},
          Some{Gr.q_nine_halves()},
          Some{Sol.q_twentyone_fourths()})
         : Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>
           & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>}>>>:
  +hbeta = FW.universal_beta_min_lower_bound(
    n, d, g, beta, hn, B.Q.le_of_lt(B.Q.zero(), d, hd), hg, hlow, hhigh)
  B.AndIntro{
    ST.category_forces_1_plus_3_spacetime(),
    B.AndIntro{
      FW.goldilocks_window_fuses_both(n, d, g, beta, hdn, hn, hd, hg, hlow, hhigh),
      B.AndIntro{
        FW.overcoupling_inevitable_above_beta_min(n, d, beta, hdn, hn, hd, hbeta),
        Sol.thm_k4_coupled_phase_transition_crossover()
      }
    }
  }

# Unifies `vectors` + `hurwitz` + `spacetime`:
# Wall 1 Hurwitz 1898 Dimension Exclusion (`n in {1, 2, 4, 8}`, powered by
# `Vec.ortho_vectors_le_dim`) stitched directly to `ST.SpacetimeCert` (ruling
# out Dim 1/2 commutativity and Dim 8 non-associativity to force 4D -> 1+3).
def ton_hurwitz_forces_1_plus_3_spacetime(
  +n: Nat,
  hpos: N.NatLe(1n, n),
  sys: H.HurwitzSystem<n>
) -> B.PAnd<&2, &0, H.HurwitzDimAllowed(n), ST.SpacetimeCert>:
  B.AndIntro{
    H.hurwitz_dimension_theorem(n, hpos, sys),
    ST.category_forces_1_plus_3_spacetime()
  }

# Unifies `cells` weighted 2D Bochner curvature across all three 2-cell regimes:
# full universal `NaturalityCurvatureCert<s, w_rect>` (0-square impossibility,
# 3-square lax Goldilocks window `1 < s < 2`, 6-square full naturality +4/+2
# unconditional fusion), concrete 3-regime witness, and `K_4 [] K_2` invariants.
def ton_naturality_curvature_unified(
  +s: B.PosQ,
  +w_rect: B.PosQ
) ->
  B.PAnd<&0, &2,
    Ce.NaturalityCurvatureCert<s, w_rect>,
    B.PAnd<&2, &2,
      B.PAnd<&2, &2,
        B.PAnd<&2, &2, B.Q.pos(Ce.ric_lax_int(Ce.posq_three_halves())), B.Q.pos(Ce.ric_lax_bridge(Ce.posq_three_halves(), w_rect))>,
        B.PAnd<&2, &2,
          B.Q.lt(Ce.ric_no2_int(B.PosQ.three()), B.Q.zero()),
          B.PAnd<&2, &2, B.Q.pos(Ce.ric_full_int(w_rect)), B.Q.pos(Ce.ric_full_bridge(B.PosQ.three(), w_rect))>>>,
      {(Ce.TwoComplex.n_verts(Ce.complex_K4_prism_full(s, w_rect)),
        Ce.complex_edge_count(Ce.complex_K4_prism_full(s, w_rect)),
        Ce.complex_face_count(Ce.complex_K4_prism_full(s, w_rect)),
        Ce.complex_tri_count(Ce.complex_K4_prism_full(s, w_rect)),
        Ce.complex_rect_count(Ce.complex_K4_prism_full(s, w_rect)),
        Ce.complex_euler_char(Ce.complex_K4_prism_full(s, w_rect))) ==
       (8n, 16n, 14n, 8n, 6n, B.Z.of_pos(B.Pos.six())) :
       Nat & Nat & Nat & Nat & Nat & B.Z}>>:
  B.AndIntro{
    Ce.naturality_curvature_unification(s, w_rect),
    B.AndIntro{
      Ce.thm_three_regimes_witness(w_rect),
      Ce.thm_complex_K4_prism_full_invariants(s, w_rect)
    }
  }

# Unifies `spacetime_coupling` + `scales` + `mitosis`:
# Constructive uniform continuum gap (`mu0 = 4/3`) for ANY decaying topological
# 2-cell core tower (`STC.topologicalCoreTower_has_continuum_gap`), concrete
# Hurwitz T3 core tower continuum gap, and `K_4 (x)_1 K_4` asynchronous `T_7 x T_5`
# fusion at `beta = 5` (where synchronous `K_4 (x)_1 K_4` strictly splits).
def ton_spacetime_coupling_unified(
  ~rates: Nat -> B.Q,
  ~hr_nn: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_le1: @i: Nat -> B.Q.le(rates(i), B.Q.one()),
  +r2_init: B.Q,
  +hr0: B.Q.nonneg(r2_init)
) ->
  B.PAnd<&0, &0,
    Sc.HasUniformContinuumGap(STC.topologicalCoreTower(~rates, ~hr_nn, ~hr_le1, r2_init, hr0)),
    B.PAnd<&0, &2,
      Sc.HasUniformContinuumGap(STC.hurwitz_T3_core_tower()),
      B.Q.le(
        M.spatial_unified_cost(
          STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
          STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth())),
        M.spatial_mitosis_cost(
          STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
          STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
          STC.async_w(B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
          B.Q.five()))>>:
  B.AndIntro{
    STC.topologicalCoreTower_has_continuum_gap(~rates, ~hr_nn, ~hr_le1, r2_init, hr0),
    B.AndIntro{
      STC.hurwitz_T3_core_tower_has_continuum_gap(),
      STC.K4_T7_T5_fuses_at_beta_five()
    }
  }

# Unifies `curvature_fta` Part 1 (Universal Curvature-Flow FTA):
# For ANY curvature predicate `~is_neg` and isomorphism-invariant relabeling
# `(fwd, bwd, hinv)`, bundles universal prime termination, schedule confluence,
# and isomorphism-invariant prime factorization uniqueness.
def ton_curvature_fta_flow_unified(
  ~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool,
  ~fwd: Nat -> Nat,
  ~bwd: Nat -> Nat,
  ~hinv: CFTA.IsoInvariantCurv(~is_neg, ~fwd)
) ->
  B.PAnd<&0, &0,
    @+gr: Gr.Graph -> CFTA.is_curv_prime(~is_neg, CFTA.canonical_ricci_flow(~is_neg, CFTA.edge_count(gr), gr)),
    B.PAnd<&0, &0,
      @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> -> @+gr: Gr.Graph -> @+p1: Gr.Graph -> @+p2: Gr.Graph ->
        CFTA.ValidWaveTrace(~is_neg, gr, p1, t1) -> CFTA.ValidWaveTrace(~is_neg, gr, p2, t2) ->
        CFTA.is_curv_prime(~is_neg, p1) -> CFTA.is_curv_prime(~is_neg, p2) -> {p1 == p2 : Gr.Graph},
      @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> ->
        @+g1: Gr.Graph -> @+g2: Gr.Graph -> @+p1: Gr.Graph -> @+p2: Gr.Graph ->
        CFTA.GraphIso(~fwd, ~bwd, g1, g2) ->
        CFTA.ValidWaveTrace(~is_neg, g1, p1, t1) -> CFTA.ValidWaveTrace(~is_neg, g2, p2, t2) ->
        CFTA.is_curv_prime(~is_neg, p1) -> CFTA.is_curv_prime(~is_neg, p2) ->
        CFTA.GraphIso(~fwd, ~bwd, p1, p2)>>:
  B.AndIntro{
    +gr => CFTA.ricci_flow_terminates_prime(~is_neg, gr),
    B.AndIntro{
      t1 => t2 => +gr => +p1 => +p2 => hv1 => hv2 => hp1 => hp2 =>
        CFTA.ricci_flow_confluent(~is_neg, t1, t2, gr, p1, p2, hv1, hv2, hp1, hp2),
      t1 => t2 => +g1 => +g2 => +p1 => +p2 => iso => hv1 => hv2 => hp1 => hp2 =>
        CFTA.ricci_flow_unique_up_to_iso(~is_neg, ~fwd, ~bwd, ~hinv, t1, t2, g1, g2, p1, p2, iso, hv1, hv2, hp1, hp2)
    }
  }

# Unifies `curvature_fta` Part 2 (Ollivier-Ricci -> Lichnerowicz -> Mitosis):
# Bundles universal W_1 coupling-to-contraction, discrete Lichnerowicz spectral
# gap theorem (`kappa <= mu`), and positive curvature forcing mitosis primality.
def ton_curvature_lichnerowicz_unified(
  ~V: Data,
  ~Fn: Data,
  ~eval: Fn -> V -> B.Q,
  ~MS: CFTA.MarkovSpace
) ->
  B.PAnd<&0, &0,
    @+f: Fn -> @+L: B.Q -> @+kappa: B.Q -> @+diff_P: B.Q -> @+pi: List<&2, CFTA.PlanEntry<V>> ->
      B.Q.nonneg(L) -> CFTA.PlanValid(~V, ~Fn, ~eval, f, L, pi) ->
      B.Q.eq(CFTA.plan_weight(V, pi), B.Q.one()) ->
      B.Q.le(CFTA.plan_cost(V, pi), B.Q.sub(B.Q.one(), kappa)) ->
      B.Q.eq(diff_P, CFTA.plan_diff(~V, ~Fn, ~eval, f, pi)) ->
      CFTA.AbsLe(diff_P, B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)),
    B.PAnd<&0, &0,
      @+f: CFTA.MarkovSpace.Fn(MS) -> @+kappa: B.Q -> @+mu: B.Q ->
        CFTA.HasOllivierCurvature<MS, kappa> ->
        B.Q.pos(CFTA.MarkovSpace.lip(MS, f)) ->
        CFTA.MarkovSpace.eqv(MS, CFTA.MarkovSpace.P(MS, f), CFTA.MarkovSpace.scale(MS, B.Q.sub(B.Q.one(), mu), f)) ->
        B.Q.le(kappa, mu),
      @+f: CFTA.MarkovSpace.Fn(MS) -> @+kappa: B.Q -> @+mu: B.Q ->
        @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
        CFTA.HasOllivierCurvature<MS, kappa> ->
        B.Q.pos(CFTA.MarkovSpace.lip(MS, f)) ->
        CFTA.MarkovSpace.eqv(MS, CFTA.MarkovSpace.P(MS, f), CFTA.MarkovSpace.scale(MS, B.Q.sub(B.Q.one(), mu), f)) ->
        B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) ->
        @+hbeta_nn: B.Q.nonneg(beta) ->
        B.Q.le(B.Q.mul(mu, B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
        B.Q.le(B.Q.three(), B.Q.mul(beta, kappa)) ->
        B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))>>:
  B.AndIntro{
    +f => +L => +kappa => +diff_P => +pi => hL => hv => hs1 => hc => hd =>
      CFTA.coupling_to_contraction(~V, ~Fn, ~eval, f, L, kappa, diff_P, pi, hL, hv, hs1, hc, hd),
    B.AndIntro{
      +f => +kappa => +mu => hcurv => hlip => heig =>
        CFTA.discrete_lichnerowicz_theorem(~MS, f, kappa, mu, hcurv, hlip, heig),
      +f => +kappa => +mu => +vA => +vB => +wCut => +beta => hcurv => hlip => heig => hns => +hb => hgap => hct =>
        CFTA.positive_curvature_forces_mitosis_prime(~MS, f, kappa, mu, vA, vB, wCut, beta, hcurv, hlip, heig, hns, hb, hgap, hct)
    }
  }

# Unifies `topos_core` generic terminal-object uniqueness across ANY `ExtCat`:
def ton_topos_terminal_iso_unified(
  ~C: Topos.ExtCat,
  ~T1: Topos.HasTerminal<C>,
  ~T2: Topos.HasTerminal<C>
) -> Topos.ExtIso<C, Topos.HasTerminal.One(C, T1), Topos.HasTerminal.One(C, T2)>:
  Topos.thm_terminal_iso_unique(~C, ~T1, ~T2)

# Unifies `ramanujan` universal quotient commutativity descent (`T_5 T_13 = T_13 T_5 = T_65`):
def ton_ramanujan_hecke_quotient_unified(
  ~G: Data,
  ~Q: Ram.ProjQuot<G>,
  ~f: @+u: G -> B.Q,
  +u: G
) ->
  B.PAnd<&2, &2,
    B.Q.eq(Ram.hecke_op(~G, ~Q, ~(+x => Ram.hecke_op(~G, ~Q, ~f, Ram.shell_S13(), x)), Ram.shell_S5(), u),
           Ram.hecke_op(~G, ~Q, ~(+x => Ram.hecke_op(~G, ~Q, ~f, Ram.shell_S5(), x)), Ram.shell_S13(), u)),
    B.Q.eq(Ram.hecke_op(~G, ~Q, ~(+x => Ram.hecke_op(~G, ~Q, ~f, Ram.shell_S13(), x)), Ram.shell_S5(), u),
           Ram.hecke_op(~G, ~Q, ~f, Ram.shell_S65(), u))>:
  B.AndIntro{
    Ram.thm_T5_T13_commute_every_quotient(~G, ~Q, ~f, u),
    Ram.thm_T5_T13_eq_T65_every_quotient(~G, ~Q, ~f, u)
  }

# Unifies `ramanujan` exact 24-vertex LPS universe `X^{5,3}` nontrivial spectrum & gap bound:
def ton_ramanujan_x53_nontrivial_unified(
  ~v: @+u: Ram.V24 -> B.Q,
  ~lam: B.Q,
  ~hEig: @+u: Ram.V24 -> B.Q.eq(Ram.apply_X53_Q(~v, u), B.Q.mul(lam, v(u))),
  +i: Ram.V24,
  hNz: B.Not(B.Q.eq(v(i), B.Q.zero())),
  hNe6: B.Not(B.Q.eq(lam, Ram.q6())),
  hNeM6: B.Not(B.Q.eq(lam, B.Q.neg(Ram.q6())))
) ->
  B.PAnd<&2, &2, B.POr<&2, &2, B.Q.eq(lam, B.Q.zero()), B.POr<&2, &2, B.Q.eq(lam, B.Q.two()), B.Q.eq(lam, B.Q.neg_two())>>,
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(lam), B.Q.four()),
  B.PAnd<&2, &2, B.Q.lt(B.Q.sq(lam), B.Q.mul(B.Q.four(), B.Q.five())),
  B.PAnd<&2, &2, B.Q.le(Ram.qTwoThirds(), Ram.norm_gap(Ram.pq6(), lam)),
                 B.Q.eq(B.Q.div_posq(B.Q.three(), B.PosQ.two_thirds()), Ram.qNineHalves())>>>>:
  Ram.thm_X53_nontrivial_bound(~v, ~lam, ~hEig, i, hNz, hNe6, hNeM6)

# Unifies `ramanujan` + `scales` pure-rational Ramanujan-to-Continuum-Gap Tower Lift:
def ton_ramanujan_tower_gap_unified(
  ~T: Sc.ScaleTower,
  ~lam: Nat -> B.Q,
  +p: B.Q,
  +p1: B.PosQ,
  +hp: B.Q.lt(B.Q.one(), p),
  hp1: B.Q.eq(B.Q.of_posq(p1), B.Q.add(p, B.Q.one())),
  hGap: @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(T, k), Ram.norm_gap(p1, lam(k))),
  hRam: @+k: Nat -> Ram.IsRamanujan(p, lam(k))
) ->
  B.PEx<&2, &0, B.PosQ, mu0 => B.PAnd<&2, &0, B.Q.eq(B.Q.of_posq(mu0), Ram.ramanujan_gap_floor(p, p1)),
    @k: Nat -> B.Q.le(B.Q.of_posq(mu0), Sc.ScaleTower.gap(T, k))>>:
  Ram.ramanujan_tower_has_uniform_gap(~T, ~lam, p, p1, hp, hp1, hGap, hRam)

# Unifies `rotation_maps` RVW rotation-map isometry & walk contraction for ANY `RotGraph`:
def ton_rotation_map_unified(~G: RM.RotGraph) ->
  B.PAnd<&0, &0,
    @+x: Vec.QVec() -> {RM.vec_len(x) == N.nat_mul(RM.RotGraph.n(G), RM.RotGraph.d(G)) : Nat} ->
      B.Q.eq(RM.norm_sq(RM.mat_vec(RM.RotGraph.A_hat(G), x)), RM.norm_sq(x)),
    @+f: Vec.QVec() -> {RM.vec_len(f) == RM.RotGraph.n(G) : Nat} ->
      B.Q.le(RM.norm_sq(RM.mat_vec(RM.RotGraph.W(G), f)), RM.norm_sq(f))>:
  B.AndIntro{
    +x => +hx => RM.rot_A_hat_preserves_norm_sq(~G, x, hx),
    +f => +hf => RM.rot_W_contraction(~G, f, hf)
  }

# Unifies `bochner_2cell` 2-cell Hodge-Bochner cohomology vanishing, Laplacian bound,
# spectral gap, and regular mitosis primality for ANY `ChainComplex2D`:
def ton_bochner_2cell_unified(~CK: Boch.ChainComplex2D) ->
  B.PAnd<&0, &0,
    @+kap: B.Q -> @+alpha: Vec.QVec() ->
      B.Q.pos(kap) -> Boch.AllFormanGe(Boch.hodge_Delta1(~CK), kap) ->
      {Vec.qvec_len(alpha) == Boch.ChainComplex2D.nE(CK) : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~CK), alpha)) -> Vec.AllZero(alpha),
    B.PAnd<&0, &0,
      @+kap: B.Q -> @+f: Vec.QVec() ->
        Boch.AllFormanGe(Boch.hodge_Delta1(~CK), kap) ->
        {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
        B.Q.le(B.Q.mul(kap, Vec.qdot(f, Boch.mat_vec_mul(Boch.vertex_L0(~CK), f))),
               Vec.qdot(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Boch.mat_vec_mul(Boch.vertex_L0(~CK), f))),
      B.PAnd<&0, &0,
        @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q ->
          Boch.AllFormanGe(Boch.hodge_Delta1(~CK), kap) ->
          {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
          B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
          Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Vec.qvec_scale(mu, f)) ->
          B.Q.le(kap, mu),
        @+d: B.PosQ -> @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q ->
          @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
          Boch.AllFormanGe(Boch.hodge_Delta1(~CK), kap) ->
          {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
          B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
          Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Vec.qvec_scale(mu, f)) ->
          B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) -> B.Q.nonneg(bt) ->
          B.Q.le(B.Q.mul(B.Q.div_posq(mu, d), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
          B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(d)), B.Q.mul(bt, kap)) ->
          B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt))>>>:
  B.AndIntro{
    +kap => +alpha => hkap => hcurv => hlen => hharm =>
      Boch.hodge_cohomology_vanishing(~CK, kap, alpha, hkap, hcurv, hlen, hharm),
    B.AndIntro{
      +kap => +f => hcurv => +hflen =>
        Boch.two_cell_bochner_laplacian_bound(~CK, kap, f, hcurv, hflen),
      B.AndIntro{
        +kap => +f => +mu => hcurv => +hflen => +hmp => +hfp => +heig =>
          Boch.two_cell_bochner_spectral_gap(~CK, kap, f, mu, hcurv, hflen, hmp, hfp, heig),
        +d => +kap => +f => +mu => +a => +b => +wc => +bt => hcurv => +hflen => +hmp => +hfp => +heig => hns => +hb => hgap => hth =>
          Boch.two_cell_regular_mitosis_prime(~CK, d, kap, f, mu, a, b, wc, bt, hcurv, hflen, hmp, hfp, heig, hns, hb, hgap, hth)
      }
    }
  }

# ----------------------------------------------------------------------------
# 2. Single Unified Kernel Certificate Touching Every Core Category Island
# ----------------------------------------------------------------------------

type KernelCert<L: E.LogSystem, fe: W.FactorEntry, omega: B.HQ, v: B.HQ, Tw: SE.TradeWeight, p: SE.TwoSpin, PE: K.ProofEconomy, STow: Sc.ScaleTower, k: Nat, q1: B.HQ, p1: B.PosQ, q2: B.HQ, p2: B.PosQ, n: Nat, s: T.SpinState, vA: B.Q, vB: B.Q, beta: B.Q, V: B.Q, g: B.Q, u1: B.HQ, u2: B.HQ> is Type:
  KernelCert{
    ring_one_plus_one: B.Q.eq(B.Q.add(B.Q.one(), B.Q.one()), B.Q.two()),
    naturals_fta: N.PrimeFactorization<1n+n>,
    primes_non_comm: B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    entropy_erased_nn: B.Q.nonneg(E.erasedInfo(~L, B.PosQ.one(), B.PosQ.half(), B.PosQ.half(), B.PosQ.half())),
    equidynamics_id_erasure: B.Q.eq(EC.catErased(~K.cyclicLoopCat(), EC.Star{}, EC.Star{}, EC.EquiCat.id(K.cyclicLoopCat(), EC.Star{}), True{}), B.Q.zero()),
    wallets_prod_formula: B.PosQ.eq(B.PosQ.mul(W.entryArch(fe), W.entryPadic(fe)), B.PosQ.one()),
    gauge_t3_t5_commute: B.PAnd<&2, &2,
      B.HQ.eq(G.hecke3(G.hecke5(v)), B.HQ.scale(G.qFortyFifth(), v)),
      B.HQ.eq(G.hecke5(G.hecke3(v)), B.HQ.scale(G.qFortyFifth(), v))>,
    time_compass_split: B.HQ.eq(
      B.HQ.mul(omega, v),
      B.HQ.add(B.HQ.scale(B.Q.neg(B.HQ.dot3(omega, v)), B.HQ.one()), B.HQ.scale(B.Q.half(), B.HQ.comm(omega, v)))),
    exchange_trade_spin: B.Q.eq(
      B.Q.add(T.SpinState.r(SE.TwoSpin.s1(SE.runBilateralTrade(Tw, p))), T.SpinState.r(SE.TwoSpin.s2(SE.runBilateralTrade(Tw, p)))),
      B.Q.add(T.SpinState.r(SE.TwoSpin.s1(p)), T.SpinState.r(SE.TwoSpin.s2(p)))),
    compass_h_omega_cons: B.Not(K.Derives(0n, K.BAtom{False{}})),
    compass_cat_formation: B.PAnd<&2, &2,
      K.Nat.lt(K.ProofEconomy.budget(PE, 3n+k), K.ProofEconomy.searchCost(PE, 3n+k)),
      B.PAnd<&2, &2,
        K.Nat.le(K.ProofEconomy.catCost(PE, 3n+k), K.ProofEconomy.budget(PE, 3n+k)),
        K.Nat.lt(K.ProofEconomy.catCost(PE, 3n+k), K.ProofEconomy.searchCost(PE, 3n+k))>>,
    shells_commute: B.HQ.eq(
      S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
      S.compass_shell(q2, p2, S.compass_shell(q1, p1, v))),
    shells_four_axis_zero: B.HQ.eq(S.four_axis_shell_sum(q1, p1, v), B.HQ.zero()),
    convolution_a4_law: B.Q.eq(
      Conv.a4_conv_eig(q1, p1, q2, p2),
      B.Q.mul(S.compass_eig(q1, p1), S.compass_eig(q2, p2))),
    spin_exchange_t7_bloch: B.HQ.eq(
      SE.bloch(SE.applyCompassContraction(SE.compassT7(), s)),
      K.hecke7(SE.bloch(s))),
    mitosis_t3_k4: B.Q.eq(B.Q.mul(S.qNineFourths(), S.compass_gap(S.q_prime3(), S.p_three())), B.Q.three()),
    mitosis_uncoupled_splits: B.Q.lt(M.spatial_mitosis_cost(vA, vB, B.Q.zero(), beta), M.spatial_unified_cost(vA, vB)),
    mitosis_two_prime_fusion: B.Q.le(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),
    graphs_k4_birth: {Gr.birth_beta(Gr.graph_K(4n, Gr.VolDegree{})) == Some{B.Q{B.Z.of_pos(B.Pos.of_nat_succ(8n)), B.Pos.four()}} : Maybe<&2, B.Q>},
    graphs_p4_nonconfluent: {Gr.mitosis_branch_sizes(4n, Gr.graph_P(4n, Gr.VolDegree{}), B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.two()}) ==
      Con{Con{1n, Con{1n, Con{2n, Nil{}}}}, Con{Con{2n, Con{2n, Nil{}}}, Nil{}}} : List<&2, List<&2, Nat>>},
    rewrites_farkas_fusion: {RW.SolveOutcome.is_solved_by_farkas(RW.solve_goal(
      Con{RW.GoalLe{RW.IEConst{B.Q.zero()}, RW.IEVar{0n}},
      Con{RW.GoalLe{RW.IEMul{RW.IEConst{B.Q.three()}, RW.IEVar{0n}},
                    RW.IEMul{RW.IEConst{B.Q.two()}, RW.IEMul{RW.IEVar{2n}, RW.IEVar{1n}}}}, Nil{}}},
      RW.GoalLe{RW.IEMitosisDiff{RW.IEVar{0n}, RW.IEVar{0n}, RW.IEVar{1n}, RW.IEVar{2n}}, RW.IEConst{B.Q.zero()}})) == True{} : Bool},
    omega_bloch_collapse: B.HQ.eq(u1, u2),
    spacetime_1_plus_3: ST.SpacetimeCert,
    fusion_k4_sweet_spot: B.PAnd<&2, &2,
      B.PAnd<&2, &2,
        B.Q.eq(FW.beta_bridge(B.Q.three(), B.PosQ.two()), FW.q_fifteen_fourths()),
        B.Q.eq(FW.beta_trans(FW.posq_four(), B.Q.three(), B.PosQ.two()), FW.q_fifteen_fourths())>,
      B.PAnd<&2, &2,
        B.PAnd<&2, &2,
          B.Q.le(M.spatial_unified_cost(FW.bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), FW.bridge_vB(B.Q.four(), B.Q.three(), B.Q.two())),
                 M.spatial_mitosis_cost(FW.bridge_vA(B.Q.four(), B.Q.three(), B.Q.two()), FW.bridge_vB(B.Q.four(), B.Q.three(), B.Q.two()),
                   FW.bridge_wCut(B.Q.four(), B.Q.two()), FW.q_fifteen_fourths())),
          B.Q.le(M.spatial_unified_cost(FW.trans_vA(B.Q.three(), B.Q.two()), FW.trans_vB(B.Q.three(), B.Q.two())),
                 M.spatial_mitosis_cost(FW.trans_vA(B.Q.three(), B.Q.two()), FW.trans_vB(B.Q.three(), B.Q.two()),
                   FW.trans_wCut(B.Q.three()), FW.q_fifteen_fourths()))>,
        B.PAnd<&2, &2,
          B.Q.le(M.spatial_unified_cost(FW.bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), FW.bridge_vB(B.Q.four(), B.Q.three(), B.Q.four())),
                 M.spatial_mitosis_cost(FW.bridge_vA(B.Q.four(), B.Q.three(), B.Q.four()), FW.bridge_vB(B.Q.four(), B.Q.three(), B.Q.four()),
                   FW.bridge_wCut(B.Q.four(), B.Q.four()), FW.q_fifteen_fourths())),
          B.Q.lt(M.spatial_mitosis_cost(FW.trans_vA(B.Q.three(), B.Q.four()), FW.trans_vB(B.Q.three(), B.Q.four()),
                   FW.trans_wCut(B.Q.three()), FW.q_fifteen_fourths()),
                 M.spatial_unified_cost(FW.trans_vA(B.Q.three(), B.Q.four()), FW.trans_vB(B.Q.three(), B.Q.four())))>>>,
    solids_octahedron_boundary: {Gr.birth_beta(Sol.solid_octahedron(Gr.VolDegree{})) == Some{B.Q.three()} : Maybe<&2, B.Q>},
    solids_cube_birth: {Gr.birth_beta(Sol.solid_cube(Gr.VolDegree{})) == Some{Gr.q_nine_halves()} : Maybe<&2, B.Q>},
    solids_k4_nonconfluent_at_2: {Gr.mitosis_branch_sizes(6n, Sol.solid_tetrahedron(Gr.VolDegree{}), B.Q.two()) ==
      Con{Sol.ms2(1n, 3n), Con{Sol.ms2(2n, 2n), Nil{}}} : List<&2, List<&2, Nat>>},
    solids_k4_coupled_crossover: {(Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.one()), 15n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.one()), 17n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.two()), 15n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.two()), 17n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.three()), 15n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.three()), 17n),
      Sol.cut_beta_at(Sol.solid_k4_coupled(B.Q.four()), 17n)) ==
     (Some{Sol.q_six()},
      Some{B.Q.three()},
      Some{Sol.q_fifteen_fourths()},
      Some{Sol.q_fifteen_fourths()},
      Some{B.Q.three()},
      Some{Gr.q_nine_halves()},
      Some{Sol.q_twentyone_fourths()})
     : Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>
       & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>},
    ricci_k4_prime: {(CF.curvatures_only(Sol.solid_tetrahedron(Gr.VolDegree{})),
      CF.all_edges_strictly_positive_curvature(Sol.solid_tetrahedron(Gr.VolDegree{})),
      CF.ricci_pinch_step(Sol.solid_tetrahedron(Gr.VolDegree{})),
      CF.ricci_decompose(6n, Sol.solid_tetrahedron(Gr.VolDegree{}))) ==
     (List.replicate(B.Q, 6n, B.Q.four()),
      True{},
      None{},
      Sol.ms1(4n))
     : List<&2, B.Q> & Bool & Maybe<&2, Gr.Graph> & List<&2, Nat>},
    ricci_barbell3_unique: {(CF.min_curvature(Gr.graph_barbell3(Gr.VolDegree{})),
      CF.min_curvature_edges(Gr.graph_barbell3(Gr.VolDegree{})),
      CF.ricci_decompose(6n, Gr.graph_barbell3(Gr.VolDegree{}))) ==
     (Some{B.Q.neg_two()},
      Con{Gr.unit_edge(2n, 3n), Nil{}},
      Sol.ms2(3n, 3n))
     : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>},
    ricci_paw_unique: {(CF.min_curvature(Gr.graph_paw(Gr.VolDegree{})),
      CF.min_curvature_edges(Gr.graph_paw(Gr.VolDegree{})),
      CF.ricci_decompose(6n, Gr.graph_paw(Gr.VolDegree{}))) ==
     (Some{B.Q.zero()},
      Con{Gr.unit_edge(2n, 3n), Nil{}},
      Sol.ms2(1n, 3n))
     : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>},
    ricci_p4_unique: {(CF.curvatures_only(Gr.graph_P(4n, Gr.VolDegree{})),
      CF.min_curvature(Gr.graph_P(4n, Gr.VolDegree{})),
      CF.min_curvature_edges(Gr.graph_P(4n, Gr.VolDegree{})),
      CF.ricci_decompose(6n, Gr.graph_P(4n, Gr.VolDegree{}))) ==
     (Con{B.Q.one(), Con{B.Q.zero(), Con{B.Q.one(), Nil{}}}},
      Some{B.Q.zero()},
      Con{Gr.unit_edge(1n, 2n), Nil{}},
      Sol.ms2(2n, 2n))
     : List<&2, B.Q> & Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>},
    ricci_cube_2d_square_prime: {(CF.edge_quads_only(Sol.solid_cube(Gr.VolDegree{})),
      CF.curvatures_2d_only(Sol.solid_cube(Gr.VolDegree{}))) ==
     (List.replicate(Nat, 12n, 2n),
      List.replicate(B.Q, 12n, B.Q.two()))
     : List<&2, Nat> & List<&2, B.Q>},
    ricci_continuous_flow: {(CF.edge_weights(CF.ricci_flow_step(CF.q_quarter(), Sol.solid_tetrahedron(Gr.VolDegree{}))),
      CF.component_sizes(CF.ricci_flow_step(B.Q.half(), Gr.graph_barbell3(Gr.VolDegree{}))),
      CF.component_sizes(CF.ricci_flow_step(B.Q.half(), Sol.solid_prism3(Gr.VolDegree{}))),
      CF.edge_weights(CF.ricci_flow_step(CF.q_quarter(), Sol.solid_k4_coupled(B.Q.one()))),
      CF.component_sizes(CF.ricci_flow_step(CF.q_quarter(), Sol.solid_k4_coupled(B.Q.one())))) ==
     (List.replicate(B.Q, 6n, B.Q.two()),
      Sol.ms2(3n, 3n),
      Sol.ms2(3n, 3n),
      List.replicate(B.Q, 12n, Gr.q_three_halves()),
      Sol.ms2(4n, 4n))
     : List<&2, B.Q> & List<&2, Nat> & List<&2, Nat> & List<&2, B.Q> & List<&2, Nat>},
    scales_barrier3: B.PEx<&0, &0, Sc.ScaleTower,
      T => B.PAnd<&0, &0, Sc.HasAllFiniteGaps(T), B.Not(Sc.HasUniformContinuumGap(T))>>,
    scales_continuum_non_vacuous: B.PEx<&0, &0, Sc.ScaleTower,
      T => Sc.HasUniformContinuumGap(T)>,
    scales_ladder_bridge: @+j: Nat ->
      Sc.HasUniformContinuumGap(STow) -> B.Not(B.Q.eq(Sc.ScaleTower.gap(STow, j), B.Q.zero())),
    vectors_ortho_le_dim: @+d: Nat -> @+vs: Vec.QMat() ->
      Vec.AllLen(d, vs) -> Vec.AllPosNorm(vs) -> Vec.PairwiseOrtho(vs) ->
      N.NatLe(Vec.list_len(Vec.QVec(), vs), d),
    hurwitz_dim_exclusion: @+m: Nat -> N.NatLe(1n, m) -> H.HurwitzSystem<m> -> H.HurwitzDimAllowed(m),
    hurwitz_dim4_witness: H.HurwitzDimAllowed(4n),
    cells_naturality_curvature: @+cs: B.PosQ -> @+w_rect: B.PosQ -> Ce.NaturalityCurvatureCert<cs, w_rect>,
    matrices_frobenius_flatten: @+m: Nat -> @+A: Vec.QMat() -> @+Bm: Vec.QMat() ->
      Mat.mat_shape(m, m, A) -> Mat.mat_shape(m, m, Bm) ->
      B.Q.eq(Mat.mat_inner(m, A, Bm), Vec.qdot(Mat.mat_flatten(A), Mat.mat_flatten(Bm))),
    matrices_skew_trace_zero: @+m: Nat -> @+A: Vec.QMat() ->
      Mat.mat_shape(m, m, A) -> Mat.mat_is_skew(m, A) ->
      B.Q.eq(Mat.mat_trace(A), B.Q.zero()),
    matrices_odd_det_impossible: @+d: B.Q -> B.Q.eq(B.Q.sq(d), B.Q.neg_one()) -> Empty,
    matrices_J2_sq_neg_id: Mat.mat_eq(Mat.mat_mul(2n, Mat.mat_J2(), Mat.mat_J2()), Mat.mat_neg(Mat.mat_id(2n))),
    stc_mitosis_scale_homogeneous: @+sc: B.Q -> @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.eq(
        B.Q.sub(
          M.spatial_unified_cost(B.Q.mul(sc, a), B.Q.mul(sc, b)),
          M.spatial_mitosis_cost(B.Q.mul(sc, a), B.Q.mul(sc, b), B.Q.mul(sc, wc), bt)),
        B.Q.mul(
          M.q_cube(sc),
          B.Q.sub(
            M.spatial_unified_cost(a, b),
            M.spatial_mitosis_cost(a, b, wc, bt)))),
    stc_global_clock_preserves_prime: @+sc: B.Q -> @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.pos(sc) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)) ->
      B.Q.le(
        M.spatial_unified_cost(B.Q.mul(sc, a), B.Q.mul(sc, b)),
        M.spatial_mitosis_cost(B.Q.mul(sc, a), B.Q.mul(sc, b), B.Q.mul(sc, wc), bt)),
    stc_async_fusion_exact_shift: @+d: B.Q -> @+g0: B.Q -> @+x: B.Q -> @+y: B.Q ->
      B.Q.eq(
        B.Q.sub(
          B.Q.mul(B.Q.add(d, g0), STC.async_sum_vol_q(d, g0, x, y)),
          B.Q.mul(
            B.Q.two(),
            B.Q.mul(B.Q.add(B.Q.mul(d, x), B.Q.mul(g0, y)), B.Q.add(B.Q.mul(d, y), B.Q.mul(g0, x))))),
        B.Q.mul(d, B.Q.mul(B.Q.sub(d, g0), B.Q.sq(B.Q.sub(x, y))))),
    stc_async_desync_catalyzes: @+d: B.PosQ -> @+g0: B.PosQ -> @+x: B.PosQ -> @+y: B.PosQ ->
      B.Q.lt(B.Q.of_posq(g0), B.Q.of_posq(d)) ->
      B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y))) ->
      B.Q.lt(STC.beta_async(d, g0, x, y), STC.beta_sync(d, g0)),
    stc_async_critical_locks_three: @+d: B.PosQ -> @+g0: B.PosQ -> @+x: B.PosQ -> @+y: B.PosQ ->
      B.Q.eq(B.Q.of_posq(g0), B.Q.of_posq(d)) ->
      B.Q.eq(STC.beta_async(d, g0, x, y), B.Q.three()),
    stc_async_desync_destabilizes: @+d: B.PosQ -> @+g0: B.PosQ -> @+x: B.PosQ -> @+y: B.PosQ ->
      B.Q.lt(B.Q.of_posq(d), B.Q.of_posq(g0)) ->
      B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y))) ->
      B.Q.lt(STC.beta_sync(d, g0), STC.beta_async(d, g0, x, y)),
    stc_k4_t7_t5_fuses_at_five: B.Q.le(
      M.spatial_unified_cost(
        STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth())),
      M.spatial_mitosis_cost(
        STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_w(B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        B.Q.five())),
    stc_hurwitz_t3_core_continuum_gap: Sc.HasUniformContinuumGap(STC.hurwitz_T3_core_tower()),
    rg_block_spectrum_decomp: @+r: B.Q -> B.Q.pos(r) -> @+mu: B.Q -> @+lv: Nat ->
      B.PAnd<&2, &2,
        B.PAnd<&2, &2, B.Q.eq(B.Q.sub(B.Q.one(), RG.adj_const(r)), B.Q.zero()), B.Q.eq(B.Q.sub(B.Q.one(), RG.adj_inter(r)), RG.lambda_inter(r))>,
        B.PAnd<&2, &2, B.Q.eq(B.Q.sub(B.Q.one(), RG.adj_intra(r, mu)), RG.lambda_intra(r, mu)),
          {Nat.add(1n, Nat.add(3n, N.nat_mul(4n, RG.tower_size_pred(lv)))) == RG.tower_size(1n+lv) : Nat}>>,
    rg_subcrit_fixed_point: @+r: B.Q -> B.Q.pos(r) -> B.Q.le(r, B.Q.three()) -> @+lv: Nat ->
      B.Q.eq(RG.rg_gap(r, 1n+lv), RG.lambda_inter(r)),
    rg_supercrit_gt_one: @+r: B.Q -> B.Q.pos(r) -> B.Q.lt(B.Q.three(), r) -> @+lv: Nat ->
      B.Q.lt(B.Q.one(), RG.rg_gap(r, lv)),
    rg_k4_uniform_gap: @+r: B.Q -> @+hr: B.Q.pos(r) -> Sc.HasUniformContinuumGap(RG.k4_rg_tower(r, hr)),
    rg_additive_no_continuum_gap: @+c: B.Q -> @+hc: B.Q.pos(c) -> B.Not(Sc.HasUniformContinuumGap(RG.k4_additive_tower(c, hc))),
    rg_vs_additive_contrast: @+c: B.Q -> @+hc: B.Q.pos(c) ->
      B.PAnd<&0, &0, Sc.HasUniformContinuumGap(RG.k4_rg_tower(c, hc)),
        B.PAnd<&0, &0, Sc.HasAllFiniteGaps(RG.k4_additive_tower(c, hc)), B.Not(Sc.HasUniformContinuumGap(RG.k4_additive_tower(c, hc)))>>,
    rg_witness_r_one_beta: B.Q.eq(RG.beta_crit(B.Q.one()), RG.q_nine_halves()),
    cfta_forman_1d_terminates_prime: @+gr: Gr.Graph ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_1d, gr)),
    cfta_forman_2d_terminates_prime: @+gr: Gr.Graph ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_2d, gr)),
    cfta_forman_1d_confluent: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> ->
      @+gr: Gr.Graph -> @+pr1: Gr.Graph -> @+pr2: Gr.Graph ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr1, t1) ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr2, t2) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr1) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr2) -> {pr1 == pr2 : Gr.Graph},
    cfta_forman_2d_confluent: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> ->
      @+gr: Gr.Graph -> @+pr1: Gr.Graph -> @+pr2: Gr.Graph ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_2d, gr, pr1, t1) ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_2d, gr, pr2, t2) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, pr1) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, pr2) -> {pr1 == pr2 : Gr.Graph},
    cfta_k4_lichnerowicz_universal: @+f: CFTA.Vec4 -> @+mu: B.Q ->
      B.Q.pos(CFTA.lip_K4(f)) ->
      CFTA.Vec4Eq(CFTA.P_K4(f), CFTA.scale_V4(B.Q.sub(B.Q.one(), mu), f)) ->
      B.Q.le(CFTA.q_two_thirds(), mu),
    cfta_k4_curvature_forces_mitosis: @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) ->
      B.Q.le(Gr.q_nine_halves(), bt) ->
      B.Q.le(B.Q.mul(CFTA.q_four_thirds(), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)),
    oc_sentence_sound_and_complete: @+phi: OC.NNFForm ->
      B.PAnd<&0, &0, OC.SentenceProof(phi) -> OC.SentenceHolds(phi), OC.SentenceHolds(phi) -> OC.SentenceProof(phi)>,
    oc_omega_consistent: B.Not(OC.SentenceProof(OC.FFalse())),
    oc_omega_no_contradiction: @+env: List<&2, Nat> -> @+phi: OC.NNFForm ->
      B.Not(B.PAnd<&0, &0, OC.OmegaProof<env, phi>, OC.OmegaProof<env, OC.neg_form(phi)>>),
    oc_omega_cut: @+env: List<&2, Nat> -> @+phi: OC.NNFForm -> @+psi: OC.NNFForm ->
      OC.OmegaProof<env, phi> -> OC.OmegaProof<env, OC.FOr{OC.neg_form(phi), psi}> -> OC.OmegaProof<env, psi>,
    oc_compass_h_omega_bridge: B.PAnd<&0, &0,
      B.PAnd<&0, &0, B.Not(K.Derives(0n, K.BAtom{False{}})), B.Not(OC.SentenceProof(OC.FFalse()))>,
      B.PAnd<&0, &0, K.Derives(0n, K.BAtom{False{}}) -> OC.SentenceProof(OC.FFalse()), OC.SentenceProof(OC.FFalse()) -> K.Derives(0n, K.BAtom{False{}})>>,
    oc_every_ge2_prime_divisor: OC.SentenceProof(OC.FormEveryGe2HasPrimeDivisor()),
    oc_prime_factorization: @+m: Nat -> N.NatLe(1n, m) -> OC.OmegaPrimeFactorization<m>,
    topos_etcs_nno: Topos.ElementaryToposNNO<Topos.SetoidCat()>,
    topos_terminal_iso_unique: Topos.ExtIso<Topos.SetoidCat(),
      Topos.HasTerminal.One(Topos.SetoidCat(), Topos.setoid_term()),
      Topos.HasTerminal.One(Topos.SetoidCat(), Topos.setoid_term())>,
    topos_pullback_from_limits: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+D: Topos.TObj ->
      @+f: Topos.THom<A, D> -> @+gt: Topos.THom<Bt, D> ->
      Topos.Pullback<Topos.SetoidCat(), A, Bt, D, f, gt>,
    topos_setoid_nno_addition: Topos.NNOAdditionCert<Topos.SetoidCat(), Topos.setoid_term(), Topos.setoid_prod(), Topos.setoid_nno()>,
    topos_subobj_true_point: Topos.IsPullback<Topos.SetoidCat(), Topos.TOne{}, Topos.TSum{Topos.TOne{}, Topos.TOne{}}, Topos.TOne{}, Topos.TBool{},
      Topos.setoid_chi_fn(Topos.TOne{}, Topos.TSum{Topos.TOne{}, Topos.TOne{}}, Topos.true_point_dec_mono()),
      Topos.HTrue{{==}, {==}}, Topos.h_inl(Topos.TOne{}, Topos.TOne{}), Topos.HBang{{==}}>,
    topos_arrow_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+st: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, st), B.Q.zero()),
    ram_hecke_s5_s13_commute: {Ram.iq_sort(Ram.shell_mul(Ram.shell_S5(), Ram.shell_S13())) ==
      Ram.iq_sort(Ram.shell_mul(Ram.shell_S13(), Ram.shell_S5())) : List<&2, Ram.IQuat>},
    ram_hecke_s5_s13_eq_s65: {Ram.iq_sort(Ram.shell_mul(Ram.shell_S5(), Ram.shell_S13())) ==
      Ram.iq_sort(Ram.shell_S65()) : List<&2, Ram.IQuat>},
    ram_hecke_s5_sq: {Ram.iq_sort(Ram.shell_mul(Ram.shell_S5(), Ram.shell_S5())) ==
      Ram.iq_sort(Ram.list_append(Ram.IQuat, Ram.shell_S25_prim(), Ram.replicate6(Ram.IQ{Ram.z5(), Ram.z0(), Ram.z0(), Ram.z0()}))) : List<&2, Ram.IQuat>},
    ram_ihara_disc_iff: @+pr: B.Q -> @+lam: B.Q ->
      B.PAnd<&0, &0, B.Q.le(Ram.ihara_disc(pr, lam), B.Q.zero()) -> Ram.IsRamanujan(pr, lam),
                     Ram.IsRamanujan(pr, lam) -> B.Q.le(Ram.ihara_disc(pr, lam), B.Q.zero())>,
    ram_implies_rational_gap: @+pr: B.Q -> @+pr1: B.PosQ -> @+lam: B.Q ->
      B.Q.lt(B.Q.one(), pr) -> B.Q.eq(B.Q.of_posq(pr1), B.Q.add(pr, B.Q.one())) -> Ram.IsRamanujan(pr, lam) ->
      B.PAnd<&2, &2, B.Q.pos(Ram.ramanujan_gap_floor(pr, pr1)), B.Q.le(Ram.ramanujan_gap_floor(pr, pr1), Ram.norm_gap(pr1, lam))>,
    ram_p5_gap_quarter: @+lam: B.Q -> Ram.IsRamanujan(B.Q.five(), lam) ->
      B.PAnd<&2, &2, B.Q.lt(lam, Ram.qNineHalves()),
      B.PAnd<&2, &2, B.Q.lt(Ram.qQuarter(), Ram.norm_gap(Ram.pq6(), lam)),
                     B.PEx<&2, &2, B.PosQ, muPos =>
                       B.PAnd<&2, &2, B.Q.eq(B.Q.of_posq(muPos), Ram.norm_gap(Ram.pq6(), lam)), B.Q.lt(B.Q.div_posq(B.Q.three(), muPos), Ram.q12())>>>>,
    rm_spectral_bound_laplacian_gap: @+m: Nat -> @+Wm: Vec.QMat() -> @+sv: B.Q -> @+rv: B.Q ->
      Mat.mat_shape(m, m, Wm) -> B.Q.nonneg(rv) -> B.Q.le(sv, B.Q.sq(rv)) -> RM.HasSpectralBound(m, Wm, sv) ->
      @+f: Vec.QVec() -> {RM.vec_len(f) == m : Nat} -> RM.orth_const(f) ->
      B.Q.le(B.Q.mul(B.Q.sub(B.Q.one(), rv), RM.norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(Wm, f)))),
    boch_symmetric_lower_bound: @+m: Nat -> @+Mm: Vec.QMat() -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      B.Q.le(Boch.weighted_curv_sum(Mm, alpha), Boch.quad_form(Mm, alpha)),
    boch_uniform_floor: @+m: Nat -> @+Mm: Vec.QMat() -> @+kap: B.Q -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      Boch.AllFormanGe(Mm, kap) ->
      B.Q.le(B.Q.mul(kap, Vec.qdot(alpha, alpha)), Boch.quad_form(Mm, alpha)),
    boch_k4_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 6n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_chain()), alpha)) -> Vec.AllZero(alpha),
    boch_k4_spectral_gap_ge_four: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 4n : Nat} ->
      B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_chain()), f), Vec.qvec_scale(mu, f)) ->
      B.Q.le(B.Q.four(), mu),
    boch_k4_birth_threshold: @+mu: B.Q -> B.Q.le(B.Q.four(), mu) ->
      B.Q.le(B.Q.three(), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.four()}, B.Q.div_posq(mu, B.PosQ.three()))),
    boch_q3_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 12n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_cube_Q3_chain()), alpha)) -> Vec.AllZero(alpha),
    boch_q3_spectral_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} ->
      B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_cube_Q3_chain()), f), Vec.qvec_scale(mu, f)) ->
      B.Q.le(B.Q.two(), mu),
    boch_q3_birth_threshold: @+mu: B.Q -> B.Q.le(B.Q.two(), mu) ->
      B.Q.le(B.Q.three(), B.Q.mul(B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}, B.Q.div_posq(mu, B.PosQ.three()))),
    boch_k4_prism_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 16n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_prism_full_chain()), alpha)) -> Vec.AllZero(alpha),
    boch_k4_prism_spectral_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} ->
      B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_prism_full_chain()), f), Vec.qvec_scale(mu, f)) ->
      B.Q.le(B.Q.two(), mu)
  }

def ton_kernel_certified(
  ~L: E.LogSystem,
  ~PE: K.ProofEconomy,
  ~STow: Sc.ScaleTower,
  +fe: W.FactorEntry,
  +omega: B.HQ,
  +v: B.HQ,
  +hOmega: B.HQ.is_pure(omega),
  +hV: B.HQ.is_pure(v),
  +Tw: SE.TradeWeight,
  +p: SE.TwoSpin,
  +k: Nat,
  +q1: B.HQ, +p1: B.PosQ, +q2: B.HQ, +p2: B.PosQ,
  +n: Nat,
  +s: T.SpinState,
  +vA: B.Q, +vB: B.Q, +beta: B.Q, +hvA: B.Q.pos(vA), +hvB: B.Q.pos(vB),
  +V: B.Q, +g: B.Q, hfuse: B.Q.le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
  +u1: B.HQ, +u2: B.HQ,
  hBloch: @i: Nat -> B.Q.le(B.HQ.norm_sq(B.HQ.sub(u1, u2)), K.shell_prod(~O.t3_t5_t7_rate, i))
) -> KernelCert<L, fe, omega, v, Tw, p, PE, STow, k, q1, p1, q2, p2, n, s, vA, vB, beta, V, g, u1, u2>:
  KernelCert{
    R.Ring.q_eq(Nil{}, R.QAdd{R.QC{B.Q.one()}, R.QC{B.Q.one()}}, R.QC{B.Q.two()}, {==}),
    SE.compass_norm_factorizes(1n+n, B.ExIntro{n, {==}}),
    P.hurwitz_primes_do_not_commute(),
    E.erasedInfo_nonneg(~L, B.PosQ.one(), B.PosQ.half(), B.PosQ.half(), B.PosQ.half()),
    EC.catErased_id_zero(~K.cyclicLoopCat(), EC.Star{}, True{}),
    W.entry_product_formula(fe),
    G.hecke3_hecke5_commute(v, hV),
    T.compass_of_time_split(omega, v, hOmega, hV),
    SE.bilateral_trade_conserves_total_spin(Tw, p),
    K.h_omega_consistent(),
    K.strong_pnp_forces_category_formation(~PE, k),
    shells_commute_eq(q1, p1, q2, p2, v, hV),
    S.four_axis_shell_annihilates_pure_spin(q1, p1, v, hV),
    Conv.compass_shell_convolution_eq_comp(q1, p1, q2, p2),
    SE.compassT7_matches_hecke7(s),
    M.compass_T3_birth_equals_K4_tetrahedron(),
    M.uncoupled_tensor_always_composite(vA, vB, beta, hvA, hvB),
    M.two_prime_fuses_above_boundary(V, g, beta, hfuse),
    Gr.thm_K4_degree_birth_threshold(),
    Gr.thm_P4_nonconfluent_at_three_halves(),
    RW.thm_pipeline_farkas_two_prime_fusion_boundary(),
    O.compass_t3_t5_t7_bloch_collapse(u1, u2, hBloch),
    ST.category_forces_1_plus_3_spacetime(),
    FW.k4_sweet_spot_at_g2_beta_15_4(),
    Sol.thm_octahedron_birth_degree(),
    Sol.thm_cube_birth_degree(),
    Sol.thm_tetrahedron_nonconfluent_at_two(),
    Sol.thm_k4_coupled_phase_transition_crossover(),
    CF.thm_tetrahedron_uniform_pos4(),
    CF.thm_barbell3_ricci_unique(),
    CF.thm_paw_ricci_unique(),
    CF.thm_P4_ricci_result(),
    CF.thm_cube_2d_square_forman_pos2(),
    CF.thm_ricci_flow_continuous_pinch(),
    Sc.barrier3_finite_gaps_do_not_imply_continuum_gap(),
    Sc.continuum_gap_non_vacuous(),
    +j => Sc.continuum_gap_implies_scale_nonzero(~STow, j),
    +d => +vs => +hall => +hpos => +hortho => Vec.ortho_vectors_le_dim(d, vs, hall, hpos, hortho),
    +m => hpos => sys => H.hurwitz_dimension_theorem(m, hpos, sys),
    H.hurwitz_dim4_allowed(),
    +cs => +w_rect => Ce.naturality_curvature_unification(cs, w_rect),
    +m => +A => +Bm => +ha => +hb => Mat.mat_inner_eq_qdot_flatten(m, A, Bm, ha, hb),
    +m => +A => +ha => +hskew => Mat.mat_skew_trace_zero(m, A, ha, hskew),
    +d => h => Mat.mat_odd_sq_neg_id_det_impossible(d, h),
    Mat.mat_J2_sq_neg_id(),
    +sc => +a => +b => +wc => +bt => STC.mitosis_scale_homogeneous(sc, a, b, wc, bt),
    +sc => +a => +b => +wc => +bt => hsc => hpr => STC.global_clock_preserves_prime(sc, a, b, wc, bt, hsc, hpr),
    +d => +g0 => +x => +y => STC.async_clock_fusion_exact_shift(d, g0, x, y),
    +d => +g0 => +x => +y => hsub => hne => STC.async_desync_catalyzes_fusion(d, g0, x, y, hsub, hne),
    +d => +g0 => +x => +y => +hcrit => STC.async_critical_locks_at_three(d, g0, x, y, hcrit),
    +d => +g0 => +x => +y => hsup => hne => STC.async_desync_destabilizes_bridge(d, g0, x, y, hsup, hne),
    STC.K4_T7_T5_fuses_at_beta_five(),
    STC.hurwitz_T3_core_tower_has_continuum_gap(),
    +r => +hr => +mu => +lv => RG.rg_block_spectrum_decomposition(r, hr, mu, lv),
    +r => +hr => +hr3 => +lv => RG.rg_gap_subcrit_fixed_point(r, hr, hr3, lv),
    +r => +hr => +hgt => +lv => RG.rg_gap_supercrit_gt_one(r, hr, hgt, lv),
    +r => +hr => RG.k4_rg_has_uniform_gap(r, hr),
    +c => +hc => RG.k4_additive_tower_no_continuum_gap(c, hc),
    +c => +hc => RG.rg_vs_additive_contrast(c, hc),
    RG.witness_r_one_beta(),
    +gr => CFTA.forman_1d_terminates_prime(gr),
    +gr => CFTA.forman_2d_terminates_prime(gr),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_1d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_2d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    +f => +mu => hlip => heig => CFTA.k4_lichnerowicz_universal(f, mu, hlip, heig),
    +a => +b => +wc => +bt => hns => +hb => hgap => CFTA.k4_curvature_forces_mitosis_prime(a, b, wc, bt, hns, hb, hgap),
    +phi => OC.sentence_sound_and_complete(phi),
    OC.omega_consistent(),
    +env => +phi => OC.omega_no_contradiction(env, phi),
    +env => +phi => +psi => dphi => dimp => OC.omega_cut(env, phi, psi, dphi, dimp),
    OC.compass_h_omega_bridge(),
    OC.omega_thm_every_ge2_has_prime_divisor(),
    +m => hpos => OC.omega_thm_prime_factorization(m, hpos),
    Topos.ton_etcs_topos_nno(),
    Topos.thm_terminal_iso_unique(~Topos.SetoidCat(), ~Topos.setoid_term(), ~Topos.setoid_term()),
    +A => +Bt => +D => +f => +gt => Topos.thm_pullback_from_limits(A, Bt, D, f, gt),
    Topos.thm_setoid_nno_addition(),
    Topos.thm_subobj_classifies_true_point(),
    +A => +Bt => +f => +st => Topos.topos_arrow_zero_erasure(A, Bt, f, st),
    Ram.thm_hecke_s5_s13_commute(),
    Ram.thm_hecke_s5_s13_eq_s65(),
    Ram.thm_hecke_s5_sq(),
    +pr => +lam => Ram.ihara_discriminant_iff_ramanujan(pr, lam),
    +pr => +pr1 => +lam => hp => hp1 => hRam => Ram.ramanujan_implies_rational_gap(pr, pr1, lam, hp, hp1, hRam),
    +lam => hRam => Ram.ramanujan_p5_gap_quarter(lam, hRam),
    +m => +Wm => +sv => +rv => +hW => +hr_nn => hsr => hbnd => +f => +hf => horth =>
      RM.spectral_bound_implies_laplacian_gap(m, Wm, sv, rv, hW, hr_nn, hsr, hbnd, f, hf, horth),
    +m => +Mm => +alpha => hsh => hsym => hlen => Boch.symmetric_bochner_lower_bound(m, Mm, alpha, hsh, hsym, hlen),
    +m => +Mm => +kap => +alpha => +hsh => hsym => +hlen => hcurv => Boch.bochner_uniform_floor(m, Mm, kap, alpha, hsh, hsym, hlen, hcurv),
    +alpha => hlen => hharm => Boch.K4_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_spectral_gap_ge_four(f, mu, hflen, hmp, hfp, heig),
    +mu => hmu => Boch.K4_birth_threshold(mu, hmu),
    +alpha => hlen => hharm => Boch.Q3_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.Q3_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +mu => hmu => Boch.Q3_birth_threshold(mu, hmu),
    +alpha => hlen => hharm => Boch.K4_prism_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_prism_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig)
  }
