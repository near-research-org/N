import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./primes.bend as P
import ./equidynamics.bend as EC
import ./topos_core.bend as Topos
import ./omega_completeness.bend as OC
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./hurwitz.bend as H
import ./shells.bend as S
import ./spacetime.bend as ST
import ./cells.bend as Ce
import ./mitosis.bend as M
import ./graphs.bend as Gr
import ./curvature_fta.bend as CFTA
import ./bochner_2cell.bend as Boch
import ./scales.bend as Sc
import ./spacetime_coupling.bend as STC
import ./rg_fixed_point.bend as RG
import ./rotation_maps.bend as RM
import ./finite_fields.bend as FF
import ./zig_zag.bend as ZZ
import ./graph_square.bend as GSq
import ./graph_tensor.bend as GTen
import ./affine_expander.bend as AE
import ./const_degree_tower.bend as CDT
import ./omega_maximality.bend as OM
import ./full_topos.bend as FT
import ./russell_boundary.bend as RB
import ./hurwitz_omega.bend as HO
import ./syntactic_forcing.bend as SF
import ./unification.bend as Uni

# ============================================================================
# Theory of N (`ToN`) — Self-Contained Pure Bend 2 Kernel (`kernel/ToN.bend`)
#
# Imports ONLY the 33 core `./*.bend` category islands inside `kernel/`
# (ZERO `stdlib` or `tools` imports) and discharges the unconditional
# `FundamentalTheoremOfN` via `CDT.ton_const_degree_continuum_tower()` (`q = 163`),
# the 7-step `DeductiveForcingSpine`, and the 5 foundational closure pillars:
#   - `kernel/rationals.bend`          (`B`)    : exact binary Q, PosQ, HQ
#   - `kernel/polynomials.bend`        (`R`)    : reflective polynomial & ideal solver
#   - `kernel/naturals.bend`           (`N`)    : arithmetic, Bezout, primality, FTA
#   - `kernel/primes.bend`             (`P`)    : 4D Hurwitz quaternions, 24-cell
#   - `kernel/equidynamics.bend`       (`EC`)   : abstract EquiCat, isos, functors
#   - `kernel/topos_core.bend`         (`Topos`): Lawvere ETCS Elementary Topos + NNO
#   - `kernel/omega_completeness.bend` (`OC`)   : first-order Peano omega-completeness
#   - `kernel/vectors.bend`            (`Vec`)  : rational vectors & ortho <= dim bound
#   - `kernel/matrices.bend`           (`Mat`)  : rational matrices & odd A^2=-I obstruction
#   - `kernel/hurwitz.bend`            (`H`)    : Hurwitz 1898 exclusion (n in {1,2,4,8})
#   - `kernel/shells.bend`             (`S`)    : 12-term A_4 shells & 4D->1+3 breaking
#   - `kernel/spacetime.bend`          (`ST`)   : Dim 1/2/4/8 -> 1+3 spacetime
#   - `kernel/cells.bend`              (`Ce`)   : 2D cell complexes & naturality-curvature
#   - `kernel/mitosis.bend`            (`M`)    : spatial cubic mitosis & fusion boundary
#   - `kernel/graphs.bend`             (`Gr`)   : core weighted graph data & vertex volumes
#   - `kernel/curvature_fta.bend`      (`CFTA`) : universal Ricci-flow FTA & Lichnerowicz
#   - `kernel/bochner_2cell.bend`      (`Boch`) : 2-cell Hodge-Bochner & spectral gaps
#   - `kernel/scales.bend`             (`Sc`)   : renormalization towers & Barrier 3
#   - `kernel/spacetime_coupling.bend` (`STC`)  : global clock & async clock-fusion
#   - `kernel/rg_fixed_point.bend`     (`RG`)   : K_4 RG fixed-point vs additive collapse
#   - `kernel/rotation_maps.bend`      (`RM`)   : RVW rotation maps & walk contraction
#   - `kernel/finite_fields.bend`      (`FF`)   : constructive prime fields F_p & F_163
#   - `kernel/zig_zag.bend`            (`ZZ`)   : RVW zig-zag product & spectral bound
#   - `kernel/graph_square.bend`       (`GSq`)  : runtime graph square & Cauchy-Schwarz
#   - `kernel/graph_tensor.bend`       (`GTen`) : RVW tensor product & spectral bound
#   - `kernel/affine_expander.bend`    (`AE`)   : affine point-line expander H_q & H_163
#   - `kernel/const_degree_tower.bend` (`CDT`)  : constant-degree continuum gap tower
#   - `kernel/omega_maximality.bend`   (`OM`)   : global uniqueness & maximality of omega-PA
#   - `kernel/full_topos.bend`         (`FT`)   : full constructive setoid topos & Yoneda
#   - `kernel/russell_boundary.bend`   (`RB`)   : Lawvere/Cantor/Russell/Tarski boundary
#   - `kernel/hurwitz_omega.bend`      (`HO`)   : Hurwitz lattice, multi-sort omega-logic & Compass
#   - `kernel/syntactic_forcing.bend`  (`SF`)   : Lawvere syntactic forcing & rule categories
#   - `kernel/unification.bend`        (`Uni`)  : functors, 7-step forcing spine & FTN
#
# Zero postulates, zero holes, zero escape hatches, strictly intuitionistic,
# mandatory termination.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Unconditional Fundamental Theorem of N & Core Re-Exports
# ----------------------------------------------------------------------------

def ton_fundamental_theorem_of_N() -> Uni.FundamentalTheoremOfN<CDT.ConstDegreeTowerCert>:
  Uni.ton_fundamental_theorem_of_N()

def ton_prove_fundamental_theorem_of_N(-ConstDegSlot: Type, cd: ConstDegSlot) ->
  Uni.FundamentalTheoremOfN<ConstDegSlot>:
  Uni.prove_fundamental_theorem_of_N(ConstDegSlot, cd)

def ton_ftn_core() -> Uni.FTNCore:
  Uni.ftn_core()

def ton_ftn_spine() -> Uni.FTNProvedSpine:
  Uni.ftn_proved_spine()

def ton_unification_functors() -> Uni.UnificationFunctors:
  Uni.unification_functors()

def ton_deductive_forcing_spine() -> Uni.DeductiveForcingSpine:
  Uni.ton_deductive_forcing_spine()

def ton_omega_maximality() -> OM.OmegaMaximalityCert:
  OM.ton_omega_maximality()

def ton_full_topos_universality() -> FT.FullToposUniversalityCert:
  FT.ton_full_topos_universality()

def ton_structural_boundary() -> RB.StructuralBoundaryCert:
  RB.ton_structural_boundary()

def ton_hurwitz_omega() -> HO.HurwitzOmegaCert:
  HO.ton_hurwitz_omega()

def ton_compass_omega(~C: EC.EquiCat) -> HO.CompassEquiCatCert(~C):
  HO.ton_compass_omega(~C)

def ton_syntactic_forcing() -> SF.SyntacticForcingCert:
  SF.ton_syntactic_forcing()

def ton_const_degree_continuum_tower() -> CDT.ConstDegreeTowerCert:
  CDT.ton_const_degree_continuum_tower()

def ton_const_degree_continuum_gap() ->
  Sc.HasUniformContinuumGap(CDT.ConstDegreeTowerCert.scale_tower(CDT.ton_const_degree_continuum_tower())):
  CDT.ton_const_degree_continuum_gap()

# ----------------------------------------------------------------------------
# 2. Shell Commutativity & Kernel-Only Unified Pillar Theorems
# ----------------------------------------------------------------------------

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

# Unifies `vectors` + `hurwitz` + `spacetime`:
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
      B.Q.AbsLe(diff_P, B.Q.mul(B.Q.sub(B.Q.one(), kappa), L)),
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
      B.Q.pos(kap) -> Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
      {Vec.qvec_len(alpha) == Boch.ChainComplex2D.nE(CK) : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~CK), alpha)) -> Vec.AllZero(alpha),
    B.PAnd<&0, &0,
      @+kap: B.Q -> @+f: Vec.QVec() ->
        Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
        {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
        B.Q.le(B.Q.mul(kap, Vec.qdot(f, Boch.mat_vec_mul(Boch.vertex_L0(~CK), f))),
               Vec.qdot(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Boch.mat_vec_mul(Boch.vertex_L0(~CK), f))),
      B.PAnd<&0, &0,
        @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q ->
          Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
          {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
          B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
          Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Vec.qvec_scale(mu, f)) ->
          B.Q.le(kap, mu),
        @+d: B.PosQ -> @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q ->
          @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
          Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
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

# Unifies `zig_zag` RVW zig-zag rotation-map product `G (z) H` & pure-rational spectral bound:
def ton_zigzag_unified(
  ~Gr1: RM.RotGraph,
  ~Gr2: RM.RotGraph,
  ~sH: B.Q,
  ~hH: RM.HasSpectralBound(RM.RotGraph.n(Gr2), RM.RotGraph.W(Gr2), sH),
  +hdim: {RM.RotGraph.d(Gr1) == RM.RotGraph.n(Gr2) : Nat},
  +sG: B.Q,
  +hsG: B.Q.nonneg(sG),
  +hsH: B.Q.nonneg(sH),
  hG: RM.HasSpectralBound(RM.RotGraph.n(Gr1), RM.RotGraph.W(Gr1), sG)
) ->
  B.PAnd<&0, &0,
    RM.RotGraph,
    RM.HasSpectralBound(
      N.nat_mul(RM.RotGraph.n(Gr1), RM.RotGraph.n(Gr2)),
      RM.RotGraph.W(ZZ.rot_zigzag(~Gr1, ~Gr2, hdim)),
      B.Q.mul(B.Q.two(), B.Q.add(sG, sH)))>:
  B.AndIntro{
    ZZ.rot_zigzag(~Gr1, ~Gr2, hdim),
    ZZ.zigzag_spectral_bound(~Gr1, ~Gr2, ~sH, ~hH, hdim, sG, hsG, hsH, hG)
  }

# Unifies `graph_tensor` RVW tensor product `G1 (x) G2`, exact vertex/degree laws,
# and pure-rational spectral bound `s(G1 (x) G2) <= s`:
def ton_graph_tensor_unified(
  ~Gr1: RM.RotGraph,
  ~Gr2: RM.RotGraph,
  ~sv: B.Q,
  ~hs_nn: B.Q.nonneg(sv),
  ~h1: RM.HasSpectralBound(RM.RotGraph.n(Gr1), RM.RotGraph.W(Gr1), sv),
  ~h2: RM.HasSpectralBound(RM.RotGraph.n(Gr2), RM.RotGraph.W(Gr2), sv)
) ->
  B.PAnd<&0, &0,
    RM.RotGraph,
    B.PAnd<&2, &0,
      {RM.RotGraph.n(GTen.rot_tensor(~Gr1, ~Gr2)) == N.nat_mul(RM.RotGraph.n(Gr1), RM.RotGraph.n(Gr2)) : Nat},
      B.PAnd<&2, &0,
        {RM.RotGraph.d(GTen.rot_tensor(~Gr1, ~Gr2)) == N.nat_mul(RM.RotGraph.d(Gr1), RM.RotGraph.d(Gr2)) : Nat},
        RM.HasSpectralBound(RM.RotGraph.n(GTen.rot_tensor(~Gr1, ~Gr2)), RM.RotGraph.W(GTen.rot_tensor(~Gr1, ~Gr2)), sv)>>>:
  B.AndIntro{
    GTen.rot_tensor(~Gr1, ~Gr2),
    B.AndIntro{
      GTen.rot_tensor_n(~Gr1, ~Gr2),
      B.AndIntro{
        GTen.rot_tensor_d(~Gr1, ~Gr2),
        GTen.tensor_spectral_bound(~Gr1, ~Gr2, ~sv, ~hs_nn, ~h1, ~h2)
      }
    }
  }

# Unifies Step 1 Arrow of Time (`catErased_nonneg`, `erasure_comp_additive`,
# `iso_forces_zero_erasure`, `strict_erasure_forbids_inverse`) across ANY `EC.EquiCat`:
def ton_step1_arrow_of_time(~C: EC.EquiCat) ->
  B.PAnd<&0, &0,
    @+A: EC.EquiCat.Obj(C) -> @+Bt: EC.EquiCat.Obj(C) -> @+f: EC.EquiCat.Hom(C, A, Bt) -> @+s: EC.EquiCat.State(C, A) ->
      B.Q.nonneg(EC.catErased(~C, A, Bt, f, s)),
    B.PAnd<&0, &0,
      @+A: EC.EquiCat.Obj(C) -> @+Bt: EC.EquiCat.Obj(C) -> @+D: EC.EquiCat.Obj(C) ->
        @+g: EC.EquiCat.Hom(C, Bt, D) -> @+f: EC.EquiCat.Hom(C, A, Bt) -> @+s: EC.EquiCat.State(C, A) ->
        B.Q.eq(EC.catErased(~C, A, D, EC.EquiCat.comp(C, A, Bt, D, g, f), s),
          B.Q.add(EC.catErased(~C, A, Bt, f, s), EC.catErased(~C, Bt, D, g, EC.EquiCat.apply(C, A, Bt, f, s)))),
      B.PAnd<&0, &0,
        @+A: EC.EquiCat.Obj(C) -> @+Bt: EC.EquiCat.Obj(C) -> @E: EC.EquiIso<C, A, Bt> -> @+s: EC.EquiCat.State(C, A) ->
          B.Q.eq(EC.catErased(~C, A, Bt, EC.EquiIso.fwd(C, A, Bt, E), s), B.Q.zero()),
        @+A: EC.EquiCat.Obj(C) -> @+Bt: EC.EquiCat.Obj(C) -> @+f: EC.EquiCat.Hom(C, A, Bt) -> @+s: EC.EquiCat.State(C, A) ->
          B.Q.lt(EC.EquiCat.phi(C, Bt, EC.EquiCat.apply(C, A, Bt, f, s)), EC.EquiCat.phi(C, A, s)) ->
          B.Not(B.PEx<&2, &1, EC.EquiCat.Hom(C, Bt, A),
            g => @x: EC.EquiCat.State(C, A) -> {EC.EquiCat.apply(C, Bt, A, g, EC.EquiCat.apply(C, A, Bt, f, x)) == x : EC.EquiCat.State(C, A)}>)>>>:
  Uni.step1_equicat_arrow_of_time(~C)

# Unifies `omega_maximality` global uniqueness across ANY two sound omega-complete Peano systems:
def ton_omega_maximality_unified(
  ~T1: OC.NNFForm -> Type,
  ~T2: OC.NNFForm -> Type,
  ~hs1: @+f: OC.NNFForm -> T1(f) -> OC.HoldsInN(f, Nil{}),
  ~hc1: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T1(f),
  ~hs2: @+f: OC.NNFForm -> T2(f) -> OC.HoldsInN(f, Nil{}),
  ~hc2: @+f: OC.NNFForm -> OC.HoldsInN(f, Nil{}) -> T2(f)
) -> @+f: OC.NNFForm ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>,
    B.PAnd<&0, &0,
      B.PAnd<&0, &0, T1(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T1(f)>,
      B.PAnd<&0, &0, T2(f) -> OC.SentenceProof(f), OC.SentenceProof(f) -> T2(f)>>>:
  OM.sound_omega_complete_unique_symmetric(~T1, ~T2, ~hs1, ~hc1, ~hs2, ~hc2)

# Unifies `full_topos` full & faithful Yoneda embedding across ANY `EC.EquiCat`:
def ton_yoneda_equicat_unified(~C: EC.EquiCat) -> FT.YonedaEmbeddingCert<FT.equicat_to_smallcat(~C)>:
  FT.equicat_embeds_via_yoneda(~C)

# Unifies `full_topos` canonical NNO initiality & unique isomorphism across ANY `Topos.ElementaryToposNNO`:
def ton_topos_nno_iso_unified(
  ~C: Topos.ExtCat,
  ~ET1: Topos.ElementaryToposNNO<C>,
  ~ET2: Topos.ElementaryToposNNO<C>
) -> FT.CrossTerminalNNOIsoCert<C,
  Topos.ElementaryToposNNO.term(C, ET1),
  Topos.ElementaryToposNNO.term(C, ET2),
  Topos.ElementaryToposNNO.nno(C, ET1),
  Topos.ElementaryToposNNO.nno(C, ET2)>:
  FT.thm_topos_nno_iso_unique(~C, ~ET1, ~ET2)

# ----------------------------------------------------------------------------
# 3. Unconditional Pure Kernel Certificate Covering All 33 `kernel/` Modules
# ----------------------------------------------------------------------------

type KernelCoreCert is Type:
  MkKernelCoreCert{
    rationals_one_plus_one: B.Q.eq(B.Q.add(B.Q.one(), B.Q.one()), B.Q.two()),
    poly_ring_one_plus_one: B.Q.eq(B.Q.add(B.Q.one(), B.Q.one()), B.Q.two()),
    naturals_fta: @+n: Nat -> N.PrimeFactorization<1n+n>,
    naturals_fta_unique: @+ps: List<&2, Nat> -> @+qs: List<&2, Nat> -> @+lo: Nat ->
      N.AllPrimes(ps) -> N.AllPrimes(qs) -> N.SortedLe(lo, ps) -> N.SortedLe(lo, qs) ->
      {N.list_prod(ps) == N.list_prod(qs) : Nat} -> {ps == qs : List<&2, Nat>},
    primes_non_comm: B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    equidynamics_id_erasure: @+A: Topos.TObj -> @+s: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, A, EC.EquiCat.id(Topos.topos_to_zero_potential_equicat(), A), s), B.Q.zero()),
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
    oc_sentence_sound_and_complete: @+phi: OC.NNFForm ->
      B.PAnd<&0, &0, OC.SentenceProof(phi) -> OC.SentenceHolds(phi), OC.SentenceHolds(phi) -> OC.SentenceProof(phi)>,
    oc_omega_consistent: B.Not(OC.SentenceProof(OC.FFalse())),
    oc_omega_no_contradiction: @+env: List<&2, Nat> -> @+phi: OC.NNFForm ->
      B.Not(B.PAnd<&0, &0, OC.OmegaProof<env, phi>, OC.OmegaProof<env, OC.neg_form(phi)>>),
    oc_omega_cut: @+env: List<&2, Nat> -> @+phi: OC.NNFForm -> @+psi: OC.NNFForm ->
      OC.OmegaProof<env, phi> -> OC.OmegaProof<env, OC.FOr{OC.neg_form(phi), psi}> -> OC.OmegaProof<env, psi>,
    oc_every_ge2_prime_divisor: OC.SentenceProof(OC.FormEveryGe2HasPrimeDivisor()),
    oc_prime_factorization: @+m: Nat -> N.NatLe(1n, m) -> OC.OmegaPrimeFactorization<m>,
    vectors_ortho_le_dim: @+d: Nat -> @+vs: Vec.QMat() ->
      Vec.AllLen(d, vs) -> Vec.AllPosNorm(vs) -> Vec.PairwiseOrtho(vs) ->
      N.NatLe(Vec.list_len(Vec.QVec(), vs), d),
    matrices_frobenius_flatten: @+m: Nat -> @+A: Vec.QMat() -> @+Bm: Vec.QMat() ->
      Mat.mat_shape(m, m, A) -> Mat.mat_shape(m, m, Bm) ->
      B.Q.eq(Mat.mat_inner(m, A, Bm), Vec.qdot(Mat.mat_flatten(A), Mat.mat_flatten(Bm))),
    matrices_skew_trace_zero: @+m: Nat -> @+A: Vec.QMat() ->
      Mat.mat_shape(m, m, A) -> Mat.mat_is_skew(m, A) ->
      B.Q.eq(Mat.mat_trace(A), B.Q.zero()),
    matrices_odd_det_impossible: @+d: B.Q -> B.Q.eq(B.Q.sq(d), B.Q.neg_one()) -> Empty,
    matrices_J2_sq_neg_id: Mat.mat_eq(Mat.mat_mul(2n, Mat.mat_J2(), Mat.mat_J2()), Mat.mat_neg(Mat.mat_id(2n))),
    hurwitz_dim_exclusion: @+m: Nat -> N.NatLe(1n, m) -> H.HurwitzSystem<m> -> H.HurwitzDimAllowed(m),
    hurwitz_dim4_witness: H.HurwitzDimAllowed(4n),
    hurwitz_rules_out_dim6: H.HurwitzSystem<6n> -> Empty,
    shells_commute: @+q1: B.HQ -> @+p1: B.PosQ -> @+q2: B.HQ -> @+p2: B.PosQ -> @+v: B.HQ -> B.HQ.is_pure(v) ->
      B.HQ.eq(S.compass_shell(q1, p1, S.compass_shell(q2, p2, v)),
              S.compass_shell(q2, p2, S.compass_shell(q1, p1, v))),
    shells_four_axis_zero: @+q1: B.HQ -> @+p1: B.PosQ -> @+v: B.HQ -> B.HQ.is_pure(v) ->
      B.HQ.eq(S.four_axis_shell_sum(q1, p1, v), B.HQ.zero()),
    shells_t3_k4_birth: B.Q.eq(B.Q.mul(B.Q.nine_fourths(), S.compass_gap(S.q_prime3(), S.p_three())), B.Q.three()),
    spacetime_1_plus_3: ST.SpacetimeCert,
    cells_naturality_curvature: @+cs: B.PosQ -> @+w_rect: B.PosQ -> Ce.NaturalityCurvatureCert<cs, w_rect>,
    cells_no_2cells_impossible: @+cs: B.PosQ -> B.Not(B.PAnd<&2, &2, B.Q.pos(Ce.ric_no2_int(cs)), B.Q.pos(Ce.ric_no2_bridge(cs))>),
    mitosis_uncoupled_splits: @+vA: B.Q -> @+vB: B.Q -> @+beta: B.Q -> B.Q.pos(vA) -> B.Q.pos(vB) ->
      B.Q.lt(M.spatial_mitosis_cost(vA, vB, B.Q.zero(), beta), M.spatial_unified_cost(vA, vB)),
    mitosis_two_prime_fusion: @+V: B.Q -> @+g: B.Q -> @+beta: B.Q ->
      B.Q.le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))) ->
      B.Q.le(M.spatial_unified_cost(V, V), M.spatial_mitosis_cost(V, V, g, beta)),
    graphs_k4_volumes: {Gr.vertex_volumes(Gr.graph_K(4n, Gr.VolDegree{})) == List.replicate(B.Q, 4n, B.Q.three()) : List<&2, B.Q>},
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
      B.Q.le(B.Q.two_thirds(), mu),
    cfta_k4_curvature_forces_mitosis: @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) ->
      B.Q.le(B.Q.nine_halves(), bt) ->
      B.Q.le(B.Q.mul(B.Q.four_thirds(), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)),
    boch_symmetric_lower_bound: @+m: Nat -> @+Mm: Vec.QMat() -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      B.Q.le(Boch.weighted_curv_sum(Mm, alpha), Boch.quad_form(Mm, alpha)),
    boch_uniform_floor: @+m: Nat -> @+Mm: Vec.QMat() -> @+kap: B.Q -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      Boch.AllFormanGe<Mm, kap> ->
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
      B.Q.le(B.Q.two(), mu),
    scales_barrier3: B.PEx<&0, &0, Sc.ScaleTower,
      T => B.PAnd<&0, &0, Sc.HasAllFiniteGaps(T), B.Not(Sc.HasUniformContinuumGap(T))>>,
    scales_continuum_non_vacuous: B.PEx<&0, &0, Sc.ScaleTower,
      T => Sc.HasUniformContinuumGap(T)>,
    scales_ladder_bridge: @+j: Nat ->
      B.Not(B.Q.eq(Sc.ScaleTower.gap(STC.hurwitz_T3_core_tower(), j), B.Q.zero())),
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
    rg_witness_r_one_beta: B.Q.eq(RG.beta_crit(B.Q.one()), B.Q.nine_halves()),
    rm_spectral_bound_laplacian_gap: @+m: Nat -> @+Wm: Vec.QMat() -> @+sv: B.Q -> @+rv: B.Q ->
      Mat.mat_shape(m, m, Wm) -> B.Q.nonneg(rv) -> B.Q.le(sv, B.Q.sq(rv)) -> RM.HasSpectralBound(m, Wm, sv) ->
      @+f: Vec.QVec() -> {RM.vec_len(f) == m : Nat} -> RM.orth_const(f) ->
      B.Q.le(B.Q.mul(B.Q.sub(B.Q.one(), rv), RM.norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(Wm, f)))),
    ff_mk_prime_field: @+pr: Nat -> N.IsPrime(pr) -> FF.PrimeField,
    ff_prime_163: N.IsPrime(163n),
    ff_field_163: FF.PrimeField,
    ff_field_163_q_eq: {FF.PrimeField.q(FF.field_163()) == 163n : Nat},
    ff_q_163_ge_160: N.NatLe(160n, FF.PrimeField.q(FF.field_163())),
    zz_dim_assoc: @+n: Nat -> @+m: Nat -> @+d: Nat ->
      {N.nat_mul(n, N.nat_mul(N.nat_mul(m, d), d)) == N.nat_mul(N.nat_mul(n, m), N.nat_mul(d, d)) : Nat},
    zz_mat_kron_inv: @+m: Nat -> @+n: Nat -> @+A: Vec.QMat() -> @+Bm: Vec.QMat() ->
      @+hA: Mat.mat_shape(m, m, A) -> @+hB: Mat.mat_shape(n, n, Bm) ->
      Mat.mat_eq(Mat.mat_mul(m, A, A), Mat.mat_id(m)) ->
      Mat.mat_eq(Mat.mat_mul(n, Bm, Bm), Mat.mat_id(n)) ->
      Mat.mat_eq(Mat.mat_mul(N.nat_mul(m, n), ZZ.mat_kron(A, Bm), ZZ.mat_kron(A, Bm)), Mat.mat_id(N.nat_mul(m, n))),
    zz_qdot_vec_kron: @+u1: Vec.QVec() -> @+u2: Vec.QVec() -> @+v1: Vec.QVec() -> @+v2: Vec.QVec() ->
      {RM.vec_len(u1) == RM.vec_len(u2) : Nat} -> @+hv: {RM.vec_len(v1) == RM.vec_len(v2) : Nat} ->
      B.Q.eq(Vec.qdot(ZZ.vec_kron(u1, v1), ZZ.vec_kron(u2, v2)), B.Q.mul(Vec.qdot(u1, u2), Vec.qdot(v1, v2))),
    gsq_rot_square: RM.RotGraph -> RM.RotGraph,
    gsq_rot_square_n: @Gr0: RM.RotGraph -> {RM.RotGraph.n(GSq.rot_square(Gr0)) == RM.RotGraph.n(Gr0) : Nat},
    gsq_rot_square_d: @Gr0: RM.RotGraph -> {RM.RotGraph.d(GSq.rot_square(Gr0)) == N.nat_mul(RM.RotGraph.d(Gr0), RM.RotGraph.d(Gr0)) : Nat},
    gsq_square_spectral_bound: @Gr0: RM.RotGraph -> @+sv: B.Q -> B.Q.nonneg(sv) ->
      RM.HasSpectralBound(RM.RotGraph.n(Gr0), RM.RotGraph.W(Gr0), sv) ->
      RM.HasSpectralBound(RM.RotGraph.n(GSq.rot_square(Gr0)), RM.RotGraph.W(GSq.rot_square(Gr0)), B.Q.mul(sv, sv)),
    gten_rect_swap_kron_comm: @+rA: Nat -> @+cA: Nat -> @+rB: Nat -> @+cB: Nat ->
      @+A: Vec.QMat() -> @+Bm: Vec.QMat() -> @+hA: Mat.mat_shape(rA, cA, A) -> @+hB: Mat.mat_shape(rB, cB, Bm) ->
      Mat.mat_eq(Mat.mat_mul(N.nat_mul(cA, cB), GTen.rect_swap(rA, rB), ZZ.mat_kron(A, Bm)),
                 Mat.mat_mul(N.nat_mul(cA, cB), ZZ.mat_kron(Bm, A), GTen.rect_swap(cA, cB))),
    gten_qdot_lift_cloud_perp_zero: @+n1: Nat -> @+n2: Nat -> @+h: Vec.QVec() -> @+f: Vec.QVec() ->
      N.NatLe(1n, n2) -> {RM.vec_len(h) == n1 : Nat} -> {RM.vec_len(f) == N.nat_mul(n1, n2) : Nat} ->
      B.Q.eq(Vec.qdot(RM.vec_lift(n2, h), RM.cloud_perp(n1, n2, f)), B.Q.zero()),
    ae_expander_of_prime: @+pr: Nat -> N.IsPrime(pr) -> AE.AffineExpanderCert<pr>,
    ae_h163_cert: AE.AffineExpanderCert<163n>,
    ae_h163: RM.RotGraph,
    ae_h163_d_eq: {RM.RotGraph.d(AE.H_163()) == 163n : Nat},
    ae_spectral_bound: @+pe: AE.PrimeEnv ->
      RM.HasSpectralBound(RM.RotGraph.n(AE.affine_rot_graph(pe)), RM.RotGraph.W(AE.affine_rot_graph(pe)), N.q_inv_nat(AE.pe_q(pe))),
    cdt_of_prime: @+E: AE.PrimeEnv -> N.NatLe(160n, AE.pe_q(E)) -> CDT.ConstDegreeTowerCert,
    cdt_continuum_tower: CDT.ConstDegreeTowerCert,
    cdt_continuum_gap: Sc.HasUniformContinuumGap(CDT.ConstDegreeTowerCert.scale_tower(CDT.ton_const_degree_continuum_tower())),
    uni_functors: Uni.UnificationFunctors,
    uni_ftn_proved_spine: Uni.FTNProvedSpine,
    uni_ftn_core: Uni.FTNCore,
    uni_fundamental_theorem_of_N: Uni.FundamentalTheoremOfN<CDT.ConstDegreeTowerCert>,
    deductive_spine: Uni.DeductiveForcingSpine,
    omega_maximality: OM.OmegaMaximalityCert,
    full_topos: FT.FullToposUniversalityCert,
    structural_boundary: RB.StructuralBoundaryCert,
    hurwitz_omega: HO.HurwitzOmegaCert,
    syntactic_forcing: SF.SyntacticForcingCert
  }

def ton_kernel_core_certified() -> KernelCoreCert:
  MkKernelCoreCert{
    B.Q.eq_refl(B.Q.two()),
    R.Ring.q_eq(Nil{}, R.QAdd{R.QC{B.Q.one()}, R.QC{B.Q.one()}}, R.QC{B.Q.two()}, {==}),
    +n => N.nat_factorize(1n+n, B.ExIntro{n, {==}}),
    +ps => +qs => +lo => +hps => +hqs => +sps => +sqs => heq => N.sorted_prime_factorization_unique(ps, qs, lo, hps, hqs, sps, sqs, heq),
    P.hurwitz_primes_do_not_commute(),
    +A => +s => EC.catErased_id_zero(~Topos.topos_to_zero_potential_equicat(), A, s),
    Topos.ton_etcs_topos_nno(),
    Topos.thm_terminal_iso_unique(~Topos.SetoidCat(), ~Topos.setoid_term(), ~Topos.setoid_term()),
    +A => +Bt => +D => +f => +gt => Topos.thm_pullback_from_limits(A, Bt, D, f, gt),
    Topos.thm_setoid_nno_addition(),
    Topos.thm_subobj_classifies_true_point(),
    +A => +Bt => +f => +st => Topos.topos_arrow_zero_erasure(A, Bt, f, st),
    +phi => OC.sentence_sound_and_complete(phi),
    OC.omega_consistent(),
    +env => +phi => OC.omega_no_contradiction(env, phi),
    +env => +phi => +psi => dphi => dimp => OC.omega_cut(env, phi, psi, dphi, dimp),
    OC.omega_thm_every_ge2_has_prime_divisor(),
    +m => hpos => OC.omega_thm_prime_factorization(m, hpos),
    +d => +vs => +hall => +hpos => +hortho => Vec.ortho_vectors_le_dim(d, vs, hall, hpos, hortho),
    +m => +A => +Bm => +ha => +hb => Mat.mat_inner_eq_qdot_flatten(m, A, Bm, ha, hb),
    +m => +A => +ha => +hskew => Mat.mat_skew_trace_zero(m, A, ha, hskew),
    +d => h => Mat.mat_odd_sq_neg_id_det_impossible(d, h),
    Mat.mat_J2_sq_neg_id(),
    +m => hpos => sys => H.hurwitz_dimension_theorem(m, hpos, sys),
    H.hurwitz_dim4_allowed(),
    sys => H.hurwitz_rules_out_dim6(sys),
    +q1 => +p1 => +q2 => +p2 => +v => +hV => shells_commute_eq(q1, p1, q2, p2, v, hV),
    +q1 => +p1 => +v => +hV => S.four_axis_shell_annihilates_pure_spin(q1, p1, v, hV),
    S.compass_T3_birth_equals_K4_tetrahedron(),
    ST.category_forces_1_plus_3_spacetime(),
    +cs => +w_rect => Ce.naturality_curvature_unification(cs, w_rect),
    +cs => Ce.no_2cells_impossible_to_fuse(cs),
    +vA => +vB => +beta => +hvA => +hvB => M.uncoupled_tensor_always_composite(vA, vB, beta, hvA, hvB),
    +V => +g => +beta => hfuse => M.two_prime_fuses_above_boundary(V, g, beta, hfuse),
    {==},
    +gr => CFTA.forman_1d_terminates_prime(gr),
    +gr => CFTA.forman_2d_terminates_prime(gr),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_1d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_2d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    +f => +mu => hlip => heig => CFTA.k4_lichnerowicz_universal(f, mu, hlip, heig),
    +a => +b => +wc => +bt => hns => +hb => hgap => CFTA.k4_curvature_forces_mitosis_prime(a, b, wc, bt, hns, hb, hgap),
    +m => +Mm => +alpha => hsh => hsym => hlen => Boch.symmetric_bochner_lower_bound(m, Mm, alpha, hsh, hsym, hlen),
    +m => +Mm => +kap => +alpha => +hsh => hsym => +hlen => hcurv => Boch.bochner_uniform_floor(m, Mm, kap, alpha, hsh, hsym, hlen, hcurv),
    +alpha => hlen => hharm => Boch.K4_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_spectral_gap_ge_four(f, mu, hflen, hmp, hfp, heig),
    +mu => hmu => Boch.K4_birth_threshold(mu, hmu),
    +alpha => hlen => hharm => Boch.Q3_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.Q3_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +mu => hmu => Boch.Q3_birth_threshold(mu, hmu),
    +alpha => hlen => hharm => Boch.K4_prism_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_prism_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    Sc.barrier3_finite_gaps_do_not_imply_continuum_gap(),
    Sc.continuum_gap_non_vacuous(),
    +j => Sc.continuum_gap_implies_scale_nonzero(~STC.hurwitz_T3_core_tower(), j, STC.hurwitz_T3_core_tower_has_continuum_gap()),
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
    +m => +Wm => +sv => +rv => +hW => +hr_nn => hsr => hbnd => +f => +hf => horth =>
      RM.spectral_bound_implies_laplacian_gap(m, Wm, sv, rv, hW, hr_nn, hsr, hbnd, f, hf, horth),
    +pr => hp => FF.mk_prime_field(pr, hp),
    FF.prime_163(),
    FF.field_163(),
    FF.field_163_q_eq(),
    FF.q_163_ge_160(),
    +n => +m => +d => ZZ.zz_dim_assoc(n, m, d),
    +m => +n => +A => +Bm => +hA => +hB => hAi => hBi => ZZ.mat_kron_inv(m, n, A, Bm, hA, hB, hAi, hBi),
    +u1 => +u2 => +v1 => +v2 => hu => +hv => ZZ.qdot_vec_kron(u1, u2, v1, v2, hu, hv),
    Gr0 => GSq.rot_square(Gr0),
    Gr0 => GSq.rot_square_n(Gr0),
    Gr0 => GSq.rot_square_d(Gr0),
    Gr0 => +sv => +hs_nn => hbnd => GSq.square_spectral_bound(Gr0, sv, hs_nn, hbnd),
    +rA => +cA => +rB => +cB => +A => +Bm => +hA => +hB => GTen.rect_swap_kron_comm(rA, cA, rB, cB, A, Bm, hA, hB),
    +n1 => +n2 => +h => +f => hn2 => hh => hf => GTen.qdot_lift_cloud_perp_zero(n1, n2, h, f, hn2, hh, hf),
    +pr => +hp => AE.affine_expander_of_prime(pr, hp),
    AE.H_163_cert(),
    AE.H_163(),
    AE.H_163_d_eq(),
    +pe => AE.affine_spectral_bound(pe),
    +E => +h160 => CDT.const_degree_tower_of_prime(E, h160),
    CDT.ton_const_degree_continuum_tower(),
    CDT.ton_const_degree_continuum_gap(),
    Uni.unification_functors(),
    Uni.ftn_proved_spine(),
    Uni.ftn_core(),
    Uni.ton_fundamental_theorem_of_N(),
    Uni.ton_deductive_forcing_spine(),
    OM.ton_omega_maximality(),
    FT.ton_full_topos_universality(),
    RB.ton_structural_boundary(),
    HO.ton_hurwitz_omega(),
    SF.ton_syntactic_forcing()
  }
