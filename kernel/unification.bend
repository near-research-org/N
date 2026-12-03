import Base
import ./rationals.bend as B
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./equidynamics.bend as EC
import ./topos_core.bend as Topos
import ./omega_completeness.bend as OC
import ./hurwitz.bend as H
import ./spacetime.bend as ST
import ./shells.bend as S
import ./cells.bend as Ce
import ./mitosis.bend as M
import ./graphs.bend as Gr
import ./curvature_fta.bend as CFTA
import ./bochner_2cell.bend as Boch
import ./scales.bend as Sc
import ./spacetime_coupling.bend as STC
import ./rg_fixed_point.bend as RG
import ./rotation_maps.bend as RM
import ./const_degree_tower.bend as CDT
import ./omega_maximality.bend as OM
import ./full_topos.bend as FT
import ./russell_boundary.bend as RB
import ./hurwitz_omega.bend as HO
import ./syntactic_forcing.bend as SF

# ============================================================================
# Theory of N (`ToN`) — Representation Unification, 7-Step Deductive Forcing
# Spine & Unconditional Fundamental Theorem of N (`kernel/unification.bend`)
#
# 100% pure constructive Bend 2: zero postulates, zero holes, zero escape
# hatches, strictly intuitionistic, mandatory termination. Strictly `./` imports.
#   1. Constructive Bridges (`UnificationFunctors`): `Ce.TwoComplex -> Gr.Graph`
#      (vertex/edge count + K_4/Q_3 checks), `Gr.Graph` & `Ce.TwoComplex -> EC.EquiCat`
#      (zero-potential transport), `RM.RotGraph -> EC.EquiCat` (flat + dissipative
#      `L^2` contraction + coarse-graining `EC.EquiFunctor`), and Lawvere ETCS
#      `Topos.SetoidCat() -> EC.EquiCat` with proved zero erasure.
#   2. Explicit 7-Step Deductive Forcing Spine (`DeductiveForcingSpine`,
#      `ton_deductive_forcing_spine()`):
#        Step 1 (Equilibrium Arrow of Time: `ΔΦ ≥ 0`, `ΔΦ = 0` for isos, `ΔΦ > 0`
#                forbids inverse) ->
#        Step 2 (Hurwitz `m ∈ {1,2,4,8}` + Category Assoc & Non-Comm -> 4D `B.HQ`) ->
#        Step 3 (4-Axis Cancellation `= 0` -> Forced 4 -> 1+3 Time + Space Split) ->
#        Step 4 (1+3 Compass Contraction & First Prime `T3` = `K4` Mitosis Birth) ->
#        Step 5 (2-Cell Naturality -> Forman Bochner Gaps & Curvature-Flow FTA) ->
#        Step 6 (Multi-Scale Dynamics -> Uniform Constant-Degree Continuum Gap) ->
#        Step 7 (Foundational Closure on the Reversible `ΔΦ = 0` Layer:
#                `OM.ton_omega_maximality()`, `FT.ton_full_topos_universality()`,
#                `RB.ton_structural_boundary()`, `HO.ton_hurwitz_omega()`,
#                `SF.ton_syntactic_forcing()`).
#   3. Unconditional Master Spine (`FTNProvedSpine`, `FTNCore`,
#      `FundamentalTheoremOfN`): all 6 proved foundational pillars, the 7-step
#      `DeductiveForcingSpine`, all five foundational closure certificates, and
#      the concrete `CDT.ConstDegreeTowerCert` continuum tower (`q = 163`),
#      discharged unconditionally by `ton_fundamental_theorem_of_N()`.
# ============================================================================

# --- 1. Bridge A: Weighted 2D Cell Complex (`Ce.TwoComplex`) -> Graph (`Gr.Graph`) ---

def cell1_to_edge(e: Ce.Cell1) -> Gr.Edge:
  match e:
    case Ce.Cell1{u, v, len}: Gr.Edge{u, v, B.Q.of_posq(len)}

def cell1_list_to_edges(es: List<&2, Ce.Cell1>) -> List<&2, Gr.Edge>:
  match es:
    case Nil{}: Nil{}
    case Con{e, rest}: Con{cell1_to_edge(e), cell1_list_to_edges(rest)}

def two_complex_to_graph(tc: Ce.TwoComplex) -> Gr.Graph:
  match tc:
    case Ce.TwoComplex{name, n_verts, edges, _}: Gr.Graph{name, n_verts, cell1_list_to_edges(edges), Gr.VolDegree{}}

def two_complex_to_graph_verts(+tc: Ce.TwoComplex) -> {Gr.graph_n(two_complex_to_graph(tc)) == Ce.TwoComplex.n_verts(tc) : Nat}:
  match tc:
    case Ce.TwoComplex{_, _, _, _}: {==}

def cell1_list_to_edges_len(+es: List<&2, Ce.Cell1>) -> {List.length(&2, Gr.Edge, cell1_list_to_edges(es)) == List.length(&2, Ce.Cell1, es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, List.length(&2, Gr.Edge, cell1_list_to_edges(rest)),
        List.length(&2, Ce.Cell1, rest), cell1_list_to_edges_len(rest))

def two_complex_to_graph_edge_count(+tc: Ce.TwoComplex) -> {List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(tc))) == Ce.complex_edge_count(tc) : Nat}:
  match tc:
    case Ce.TwoComplex{_, _, es, _}: cell1_list_to_edges_len(es)

def cell1_list_to_edges_cfta_len(+es: List<&2, Ce.Cell1>) -> {CFTA.edge_len(cell1_list_to_edges(es)) == List.length(&2, Ce.Cell1, es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, CFTA.edge_len(cell1_list_to_edges(rest)),
        List.length(&2, Ce.Cell1, rest), cell1_list_to_edges_cfta_len(rest))

def two_complex_to_graph_cfta_edge_count(+tc: Ce.TwoComplex) -> {CFTA.edge_count(two_complex_to_graph(tc)) == Ce.complex_edge_count(tc) : Nat}:
  match tc:
    case Ce.TwoComplex{_, _, es, _}: cell1_list_to_edges_cfta_len(es)

# Concrete checks on K_4 (4v, 6e, 3-regular) and Q_3 (8v, 12e, 3-regular).
def thm_K4_two_complex_to_graph() ->
  {(Gr.graph_n(two_complex_to_graph(Ce.complex_K4())),
    List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(Ce.complex_K4()))),
    Gr.vertex_volumes(two_complex_to_graph(Ce.complex_K4()))) ==
   (4n, 6n, List.replicate(B.Q, 4n, B.Q.three())) : Nat & Nat & List<&2, B.Q>}: {==}

def thm_Q3_two_complex_to_graph() ->
  {(Gr.graph_n(two_complex_to_graph(Ce.complex_cube_Q3())),
    List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(Ce.complex_cube_Q3()))),
    Gr.vertex_volumes(two_complex_to_graph(Ce.complex_cube_Q3()))) ==
   (8n, 12n, List.replicate(B.Q, 8n, B.Q.three())) : Nat & Nat & List<&2, B.Q>}: {==}

# --- 2. Bridge B: Finite Graph (`Gr.Graph`) & 2-Complex -> Zero-Potential `EquiCat` ---

type GraphPath is Data:
  GPId{}
  GPStep{edge_idx: Nat, rest: GraphPath}

def nat_if(b: Bool, +t: Nat, +f: Nat) -> Nat:
  match b:
    case True{}: t
    case False{}: f
def edge_swap(e: Gr.Edge, +v: Nat) -> Nat:
  match e:
    case Gr.Edge{+a, +b, _}: nat_if(Nat.is_eq(v, a), b, nat_if(Nat.is_eq(v, b), a, v))
def nth_edge(es: List<&2, Gr.Edge>, idx: Nat) -> Maybe<&2, Gr.Edge>:
  match es idx:
    case Nil{} _: None{}
    case Con{e, _} 0n: Some{e}
    case Con{_, rest} 1n+k: nth_edge(rest, k)
def apply_maybe_edge(me: Maybe<&2, Gr.Edge>, +v: Nat) -> Nat:
  match me:
    case None{}: v
    case Some{e}: edge_swap(e, v)
def apply_graph_step(g: Gr.Graph, idx: Nat, +v: Nat) -> Nat: apply_maybe_edge(nth_edge(Gr.graph_edges(g), idx), v)
def graph_path_comp(p2: GraphPath, p1: GraphPath) -> GraphPath:
  match p2:
    case GPId{}: p1
    case GPStep{idx, rest}: GPStep{idx, graph_path_comp(rest, p1)}
def apply_graph_path(+g: Gr.Graph, p: GraphPath, +v: Nat) -> Nat:
  match p:
    case GPId{}: v
    case GPStep{idx, rest}: apply_graph_step(g, idx, apply_graph_path(g, rest, v))
def apply_graph_path_comp(+g: Gr.Graph, +p2: GraphPath, +p1: GraphPath, +v: Nat) ->
  {apply_graph_path(g, graph_path_comp(p2, p1), v) == apply_graph_path(g, p2, apply_graph_path(g, p1, v)) : Nat}:
  match p2:
    case GPId{}: {==}
    case GPStep{+idx, +rest}:
      Equal.cong(Nat, Nat, t => apply_graph_step(g, idx, t), apply_graph_path(g, graph_path_comp(rest, p1), v),
        apply_graph_path(g, rest, apply_graph_path(g, p1, v)), apply_graph_path_comp(g, rest, p1, v))

def graph_to_zero_potential_equicat(+g: Gr.Graph) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj, _ => Nat, _ => _ => B.Q.zero(), _ => _ => B.Q.le_refl(B.Q.zero()),
    _ => _ => GraphPath, _ => _ => p => v => apply_graph_path(g, p, v),
    _ => GPId{}, _ => _ => _ => p2 => p1 => graph_path_comp(p2, p1),
    _ => _ => {==}, _ => _ => _ => +p2 => +p1 => +v => apply_graph_path_comp(g, p2, p1, v),
    _ => _ => _ => _ => B.Q.le_refl(B.Q.zero())
  }

def graph_equicat_zero_erasure(+g: Gr.Graph, +A: EC.OneObj, +Bt: EC.OneObj, +p: GraphPath, +v: Nat) ->
  B.Q.eq(EC.catErased(~graph_to_zero_potential_equicat(g), A, Bt, p, v), B.Q.zero()): B.Q.add_neg_self(B.Q.zero())

def two_complex_to_equicat(+tc: Ce.TwoComplex) -> EC.EquiCat: graph_to_zero_potential_equicat(two_complex_to_graph(tc))
def two_complex_equicat_zero_erasure(+tc: Ce.TwoComplex, +A: EC.OneObj, +Bt: EC.OneObj, +p: GraphPath, +v: Nat) ->
  B.Q.eq(EC.catErased(~two_complex_to_equicat(tc), A, Bt, p, v), B.Q.zero()): B.Q.add_neg_self(B.Q.zero())

def thm_K4_equicat_transport() ->
  {(EC.EquiCat.apply(two_complex_to_equicat(Ce.complex_K4()), EC.Star{}, EC.Star{}, GPStep{0n, GPId{}}, 0n),
    EC.EquiCat.apply(two_complex_to_equicat(Ce.complex_K4()), EC.Star{}, EC.Star{}, GPStep{0n, GPStep{0n, GPId{}}}, 0n)) ==
   (1n, 0n) : Nat & Nat}: {==}

# --- 3. Bridge C: Rotation-Map Expander (`RM.RotGraph`) -> `EC.EquiCat` ---

type RotState<-n: Nat> is Data:
  MkRotState{v: Vec.QVec(), hlen: {RM.vec_len(v) == n : Nat}}

def RotState.v(-n: Nat, s: RotState<n>) -> Vec.QVec():
  match s:
    case MkRotState{v, _}: v
def rot_mat_step(+n: Nat, +W: Vec.QMat(), +hW: Mat.mat_shape(n, n, W), s: RotState<n>) -> RotState<n>:
  match s:
    case MkRotState{+v, _}: MkRotState{RM.mat_vec(W, v), RM.mat_vec_len(n, n, W, v, hW)}
def rot_mat_iter(+n: Nat, +W: Vec.QMat(), +hW: Mat.mat_shape(n, n, W), k: Nat, s: RotState<n>) -> RotState<n>:
  match k:
    case 0n: s
    case 1n+k1: rot_mat_step(n, W, hW, rot_mat_iter(n, W, hW, k1, s))
def rot_mat_iter_add(+n: Nat, +W: Vec.QMat(), +hW: Mat.mat_shape(n, n, W), +k2: Nat, +k1: Nat, +s: RotState<n>) ->
  {rot_mat_iter(n, W, hW, Nat.add(k2, k1), s) == rot_mat_iter(n, W, hW, k2, rot_mat_iter(n, W, hW, k1, s)) : RotState<n>}:
  match k2:
    case 0n: {==}
    case 1n+k2p:
      Equal.cong(RotState<n>, RotState<n>, t => rot_mat_step(n, W, hW, t), rot_mat_iter(n, W, hW, Nat.add(k2p, k1), s),
        rot_mat_iter(n, W, hW, k2p, rot_mat_iter(n, W, hW, k1, s)), rot_mat_iter_add(n, W, hW, k2p, k1, s))

def rot_mat_to_zero_potential_equicat(+n: Nat, +W: Vec.QMat(), +hW: Mat.mat_shape(n, n, W)) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj, _ => RotState<n>, _ => _ => B.Q.zero(), _ => _ => B.Q.le_refl(B.Q.zero()),
    _ => _ => Nat, _ => _ => k => s => rot_mat_iter(n, W, hW, k, s),
    _ => 0n, _ => _ => _ => k2 => k1 => Nat.add(k2, k1),
    _ => _ => {==}, _ => _ => _ => +k2 => +k1 => +s => rot_mat_iter_add(n, W, hW, k2, k1, s),
    _ => _ => _ => _ => B.Q.le_refl(B.Q.zero())
  }

def rot_mat_equicat_zero_erasure(+n: Nat, +W: Vec.QMat(), +hW: Mat.mat_shape(n, n, W),
  +A: EC.OneObj, +Bt: EC.OneObj, +k: Nat, +s: RotState<n>) ->
  B.Q.eq(EC.catErased(~rot_mat_to_zero_potential_equicat(n, W, hW), A, Bt, k, s), B.Q.zero()): B.Q.add_neg_self(B.Q.zero())

def rot_graph_embed(G: RM.RotGraph) -> EC.EquiCat:
  match G:
    case RM.MkRotGraph{+n, _, _, _, _, _, _, _, _, +W, +hW, _}: rot_mat_to_zero_potential_equicat(n, W, hW)

def rot_graph_to_zero_potential_equicat(~G: RM.RotGraph) -> EC.EquiCat:
  rot_mat_to_zero_potential_equicat(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G))

def rot_graph_zero_erasure(~G: RM.RotGraph, +A: EC.OneObj, +Bt: EC.OneObj, +k: Nat, +s: RotState<RM.RotGraph.n(G)>) ->
  B.Q.eq(EC.catErased(~rot_graph_to_zero_potential_equicat(~G), A, Bt, k, s), B.Q.zero()): B.Q.add_neg_self(B.Q.zero())

# Dissipative L^2-energy embedding `phi(f) = ||f||^2` (`no_free_lunch` via `RM.rot_W_contraction`)
# plus explicit coarse-graining `EC.EquiFunctor` onto its flat zero-potential equilibrium.
def rot_step_contraction(~G: RM.RotGraph, +s: RotState<RM.RotGraph.n(G)>) ->
  B.Q.le(RM.norm_sq(RotState.v(RM.RotGraph.n(G), rot_mat_step(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), s))),
         RM.norm_sq(RotState.v(RM.RotGraph.n(G), s))):
  match s:
    case MkRotState{+v, +hv}: RM.rot_W_contraction(~G, v, hv)

def rot_iter_contraction(~G: RM.RotGraph, +k: Nat, +s: RotState<RM.RotGraph.n(G)>) ->
  B.Q.le(RM.norm_sq(RotState.v(RM.RotGraph.n(G), rot_mat_iter(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), k, s))),
         RM.norm_sq(RotState.v(RM.RotGraph.n(G), s))):
  match k:
    case 0n: B.Q.le_refl(RM.norm_sq(RotState.v(RM.RotGraph.n(G), s)))
    case 1n+k1:
      +st = rot_mat_iter(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), k1, s)
      B.Q.le_trans(
        RM.norm_sq(RotState.v(RM.RotGraph.n(G), rot_mat_step(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), st))),
        RM.norm_sq(RotState.v(RM.RotGraph.n(G), st)), RM.norm_sq(RotState.v(RM.RotGraph.n(G), s)),
        rot_step_contraction(~G, st), rot_iter_contraction(~G, k1, s))

def rot_graph_to_equicat(~G: RM.RotGraph) -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj, _ => RotState<RM.RotGraph.n(G)>,
    _ => s => RM.norm_sq(RotState.v(RM.RotGraph.n(G), s)),
    _ => +s => RM.norm_sq_nonneg(RotState.v(RM.RotGraph.n(G), s)),
    _ => _ => Nat, _ => _ => k => s => rot_mat_iter(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), k, s),
    _ => 0n, _ => _ => _ => k2 => k1 => Nat.add(k2, k1),
    _ => _ => {==}, _ => _ => _ => +k2 => +k1 => +s => rot_mat_iter_add(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.hW_shape(G), k2, k1, s),
    _ => _ => +k => +s => rot_iter_contraction(~G, k, s)
  }

def rot_graph_to_flat_functor(~G: RM.RotGraph) -> EC.EquiFunctor<rot_graph_to_equicat(~G), rot_graph_to_zero_potential_equicat(~G)>:
  EC.EquiFunctor{
    A => A, _ => s => s, _ => _ => k => k, _ => _ => {==}, _ => _ => _ => _ => {==},
    _ => +s => RM.norm_sq_nonneg(RotState.v(RM.RotGraph.n(G), s))
  }

# --- 4. Bridge D: Lawvere ETCS Topos (`Topos.SetoidCat()`) & `UnificationFunctors` ---

type ToposEquiCatEmbedding is Type:
  MkToposEquiCatEmbedding{
    topos_equicat: EC.EquiCat,
    topos_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+s: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, s), B.Q.zero())
  }

def topos_embedded_in_equicat() -> ToposEquiCatEmbedding:
  MkToposEquiCatEmbedding{Topos.topos_to_zero_potential_equicat(), +A => +Bt => +f => +s => Topos.topos_arrow_zero_erasure(A, Bt, f, s)}

type UnificationFunctors is Type:
  MkUnificationFunctors{
    tc_to_graph: Ce.TwoComplex -> Gr.Graph,
    tc_to_graph_verts: @+tc: Ce.TwoComplex -> {Gr.graph_n(two_complex_to_graph(tc)) == Ce.TwoComplex.n_verts(tc) : Nat},
    tc_to_graph_edges: @+tc: Ce.TwoComplex -> {List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(tc))) == Ce.complex_edge_count(tc) : Nat},
    tc_to_graph_cfta_edges: @+tc: Ce.TwoComplex -> {CFTA.edge_count(two_complex_to_graph(tc)) == Ce.complex_edge_count(tc) : Nat},
    k4_bridge_ok:
      {(Gr.graph_n(two_complex_to_graph(Ce.complex_K4())),
        List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(Ce.complex_K4()))),
        Gr.vertex_volumes(two_complex_to_graph(Ce.complex_K4()))) ==
       (4n, 6n, List.replicate(B.Q, 4n, B.Q.three())) : Nat & Nat & List<&2, B.Q>},
    q3_bridge_ok:
      {(Gr.graph_n(two_complex_to_graph(Ce.complex_cube_Q3())),
        List.length(&2, Gr.Edge, Gr.graph_edges(two_complex_to_graph(Ce.complex_cube_Q3()))),
        Gr.vertex_volumes(two_complex_to_graph(Ce.complex_cube_Q3()))) ==
       (8n, 12n, List.replicate(B.Q, 8n, B.Q.three())) : Nat & Nat & List<&2, B.Q>},
    graph_to_equicat: Gr.Graph -> EC.EquiCat,
    graph_zero_erasure: @+g: Gr.Graph -> @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+p: GraphPath -> @+v: Nat ->
      B.Q.eq(EC.catErased(~graph_to_zero_potential_equicat(g), A, Bt, p, v), B.Q.zero()),
    tc_to_equicat: Ce.TwoComplex -> EC.EquiCat,
    tc_zero_erasure: @+tc: Ce.TwoComplex -> @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+p: GraphPath -> @+v: Nat ->
      B.Q.eq(EC.catErased(~two_complex_to_equicat(tc), A, Bt, p, v), B.Q.zero()),
    k4_transport_ok:
      {(EC.EquiCat.apply(two_complex_to_equicat(Ce.complex_K4()), EC.Star{}, EC.Star{}, GPStep{0n, GPId{}}, 0n),
        EC.EquiCat.apply(two_complex_to_equicat(Ce.complex_K4()), EC.Star{}, EC.Star{}, GPStep{0n, GPStep{0n, GPId{}}}, 0n)) ==
       (1n, 0n) : Nat & Nat},
    rot_to_equicat: RM.RotGraph -> EC.EquiCat,
    rot_mat_zero_erasure: @+n: Nat -> @+W: Vec.QMat() -> @+hW: Mat.mat_shape(n, n, W) ->
      @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+k: Nat -> @+s: RotState<n> ->
      B.Q.eq(EC.catErased(~rot_mat_to_zero_potential_equicat(n, W, hW), A, Bt, k, s), B.Q.zero()),
    topos_in_equicat: ToposEquiCatEmbedding
  }

def unification_functors() -> UnificationFunctors:
  MkUnificationFunctors{
    tc => two_complex_to_graph(tc), +tc => two_complex_to_graph_verts(tc),
    +tc => two_complex_to_graph_edge_count(tc), +tc => two_complex_to_graph_cfta_edge_count(tc),
    thm_K4_two_complex_to_graph(), thm_Q3_two_complex_to_graph(),
    +g => graph_to_zero_potential_equicat(g), +g => +A => +Bt => +p => +v => graph_equicat_zero_erasure(g, A, Bt, p, v),
    +tc => two_complex_to_equicat(tc), +tc => +A => +Bt => +p => +v => two_complex_equicat_zero_erasure(tc, A, Bt, p, v),
    thm_K4_equicat_transport(), G => rot_graph_embed(G),
    +n => +W => +hW => +A => +Bt => +k => +s => rot_mat_equicat_zero_erasure(n, W, hW, A, Bt, k, s),
    topos_embedded_in_equicat()
  }

# --- 5. Staged Fundamental Theorem of N (`FTNProvedSpine`, `FTNCore`, `FundamentalTheoremOfN`) ---

# Polymorphic terminal-object categoricity re-export for ANY `Topos.ExtCat`.
def ftn_terminal_iso_unique(~C: Topos.ExtCat, ~T1: Topos.HasTerminal<C>, ~T2: Topos.HasTerminal<C>) ->
  Topos.ExtIso<C, Topos.HasTerminal.One(C, T1), Topos.HasTerminal.One(C, T2)>:
  Topos.thm_terminal_iso_unique(~C, ~T1, ~T2)

type FTNProvedSpine is Type:
  MkFTNProvedSpine{
    # Pillar 1 — Arithmetic & Primes (Constructive FTA: Existence + Uniqueness)
    p1_nat_factorize: @+n: Nat -> N.PrimeFactorization<1n+n>,
    p1_nat_factorize_ge1: @+n: Nat -> N.NatLe(1n, n) -> N.PrimeFactorization<n>,
    p1_fta_unique: @+ps: List<&2, Nat> -> @+qs: List<&2, Nat> -> @+lo: Nat ->
      N.AllPrimes(ps) -> N.AllPrimes(qs) -> N.SortedLe(lo, ps) -> N.SortedLe(lo, qs) ->
      {N.list_prod(ps) == N.list_prod(qs) : Nat} -> {ps == qs : List<&2, Nat>},
    # Pillar 2 — Lawvere ETCS Elementary Topos Universality & Categoricity
    p2_etcs_topos_nno: Topos.ElementaryToposNNO<Topos.SetoidCat()>,
    p2_terminal_iso_unique: Topos.ExtIso<Topos.SetoidCat(),
      Topos.HasTerminal.One(Topos.SetoidCat(), Topos.setoid_term()),
      Topos.HasTerminal.One(Topos.SetoidCat(), Topos.setoid_term())>,
    p2_setoid_nno_addition: Topos.NNOAdditionCert<Topos.SetoidCat(), Topos.setoid_term(), Topos.setoid_prod(), Topos.setoid_nno()>,
    p2_topos_arrow_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+st: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, st), B.Q.zero()),
    # Pillar 3 — Full Peano omega-Soundness, omega-Completeness & Consistency
    p3_sentence_sound_and_complete: @+phi: OC.NNFForm ->
      B.PAnd<&0, &0, OC.SentenceProof(phi) -> OC.SentenceHolds(phi), OC.SentenceHolds(phi) -> OC.SentenceProof(phi)>,
    p3_omega_consistent: B.Not(OC.SentenceProof(OC.FFalse())),
    p3_omega_no_contradiction: @+env: List<&2, Nat> -> @+phi: OC.NNFForm ->
      B.Not(B.PAnd<&0, &0, OC.OmegaProof<env, phi>, OC.OmegaProof<env, OC.neg_form(phi)>>),
    p3_omega_cut: @+env: List<&2, Nat> -> @+phi: OC.NNFForm -> @+psi: OC.NNFForm ->
      OC.OmegaProof<env, phi> -> OC.OmegaProof<env, OC.FOr{OC.neg_form(phi), psi}> -> OC.OmegaProof<env, psi>,
    p3_omega_prime_factorization: @+m: Nat -> N.NatLe(1n, m) -> OC.OmegaPrimeFactorization<m>,
    # Pillar 4 — Category Axioms + Hurwitz Exclusion -> 1+3 Spacetime
    p4_hurwitz_dim_theorem: @+m: Nat -> N.NatLe(1n, m) -> H.HurwitzSystem<m> -> H.HurwitzDimAllowed(m),
    p4_category_forces_1_plus_3: ST.SpacetimeCert,
    p4_four_axis_annihilates_pure_spin: @+q: B.HQ -> @+p: B.PosQ -> @+v: B.HQ -> @+hv: B.HQ.is_pure(v) ->
      B.HQ.eq(S.four_axis_shell_sum(q, p, v), B.HQ.zero()),
    # Pillar 5 — 3D Matter -> 2-Categories, Curvature FTA, Lichnerowicz & Bochner 2-Cell Gap
    p5_naturality_curvature: @+s: B.PosQ -> @+w_rect: B.PosQ -> Ce.NaturalityCurvatureCert<s, w_rect>,
    p5_forman_1d_terminates_prime: @+gr: Gr.Graph -> CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_1d, gr)),
    p5_forman_2d_terminates_prime: @+gr: Gr.Graph -> CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_2d, gr)),
    p5_forman_1d_confluent: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> -> @+gr: Gr.Graph -> @+pr1: Gr.Graph -> @+pr2: Gr.Graph ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr1, t1) -> CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr2, t2) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr1) -> CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr2) -> {pr1 == pr2 : Gr.Graph},
    p5_k4_lichnerowicz_universal: @+f: CFTA.Vec4 -> @+mu: B.Q -> B.Q.pos(CFTA.lip_K4(f)) ->
      CFTA.Vec4Eq(CFTA.P_K4(f), CFTA.scale_V4(B.Q.sub(B.Q.one(), mu), f)) -> B.Q.le(B.Q.two_thirds(), mu),
    p5_k4_curvature_forces_mitosis: @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) -> B.Q.le(B.Q.nine_halves(), bt) ->
      B.Q.le(B.Q.mul(B.Q.four_thirds(), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)),
    p5_bochner_uniform_floor: @+m: Nat -> @+Mm: Vec.QMat() -> @+kap: B.Q -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      Boch.AllFormanGe<Mm, kap> -> B.Q.le(B.Q.mul(kap, Vec.qdot(alpha, alpha)), Boch.quad_form(Mm, alpha)),
    p5_k4_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 6n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_chain()), alpha)) -> Vec.AllZero(alpha),
    p5_k4_spectral_gap_ge_four: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 4n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.four(), mu),
    p5_q3_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 12n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_cube_Q3_chain()), alpha)) -> Vec.AllZero(alpha),
    p5_q3_spectral_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_cube_Q3_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.two(), mu),
    p5_k4_prism_h1_vanishes: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 16n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_prism_full_chain()), alpha)) -> Vec.AllZero(alpha),
    p5_k4_prism_spectral_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_prism_full_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.two(), mu),
    # Pillar 6 — Space-Time Coupling, Growing RG Fixed Point & Anti-Vacuity Countermodels
    p6_global_clock_preserves_prime: @+sc: B.Q -> @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q -> B.Q.pos(sc) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)) ->
      B.Q.le(M.spatial_unified_cost(B.Q.mul(sc, a), B.Q.mul(sc, b)), M.spatial_mitosis_cost(B.Q.mul(sc, a), B.Q.mul(sc, b), B.Q.mul(sc, wc), bt)),
    p6_async_desync_catalyzes: @+d: B.PosQ -> @+g0: B.PosQ -> @+x: B.PosQ -> @+y: B.PosQ ->
      B.Q.lt(B.Q.of_posq(g0), B.Q.of_posq(d)) -> B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y))) ->
      B.Q.lt(STC.beta_async(d, g0, x, y), STC.beta_sync(d, g0)),
    p6_k4_t7_t5_fuses_at_five: B.Q.le(
      M.spatial_unified_cost(STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth())),
      M.spatial_mitosis_cost(STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_w(B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()), B.Q.five())),
    p6_hurwitz_t3_core_continuum_gap: Sc.HasUniformContinuumGap(STC.hurwitz_T3_core_tower()),
    p6_k4_rg_uniform_gap: @+r: B.Q -> @+hr: B.Q.pos(r) -> Sc.HasUniformContinuumGap(RG.k4_rg_tower(r, hr)),
    p6_k4_additive_no_continuum_gap: @+c: B.Q -> @+hc: B.Q.pos(c) -> B.Not(Sc.HasUniformContinuumGap(RG.k4_additive_tower(c, hc))),
    p6_barrier3_countermodel: B.PEx<&0, &0, Sc.ScaleTower,
      T => B.PAnd<&0, &0, Sc.HasAllFiniteGaps(T), B.Not(Sc.HasUniformContinuumGap(T))>>,
    p6_no_2cells_impossible: @+s: B.PosQ -> B.Not(B.PAnd<&2, &2, B.Q.pos(Ce.ric_no2_int(s)), B.Q.pos(Ce.ric_no2_bridge(s))>),
    p6_hurwitz_rules_out_dim6: H.HurwitzSystem<6n> -> Empty
  }

def ftn_proved_spine() -> FTNProvedSpine:
  MkFTNProvedSpine{
    +n => N.nat_factorize(1n+n, B.ExIntro{n, {==}}),
    +n => hpos => N.nat_factorize(n, hpos),
    +ps => +qs => +lo => +hps => +hqs => +sps => +sqs => heq => N.sorted_prime_factorization_unique(ps, qs, lo, hps, hqs, sps, sqs, heq),
    Topos.ton_etcs_topos_nno(),
    Topos.thm_terminal_iso_unique(~Topos.SetoidCat(), ~Topos.setoid_term(), ~Topos.setoid_term()),
    Topos.thm_setoid_nno_addition(),
    +A => +Bt => +f => +st => Topos.topos_arrow_zero_erasure(A, Bt, f, st),
    +phi => OC.sentence_sound_and_complete(phi),
    OC.omega_consistent(),
    +env => +phi => OC.omega_no_contradiction(env, phi),
    +env => +phi => +psi => dphi => dimp => OC.omega_cut(env, phi, psi, dphi, dimp),
    +m => hpos => OC.omega_thm_prime_factorization(m, hpos),
    +m => hpos => sys => H.hurwitz_dimension_theorem(m, hpos, sys),
    ST.category_forces_1_plus_3_spacetime(),
    +q => +p => +v => +hv => S.four_axis_shell_annihilates_pure_spin(q, p, v, hv),
    +s => +w_rect => Ce.naturality_curvature_unification(s, w_rect),
    +gr => CFTA.forman_1d_terminates_prime(gr),
    +gr => CFTA.forman_2d_terminates_prime(gr),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_1d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    +f => +mu => hlip => heig => CFTA.k4_lichnerowicz_universal(f, mu, hlip, heig),
    +a => +b => +wc => +bt => hns => +hb => hgap => CFTA.k4_curvature_forces_mitosis_prime(a, b, wc, bt, hns, hb, hgap),
    +m => +Mm => +kap => +alpha => +hsh => hsym => +hlen => hcurv => Boch.bochner_uniform_floor(m, Mm, kap, alpha, hsh, hsym, hlen, hcurv),
    +alpha => hlen => hharm => Boch.K4_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_spectral_gap_ge_four(f, mu, hflen, hmp, hfp, heig),
    +alpha => hlen => hharm => Boch.Q3_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.Q3_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +alpha => hlen => hharm => Boch.K4_prism_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_prism_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +sc => +a => +b => +wc => +bt => hsc => hpr => STC.global_clock_preserves_prime(sc, a, b, wc, bt, hsc, hpr),
    +d => +g0 => +x => +y => hsub => hne => STC.async_desync_catalyzes_fusion(d, g0, x, y, hsub, hne),
    STC.K4_T7_T5_fuses_at_beta_five(),
    STC.hurwitz_T3_core_tower_has_continuum_gap(),
    +r => +hr => RG.k4_rg_has_uniform_gap(r, hr),
    +c => +hc => RG.k4_additive_tower_no_continuum_gap(c, hc),
    Sc.barrier3_finite_gaps_do_not_imply_continuum_gap(),
    +s => Ce.no_2cells_impossible_to_fuse(s),
    sys => H.hurwitz_rules_out_dim6(sys)
  }

# --- 6. Explicit 7-Step Deductive Forcing Spine (`DeductiveForcingSpine`) ---

# Step 1 helpers: minimal dissipative `EquiCat` witness (`True` -> `False` drops
# potential `1 -> 0`) + polymorphic Arrow of Time over ANY `EC.EquiCat`.
def arrow_phi(b: Bool) -> B.Q:
  match b:
    case True{}: B.Q.one()
    case False{}: B.Q.zero()

def arrow_phi_nonneg(b: Bool) -> B.Q.nonneg(arrow_phi(b)):
  match b:
    case True{}: B.Q.le_of_dec(B.Q.zero(), B.Q.one(), {==})
    case False{}: B.Q.le_refl(B.Q.zero())

def arrow_apply(h: Bool, s: Bool) -> Bool:
  match h:
    case False{}: s
    case True{}: False{}

def arrow_comp_apply(g: Bool, f: Bool, s: Bool) ->
  {arrow_apply(Bool.or(g, f), s) == arrow_apply(g, arrow_apply(f, s)) : Bool}:
  match g f s:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def arrow_no_free_lunch(f: Bool, s: Bool) -> B.Q.le(arrow_phi(arrow_apply(f, s)), arrow_phi(s)):
  match f s:
    case False{} False{}: B.Q.le_refl(B.Q.zero())
    case False{} True{}: B.Q.le_refl(B.Q.one())
    case True{} False{}: B.Q.le_refl(B.Q.zero())
    case True{} True{}: B.Q.le_of_dec(B.Q.zero(), B.Q.one(), {==})

def dissipative_arrow_equicat() -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj, _ => Bool, _ => b => arrow_phi(b), _ => b => arrow_phi_nonneg(b),
    _ => _ => Bool, _ => _ => h => s => arrow_apply(h, s),
    _ => False{}, _ => _ => _ => g => f => Bool.or(g, f),
    _ => _ => {==}, _ => _ => _ => g => f => s => arrow_comp_apply(g, f, s),
    _ => _ => f => s => arrow_no_free_lunch(f, s)
  }

def step1_collapse_has_no_inverse() ->
  B.Not(B.PEx<&2, &1, EC.EquiCat.Hom(dissipative_arrow_equicat(), EC.Star{}, EC.Star{}),
    g => @x: EC.EquiCat.State(dissipative_arrow_equicat(), EC.Star{}) ->
      {EC.EquiCat.apply(dissipative_arrow_equicat(), EC.Star{}, EC.Star{}, g,
        EC.EquiCat.apply(dissipative_arrow_equicat(), EC.Star{}, EC.Star{}, True{}, x)) == x : Bool}>):
  EC.strict_erasure_forbids_inverse(~dissipative_arrow_equicat(), EC.Star{}, EC.Star{}, True{}, True{},
    B.Q.lt_of_dec(B.Q.zero(), B.Q.one(), {==}))

# Polymorphic Step 1 forcing theorem across ANY `EC.EquiCat`:
def step1_equicat_arrow_of_time(~C: EC.EquiCat) ->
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
  B.AndIntro{
    +A => +Bt => +f => +s => EC.catErased_nonneg(~C, A, Bt, f, s),
    B.AndIntro{
      +A => +Bt => +D => +g => +f => +s => EC.erasure_comp_additive(~C, A, Bt, D, g, f, s),
      B.AndIntro{
        +A => +Bt => E => +s => EC.iso_forces_zero_erasure(~C, A, Bt, E, s),
        +A => +Bt => +f => +s => hDrop => EC.strict_erasure_forbids_inverse(~C, A, Bt, f, s, hDrop)
      }
    }
  }

type Step1EquilibriumArrow is Type:
  MkStep1EquilibriumArrow{
    dissipative_erasure_nonneg: @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+f: Bool -> @+s: Bool ->
      B.Q.nonneg(EC.catErased(~dissipative_arrow_equicat(), A, Bt, f, s)),
    dissipative_erasure_additive: @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+D: EC.OneObj -> @+g: Bool -> @+f: Bool -> @+s: Bool ->
      B.Q.eq(EC.catErased(~dissipative_arrow_equicat(), A, D, Bool.or(g, f), s),
        B.Q.add(EC.catErased(~dissipative_arrow_equicat(), A, Bt, f, s),
          EC.catErased(~dissipative_arrow_equicat(), Bt, D, g, arrow_apply(f, s)))),
    dissipative_iso_zero_erasure: @+A: EC.OneObj -> @+Bt: EC.OneObj ->
      @E: EC.EquiIso<dissipative_arrow_equicat(), A, Bt> -> @+s: Bool ->
      B.Q.eq(EC.catErased(~dissipative_arrow_equicat(), A, Bt, EC.EquiIso.fwd(dissipative_arrow_equicat(), A, Bt, E), s), B.Q.zero()),
    dissipative_strict_erasure_no_inv: @+A: EC.OneObj -> @+Bt: EC.OneObj -> @+f: Bool -> @+s: Bool ->
      B.Q.lt(arrow_phi(arrow_apply(f, s)), arrow_phi(s)) ->
      B.Not(B.PEx<&2, &1, Bool, g => @x: Bool -> {arrow_apply(g, arrow_apply(f, x)) == x : Bool}>),
    strict_drop_witness_no_inverse:
      B.Not(B.PEx<&2, &1, Bool, g => @x: Bool -> {arrow_apply(g, arrow_apply(True{}, x)) == x : Bool}>),
    reversible_topos_iso_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj ->
      @E: EC.EquiIso<Topos.topos_to_zero_potential_equicat(), A, Bt> -> @+s: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt,
        EC.EquiIso.fwd(Topos.topos_to_zero_potential_equicat(), A, Bt, E), s), B.Q.zero()),
    reversible_topos_strict_no_inv: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+s: EC.OneObj ->
      B.Q.lt(EC.EquiCat.phi(Topos.topos_to_zero_potential_equicat(), Bt, EC.EquiCat.apply(Topos.topos_to_zero_potential_equicat(), A, Bt, f, s)),
             EC.EquiCat.phi(Topos.topos_to_zero_potential_equicat(), A, s)) ->
      B.Not(B.PEx<&2, &1, Topos.THom<Bt, A>,
        g => @x: EC.OneObj -> {EC.EquiCat.apply(Topos.topos_to_zero_potential_equicat(), Bt, A, g,
          EC.EquiCat.apply(Topos.topos_to_zero_potential_equicat(), A, Bt, f, x)) == x : EC.OneObj}>),
    reversible_topos_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+st: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, st), B.Q.zero())
  }

def step1_equilibrium_arrow() -> Step1EquilibriumArrow:
  MkStep1EquilibriumArrow{
    +A => +Bt => +f => +s => EC.catErased_nonneg(~dissipative_arrow_equicat(), A, Bt, f, s),
    +A => +Bt => +D => +g => +f => +s => EC.erasure_comp_additive(~dissipative_arrow_equicat(), A, Bt, D, g, f, s),
    +A => +Bt => E => +s => EC.iso_forces_zero_erasure(~dissipative_arrow_equicat(), A, Bt, E, s),
    +A => +Bt => +f => +s => hDrop => EC.strict_erasure_forbids_inverse(~dissipative_arrow_equicat(), A, Bt, f, s, hDrop),
    step1_collapse_has_no_inverse(),
    +A => +Bt => E => +s => EC.iso_forces_zero_erasure(~Topos.topos_to_zero_potential_equicat(), A, Bt, E, s),
    +A => +Bt => +f => +s => hDrop => EC.strict_erasure_forbids_inverse(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, s, hDrop),
    +A => +Bt => +f => +st => Topos.topos_arrow_zero_erasure(A, Bt, f, st)
  }

# Step 2: Category Associativity + Normed Non-Commutative Motion -> Unique 4D Quaternions
type Step2Hurwitz4DForcing is Type:
  MkStep2Hurwitz4DForcing{
    hurwitz_dim_restriction: @+m: Nat -> N.NatLe(1n, m) -> H.HurwitzSystem<m> -> H.HurwitzDimAllowed(m),
    hurwitz_dim6_excluded: H.HurwitzSystem<6n> -> Empty,
    spacetime_algebra_cert: ST.SpacetimeCert,
    dim1_eliminated_commutative: @+a: B.Q -> @+b: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.mul(a, b), B.Q.mul(b, a)), B.Q.zero()),
    dim2_eliminated_commutative: @+z1: ST.C2 -> @+z2: ST.C2 ->
      ST.C2.eq(ST.C2.sub(ST.C2.mul(z1, z2), ST.C2.mul(z2, z1)), ST.C2.zero()),
    dim8_eliminated_non_associative:
      B.Not(ST.O8.eq(ST.O8.mul(ST.O8.mul(ST.o_e1(), ST.o_e2()), ST.o_e4()),
                     ST.O8.mul(ST.o_e1(), ST.O8.mul(ST.o_e2(), ST.o_e4())))),
    dim4_unique_quaternions:
      B.PAnd<&0, &0,
        @+q1: B.HQ -> @+q2: B.HQ -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(q1, q2)), B.Q.mul(B.HQ.norm_sq(q1), B.HQ.norm_sq(q2))),
        B.PAnd<&0, &0,
          @+q1: B.HQ -> @+q2: B.HQ -> @+q3: B.HQ -> B.HQ.eq(B.HQ.mul(B.HQ.mul(q1, q2), q3), B.HQ.mul(q1, B.HQ.mul(q2, q3))),
          B.Not(B.HQ.eq(B.HQ.mul(B.HQ.i(), B.HQ.j()), B.HQ.mul(B.HQ.j(), B.HQ.i())))>>
  }

def step2_hurwitz_4d_forcing() -> Step2Hurwitz4DForcing:
  MkStep2Hurwitz4DForcing{
    +m => hpos => sys => H.hurwitz_dimension_theorem(m, hpos, sys),
    sys => H.hurwitz_rules_out_dim6(sys),
    ST.category_forces_1_plus_3_spacetime(),
    +a => +b => ST.dim1_comm_zero(a, b),
    +z1 => +z2 => ST.dim2_comm_zero(z1, z2),
    ST.dim8_not_associative(),
    B.AndIntro{
      +q1 => +q2 => ST.dim4_norm_mul(q1, q2),
      B.AndIntro{
        +q1 => +q2 => +q3 => ST.dim4_assoc(q1, q2, q3),
        ST.dim4_non_comm()
      }
    }
  }

# Step 3: 4-Axis Cancellation -> Forced 4 -> 1+3 Time + Space Split
def step3_broken_1_plus_3_nonzero_spectrum() -> B.Not(B.Q.eq(S.compass_eig(S.q_prime3(), S.p_three()), B.Q.zero())):
  heq =>
    B.Q.lt_not_le(
      S.compass_eig(S.q_prime3(), S.p_three()),
      B.Q.zero(),
      B.Q.lt_rw(B.Q.neg_third(), S.compass_eig(S.q_prime3(), S.p_three()), B.Q.zero(), B.Q.zero(),
        B.Q.eq_sym(S.compass_eig(S.q_prime3(), S.p_three()), B.Q.neg_third(), S.compass_eig_T3()),
        B.Q.eq_refl(B.Q.zero()),
        B.Q.lt_of_dec(B.Q.neg_third(), B.Q.zero(), {==})),
      B.Q.le_of_eq(B.Q.zero(), S.compass_eig(S.q_prime3(), S.p_three()),
        B.Q.eq_sym(S.compass_eig(S.q_prime3(), S.p_three()), B.Q.zero(), heq)))

type Step3SpacetimeSplitForcing is Type:
  MkStep3SpacetimeSplitForcing{
    four_axis_eig_num_cancels: @+q: B.HQ -> B.Q.eq(S.four_axis_eig_num_sum(q), B.Q.zero()),
    four_axis_eig_cancels: @+q: B.HQ -> @+p: B.PosQ -> B.Q.eq(S.four_axis_eig_sum(q, p), B.Q.zero()),
    four_axis_annihilates_pure_spin: @+q: B.HQ -> @+p: B.PosQ -> @+v: B.HQ -> @+hv: B.HQ.is_pure(v) ->
      B.HQ.eq(S.four_axis_shell_sum(q, p, v), B.HQ.zero()),
    broken_1_plus_3_nonzero_spectrum: B.Not(B.Q.eq(S.compass_eig(S.q_prime3(), S.p_three()), B.Q.zero()))
  }

def step3_spacetime_split_forcing() -> Step3SpacetimeSplitForcing:
  MkStep3SpacetimeSplitForcing{
    +q => S.four_axis_eig_num_zero(q),
    +q => +p => S.four_axis_eig_zero(q, p),
    +q => +p => +v => +hv => S.four_axis_shell_annihilates_pure_spin(q, p, v, hv),
    step3_broken_1_plus_3_nonzero_spectrum()
  }

# Step 4: 1+3 Compass Shell -> Strict Contraction & Forced First Prime `T3` = `K4` Mitosis Birth
def step4_T3_gap_forces_K4_mitosis_prime(
  +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  +hbeta94: B.Q.le(B.Q.nine_fourths(), beta),
  hgap: B.Q.le(B.Q.mul(S.compass_gap(S.q_prime3(), S.p_three()), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
               B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))
) -> B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +gT3 = S.compass_gap(S.q_prime3(), S.p_three())
  +hbeta_nn = B.Q.le_trans(B.Q.zero(), B.Q.nine_fourths(), beta, B.Q.le_of_dec(B.Q.zero(), B.Q.nine_fourths(), {==}), hbeta94)
  +hgap_nn = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.four_thirds(), gT3,
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(gT3, B.Q.four_thirds(), S.compass_T3_gap_eq_four_thirds()),
    B.Q.le_of_dec(B.Q.zero(), B.Q.four_thirds(), {==}))
  +hthresh = B.Q.le_rw(B.Q.mul(B.Q.nine_fourths(), gT3), B.Q.three(), B.Q.mul(beta, gT3), B.Q.mul(beta, gT3),
    S.compass_T3_birth_equals_K4_tetrahedron(), B.Q.eq_refl(B.Q.mul(beta, gT3)),
    B.Q.le_mul_nonneg(B.Q.nine_fourths(), beta, gT3, hbeta94, hgap_nn))
  M.spectral_gap_forces_prime(vA, vB, wCut, beta, gT3, hns_nn, hbeta_nn, hgap, hthresh)

type Step4CompassT3K4Forcing is Type:
  MkStep4CompassT3K4Forcing{
    compass_exact_eigenvalue: @+q: B.HQ -> @+p: B.PosQ -> @+v: B.HQ -> B.HQ.is_pure(v) ->
      B.HQ.eq(S.compass_shell(q, p, v), B.HQ.scale(S.compass_eig(q, p), v)),
    compass_gap_exact: @+q: B.HQ -> @+p: B.PosQ -> B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p)) ->
      B.Q.eq(S.compass_gap(q, p), B.Q.mul(B.Q.mul(S.qFour(), S.pure_norm_sq(q)), B.Q.inv_posq(B.PosQ.mul(S.qThreePos(), p)))),
    compass_non_scalar_strict_contraction: @+q: B.HQ -> @+p: B.PosQ ->
      B.Q.eq(B.HQ.norm_sq(q), B.Q.of_posq(p)) -> B.Q.pos(S.pure_norm_sq(q)) ->
      B.PAnd<&2, &2, B.Q.le(B.Q.neg_third(), S.compass_eig(q, p)), B.Q.lt(S.compass_eig(q, p), B.Q.one())>,
    t3_gap_eq_four_thirds: B.Q.eq(S.compass_gap(S.q_prime3(), S.p_three()), B.Q.four_thirds()),
    t3_birth_equals_k4_threshold: B.Q.eq(B.Q.mul(B.Q.nine_fourths(), S.compass_gap(S.q_prime3(), S.p_three())), B.Q.three()),
    spectral_gap_forces_prime: @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q -> @+mu: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) -> B.Q.nonneg(beta) ->
      B.Q.le(B.Q.mul(mu, B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
      B.Q.le(B.Q.three(), B.Q.mul(beta, mu)) ->
      B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)),
    t3_threshold_forces_k4_mitosis_prime: @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) ->
      B.Q.le(B.Q.nine_fourths(), beta) ->
      B.Q.le(B.Q.mul(S.compass_gap(S.q_prime3(), S.p_three()), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
             B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
      B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))
  }

def step4_compass_t3_k4_forcing() -> Step4CompassT3K4Forcing:
  MkStep4CompassT3K4Forcing{
    +q => +p => +v => hv => S.compass_shell_exact_eigenvalue(q, p, v, hv),
    +q => +p => hp => S.compass_gap_exact(q, p, hp),
    +q => +p => +hp => hns => B.AndIntro{S.compass_eig_ge_neg_third(q, p, hp), S.compass_eig_lt_one_of_non_scalar(q, p, hp, hns)},
    S.compass_T3_gap_eq_four_thirds(),
    S.compass_T3_birth_equals_K4_tetrahedron(),
    +vA => +vB => +wCut => +beta => +mu => hns => hbn => hgap => hth => M.spectral_gap_forces_prime(vA, vB, wCut, beta, mu, hns, hbn, hgap, hth),
    +vA => +vB => +wCut => +beta => hns => +hb => hgap => step4_T3_gap_forces_K4_mitosis_prime(vA, vB, wCut, beta, hns, hb, hgap)
  }

# Step 5: 2-Cell Naturality -> Forman Bochner Spectral Gaps & Curvature-Flow Prime Decomposition
def nat_is_eq_comm(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+a1 1n+b1: nat_is_eq_comm(a1, b1)

def bool_or_true_cases(-P: Type, +a: Bool, +b: Bool, h: {Bool.or(a, b) == True{} : Bool},
  ha: {a == True{} : Bool} -> P, hb: {b == True{} : Bool} -> P) -> P:
  match a h:
    case True{} _: ha({==})
    case False{} h0: hb(h0)

def is_neg_self_loop(+g: Gr.Graph, e: Gr.Edge) -> Bool:
  match e:
    case Gr.Edge{u, v, _}: Nat.is_eq(u, v)

def self_loop_perm6_iso_inv.go(+u1: Nat, +v1: Nat, +u2: Nat, +v2: Nat,
  hm: {CFTA.edge_connects(u2, v2, CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)) == True{} : Bool}) ->
  {Nat.is_eq(u1, v1) == Nat.is_eq(u2, v2) : Bool}:
  +hbij = CFTA.bijection_preserves_nat_eq(~CFTA.perm6_fwd, ~CFTA.perm6_bwd, ~CFTA.perm6_bwd_fwd, u1, v1)
  bool_or_true_cases({Nat.is_eq(u1, v1) == Nat.is_eq(u2, v2) : Bool},
    Bool.and(Nat.is_eq(u2, CFTA.perm6_fwd(u1)), Nat.is_eq(v2, CFTA.perm6_fwd(v1))),
    Bool.and(Nat.is_eq(u2, CFTA.perm6_fwd(v1)), Nat.is_eq(v2, CFTA.perm6_fwd(u1))),
    hm,
    +h1 => (
      +hu = N.nat_is_eq_sound(u2, CFTA.perm6_fwd(u1), B.Bool.and_left(Nat.is_eq(u2, CFTA.perm6_fwd(u1)), Nat.is_eq(v2, CFTA.perm6_fwd(v1)), h1))
      +hv = N.nat_is_eq_sound(v2, CFTA.perm6_fwd(v1), B.Bool.and_right(Nat.is_eq(u2, CFTA.perm6_fwd(u1)), Nat.is_eq(v2, CFTA.perm6_fwd(v1)), h1))
      Equal.trans(Bool, Nat.is_eq(u1, v1), Nat.is_eq(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)), Nat.is_eq(u2, v2),
        Equal.sym(Bool, Nat.is_eq(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)), Nat.is_eq(u1, v1), hbij),
        Equal.trans(Bool, Nat.is_eq(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)), Nat.is_eq(u2, CFTA.perm6_fwd(v1)), Nat.is_eq(u2, v2),
          Equal.cong(Nat, Bool, t => Nat.is_eq(t, CFTA.perm6_fwd(v1)), CFTA.perm6_fwd(u1), u2, Equal.sym(Nat, u2, CFTA.perm6_fwd(u1), hu)),
          Equal.cong(Nat, Bool, t => Nat.is_eq(u2, t), CFTA.perm6_fwd(v1), v2, Equal.sym(Nat, v2, CFTA.perm6_fwd(v1), hv))))
    ),
    +h2 => (
      +hu = N.nat_is_eq_sound(u2, CFTA.perm6_fwd(v1), B.Bool.and_left(Nat.is_eq(u2, CFTA.perm6_fwd(v1)), Nat.is_eq(v2, CFTA.perm6_fwd(u1)), h2))
      +hv = N.nat_is_eq_sound(v2, CFTA.perm6_fwd(u1), B.Bool.and_right(Nat.is_eq(u2, CFTA.perm6_fwd(v1)), Nat.is_eq(v2, CFTA.perm6_fwd(u1)), h2))
      Equal.trans(Bool, Nat.is_eq(u1, v1), Nat.is_eq(CFTA.perm6_fwd(v1), CFTA.perm6_fwd(u1)), Nat.is_eq(u2, v2),
        Equal.trans(Bool, Nat.is_eq(u1, v1), Nat.is_eq(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)), Nat.is_eq(CFTA.perm6_fwd(v1), CFTA.perm6_fwd(u1)),
          Equal.sym(Bool, Nat.is_eq(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1)), Nat.is_eq(u1, v1), hbij),
          nat_is_eq_comm(CFTA.perm6_fwd(u1), CFTA.perm6_fwd(v1))),
        Equal.trans(Bool, Nat.is_eq(CFTA.perm6_fwd(v1), CFTA.perm6_fwd(u1)), Nat.is_eq(u2, CFTA.perm6_fwd(u1)), Nat.is_eq(u2, v2),
          Equal.cong(Nat, Bool, t => Nat.is_eq(t, CFTA.perm6_fwd(u1)), CFTA.perm6_fwd(v1), u2, Equal.sym(Nat, u2, CFTA.perm6_fwd(v1), hu)),
          Equal.cong(Nat, Bool, t => Nat.is_eq(u2, t), CFTA.perm6_fwd(u1), v2, Equal.sym(Nat, v2, CFTA.perm6_fwd(u1), hv))))
    ))

def self_loop_perm6_iso_inv(+g1: Gr.Graph, +g2: Gr.Graph, iso: CFTA.GraphEdgeIso(~CFTA.perm6_fwd, g1, g2),
  +e1: Gr.Edge, +e2: Gr.Edge, hin1: CFTA.EdgeIn(e1, Gr.graph_edges(g1)), hin2: CFTA.EdgeIn(e2, Gr.graph_edges(g2)),
  hm: CFTA.EdgesMatch(~CFTA.perm6_fwd, e1, e2)) -> {is_neg_self_loop(g1, e1) == is_neg_self_loop(g2, e2) : Bool}:
  match e1 e2 hm:
    case Gr.Edge{+u1, +v1, _} Gr.Edge{+u2, +v2, _} hm0:
      self_loop_perm6_iso_inv.go(u1, v1, u2, v2, hm0)

def step5_k4_bochner_forces_mitosis_prime(
  +f: Vec.QVec(), +mu: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  +hflen: {Vec.qvec_len(f) == 4n : Nat},
  +hmu_pos: B.Q.pos(mu), +hf_pos: B.Q.pos(Vec.qdot(f, f)),
  +heig: Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_chain()), f), Vec.qvec_scale(mu, f)),
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  +hbeta_nn: B.Q.nonneg(beta),
  hgap: B.Q.le(B.Q.mul(B.Q.div_posq(mu, B.PosQ.three()), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
               B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hthresh: B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(B.PosQ.three())), B.Q.mul(beta, B.Q.four()))
) -> B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  Boch.two_cell_regular_mitosis_prime(
    ~Boch.complex_K4_chain(), B.PosQ.three(), B.Q.four(), f, mu, vA, vB, wCut, beta,
    Boch.all_forman_ge_of_eq(Boch.hodge_Delta1(~Boch.complex_K4_chain()), B.Q.four(), Boch.K4_all_curv_eq_four()),
    hflen, hmu_pos, hf_pos, heig, hns_nn, hbeta_nn, hgap, hthresh)

# Polymorphic Step 5 forcing theorems across ANY `ChainComplex2D`, `MarkovSpace`, & iso-invariant curvature flow:
def step5_bochner_2cell_forcing(~CK: Boch.ChainComplex2D) ->
  B.PAnd<&0, &0,
    @+kap: B.Q -> @+alpha: Vec.QVec() -> B.Q.pos(kap) -> Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
      {Vec.qvec_len(alpha) == Boch.ChainComplex2D.nE(CK) : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~CK), alpha)) -> Vec.AllZero(alpha),
    B.PAnd<&0, &0,
      @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q -> Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> ->
        {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
        Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Vec.qvec_scale(mu, f)) -> B.Q.le(kap, mu),
      @+d: B.PosQ -> @+kap: B.Q -> @+f: Vec.QVec() -> @+mu: B.Q -> @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
        Boch.AllFormanGe<Boch.hodge_Delta1(~CK), kap> -> {Vec.qvec_len(f) == Boch.ChainComplex2D.nV(CK) : Nat} ->
        B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
        Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~CK), f), Vec.qvec_scale(mu, f)) ->
        B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) -> B.Q.nonneg(bt) ->
        B.Q.le(B.Q.mul(B.Q.div_posq(mu, d), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
        B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(d)), B.Q.mul(bt, kap)) ->
        B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt))>>:
  B.AndIntro{
    +kap => +alpha => hkap => hcurv => hlen => hharm => Boch.hodge_cohomology_vanishing(~CK, kap, alpha, hkap, hcurv, hlen, hharm),
    B.AndIntro{
      +kap => +f => +mu => hcurv => +hflen => +hmp => +hfp => +heig =>
        Boch.two_cell_bochner_spectral_gap(~CK, kap, f, mu, hcurv, hflen, hmp, hfp, heig),
      +d => +kap => +f => +mu => +a => +b => +wc => +bt => hcurv => +hflen => +hmp => +hfp => +heig => hns => +hb => hgap => hth =>
        Boch.two_cell_regular_mitosis_prime(~CK, d, kap, f, mu, a, b, wc, bt, hcurv, hflen, hmp, hfp, heig, hns, hb, hgap, hth)
    }
  }

def step5_ricci_flow_iso_uniqueness(
  ~is_neg: @+g: Gr.Graph -> Gr.Edge -> Bool,
  ~fwd: Nat -> Nat, ~bwd: Nat -> Nat,
  ~hinv: CFTA.IsoInvariantCurv(~is_neg, ~fwd)
) ->
  @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> ->
  @+g1: Gr.Graph -> @+g2: Gr.Graph -> @+p1: Gr.Graph -> @+p2: Gr.Graph ->
  CFTA.GraphIso(~fwd, ~bwd, g1, g2) ->
  CFTA.ValidWaveTrace(~is_neg, g1, p1, t1) -> CFTA.ValidWaveTrace(~is_neg, g2, p2, t2) ->
  CFTA.is_curv_prime(~is_neg, p1) -> CFTA.is_curv_prime(~is_neg, p2) ->
  CFTA.GraphIso(~fwd, ~bwd, p1, p2):
  t1 => t2 => +g1 => +g2 => +p1 => +p2 => iso => hv1 => hv2 => hp1 => hp2 =>
    CFTA.ricci_flow_unique_up_to_iso(~is_neg, ~fwd, ~bwd, ~hinv, t1, t2, g1, g2, p1, p2, iso, hv1, hv2, hp1, hp2)

def step5_lichnerowicz_forcing(~MS: CFTA.MarkovSpace) ->
  B.PAnd<&0, &0,
    @+f: CFTA.MarkovSpace.Fn(MS) -> @+kappa: B.Q -> @+mu: B.Q ->
      CFTA.HasOllivierCurvature<MS, kappa> -> B.Q.pos(CFTA.MarkovSpace.lip(MS, f)) ->
      CFTA.MarkovSpace.eqv(MS, CFTA.MarkovSpace.P(MS, f), CFTA.MarkovSpace.scale(MS, B.Q.sub(B.Q.one(), mu), f)) ->
      B.Q.le(kappa, mu),
    @+f: CFTA.MarkovSpace.Fn(MS) -> @+kappa: B.Q -> @+mu: B.Q ->
      @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
      CFTA.HasOllivierCurvature<MS, kappa> -> B.Q.pos(CFTA.MarkovSpace.lip(MS, f)) ->
      CFTA.MarkovSpace.eqv(MS, CFTA.MarkovSpace.P(MS, f), CFTA.MarkovSpace.scale(MS, B.Q.sub(B.Q.one(), mu), f)) ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) -> @+hbeta_nn: B.Q.nonneg(beta) ->
      B.Q.le(B.Q.mul(mu, B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
      B.Q.le(B.Q.three(), B.Q.mul(beta, kappa)) ->
      B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))>:
  B.AndIntro{
    +f => +kappa => +mu => hcurv => hlip => heig =>
      CFTA.discrete_lichnerowicz_theorem(~MS, f, kappa, mu, hcurv, hlip, heig),
    +f => +kappa => +mu => +vA => +vB => +wCut => +beta => hcurv => hlip => heig => hns => +hb => hgap => hct =>
      CFTA.positive_curvature_forces_mitosis_prime(~MS, f, kappa, mu, vA, vB, wCut, beta, hcurv, hlip, heig, hns, hb, hgap, hct)
  }

type Step5TwoCellBochnerFlow is Type:
  MkStep5TwoCellBochnerFlow{
    naturality_curvature: @+s: B.PosQ -> @+w_rect: B.PosQ -> Ce.NaturalityCurvatureCert<s, w_rect>,
    no_2cells_fails: @+s: B.PosQ -> B.Not(B.PAnd<&2, &2, B.Q.pos(Ce.ric_no2_int(s)), B.Q.pos(Ce.ric_no2_bridge(s))>),
    bochner_uniform_floor: @+m: Nat -> @+Mm: Vec.QMat() -> @+kap: B.Q -> @+alpha: Vec.QVec() ->
      Mat.mat_shape(m, m, Mm) -> Mat.mat_eq(Mat.mat_transpose(m, Mm), Mm) -> {Vec.qvec_len(alpha) == m : Nat} ->
      Boch.AllFormanGe<Mm, kap> -> B.Q.le(B.Q.mul(kap, Vec.qdot(alpha, alpha)), Boch.quad_form(Mm, alpha)),
    k4_bochner_h1_zero: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 6n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_chain()), alpha)) -> Vec.AllZero(alpha),
    k4_bochner_gap_ge_four: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 4n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.four(), mu),
    k4_bochner_forces_mitosis_prime: @+f: Vec.QVec() -> @+mu: B.Q -> @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
      {Vec.qvec_len(f) == 4n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_chain()), f), Vec.qvec_scale(mu, f)) ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) -> B.Q.nonneg(beta) ->
      B.Q.le(B.Q.mul(B.Q.div_posq(mu, B.PosQ.three()), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
             B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
      B.Q.le(B.Q.mul(B.Q.three(), B.Q.of_posq(B.PosQ.three())), B.Q.mul(beta, B.Q.four())) ->
      B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)),
    q3_bochner_h1_zero: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 12n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_cube_Q3_chain()), alpha)) -> Vec.AllZero(alpha),
    q3_bochner_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_cube_Q3_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.two(), mu),
    k4_prism_bochner_h1_zero: @+alpha: Vec.QVec() -> {Vec.qvec_len(alpha) == 16n : Nat} ->
      Vec.AllZero(Boch.mat_vec_mul(Boch.hodge_Delta1(~Boch.complex_K4_prism_full_chain()), alpha)) -> Vec.AllZero(alpha),
    k4_prism_bochner_gap_ge_two: @+f: Vec.QVec() -> @+mu: B.Q -> {Vec.qvec_len(f) == 8n : Nat} -> B.Q.pos(mu) -> B.Q.pos(Vec.qdot(f, f)) ->
      Vec.qvec_eq(Boch.mat_vec_mul(Boch.vertex_L0(~Boch.complex_K4_prism_full_chain()), f), Vec.qvec_scale(mu, f)) -> B.Q.le(B.Q.two(), mu),
    forman_1d_terminates_prime: @+gr: Gr.Graph -> CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_1d, gr)),
    forman_2d_terminates_prime: @+gr: Gr.Graph -> CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, CFTA.ricci_prime_of(~CFTA.is_neg_forman_2d, gr)),
    forman_1d_confluent: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> -> @+gr: Gr.Graph -> @+pr1: Gr.Graph -> @+pr2: Gr.Graph ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr1, t1) -> CFTA.ValidWaveTrace(~CFTA.is_neg_forman_1d, gr, pr2, t2) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr1) -> CFTA.is_curv_prime(~CFTA.is_neg_forman_1d, pr2) -> {pr1 == pr2 : Gr.Graph},
    forman_2d_confluent: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> -> @+gr: Gr.Graph -> @+pr1: Gr.Graph -> @+pr2: Gr.Graph ->
      CFTA.ValidWaveTrace(~CFTA.is_neg_forman_2d, gr, pr1, t1) -> CFTA.ValidWaveTrace(~CFTA.is_neg_forman_2d, gr, pr2, t2) ->
      CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, pr1) -> CFTA.is_curv_prime(~CFTA.is_neg_forman_2d, pr2) -> {pr1 == pr2 : Gr.Graph},
    flow_unique_up_to_iso_perm6: @t1: List<&2, Gr.Graph> -> @t2: List<&2, Gr.Graph> ->
      @+g1: Gr.Graph -> @+g2: Gr.Graph -> @+p1: Gr.Graph -> @+p2: Gr.Graph ->
      CFTA.GraphIso(~CFTA.perm6_fwd, ~CFTA.perm6_bwd, g1, g2) ->
      CFTA.ValidWaveTrace(~is_neg_self_loop, g1, p1, t1) -> CFTA.ValidWaveTrace(~is_neg_self_loop, g2, p2, t2) ->
      CFTA.is_curv_prime(~is_neg_self_loop, p1) -> CFTA.is_curv_prime(~is_neg_self_loop, p2) ->
      CFTA.GraphIso(~CFTA.perm6_fwd, ~CFTA.perm6_bwd, p1, p2),
    barbell3_relabel_iso: CFTA.GraphIso(~CFTA.perm6_fwd, ~CFTA.perm6_bwd, CFTA.barbell3_g(), CFTA.barbell3_relabeled()),
    k4_ollivier_lichnerowicz: @+f: CFTA.Vec4 -> @+mu: B.Q -> B.Q.pos(CFTA.lip_K4(f)) ->
      CFTA.Vec4Eq(CFTA.P_K4(f), CFTA.scale_V4(B.Q.sub(B.Q.one(), mu), f)) -> B.Q.le(B.Q.two_thirds(), mu),
    k4_ollivier_forces_mitosis: @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))) -> B.Q.le(B.Q.nine_halves(), bt) ->
      B.Q.le(B.Q.mul(B.Q.four_thirds(), B.Q.mul(B.Q.mul(a, b), B.Q.add(a, b))), B.Q.mul(B.Q.sq(B.Q.add(a, b)), wc)) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt))
  }

def step5_two_cell_bochner_flow() -> Step5TwoCellBochnerFlow:
  MkStep5TwoCellBochnerFlow{
    +s => +w_rect => Ce.naturality_curvature_unification(s, w_rect),
    +s => Ce.no_2cells_impossible_to_fuse(s),
    +m => +Mm => +kap => +alpha => +hsh => hsym => +hlen => hcurv => Boch.bochner_uniform_floor(m, Mm, kap, alpha, hsh, hsym, hlen, hcurv),
    +alpha => hlen => hharm => Boch.K4_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_spectral_gap_ge_four(f, mu, hflen, hmp, hfp, heig),
    +f => +mu => +vA => +vB => +wCut => +beta => +hflen => +hmp => +hfp => +heig => hns => +hb => hgap => hth =>
      step5_k4_bochner_forces_mitosis_prime(f, mu, vA, vB, wCut, beta, hflen, hmp, hfp, heig, hns, hb, hgap, hth),
    +alpha => hlen => hharm => Boch.Q3_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.Q3_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +alpha => hlen => hharm => Boch.K4_prism_H1_vanishes(alpha, hlen, hharm),
    +f => +mu => hflen => hmp => hfp => heig => Boch.K4_prism_spectral_gap_ge_two(f, mu, hflen, hmp, hfp, heig),
    +gr => CFTA.forman_1d_terminates_prime(gr),
    +gr => CFTA.forman_2d_terminates_prime(gr),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_1d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    t1 => t2 => +gr => +pr1 => +pr2 => hv1 => hv2 => hp1 => hp2 => CFTA.forman_2d_confluent(t1, t2, gr, pr1, pr2, hv1, hv2, hp1, hp2),
    t1 => t2 => +g1 => +g2 => +p1 => +p2 => iso => hv1 => hv2 => hp1 => hp2 =>
      CFTA.ricci_flow_unique_up_to_iso(~is_neg_self_loop, ~CFTA.perm6_fwd, ~CFTA.perm6_bwd, ~self_loop_perm6_iso_inv,
        t1, t2, g1, g2, p1, p2, iso, hv1, hv2, hp1, hp2),
    CFTA.thm_barbell3_relabel_iso(),
    +f => +mu => hlip => heig => CFTA.k4_lichnerowicz_universal(f, mu, hlip, heig),
    +a => +b => +wc => +bt => hns => +hb => hgap => CFTA.k4_curvature_forces_mitosis_prime(a, b, wc, bt, hns, hb, hgap)
  }

# Step 6: Multi-Scale Dynamics -> Uniform Constant-Degree Continuum Spectral Gap
type Step6MultiScaleContinuum is Type:
  MkStep6MultiScaleContinuum{
    global_clock_preserves_prime: @+sc: B.Q -> @+a: B.Q -> @+b: B.Q -> @+wc: B.Q -> @+bt: B.Q -> B.Q.pos(sc) ->
      B.Q.le(M.spatial_unified_cost(a, b), M.spatial_mitosis_cost(a, b, wc, bt)) ->
      B.Q.le(M.spatial_unified_cost(B.Q.mul(sc, a), B.Q.mul(sc, b)), M.spatial_mitosis_cost(B.Q.mul(sc, a), B.Q.mul(sc, b), B.Q.mul(sc, wc), bt)),
    async_desync_catalyzes_fusion: @+d: B.PosQ -> @+g0: B.PosQ -> @+x: B.PosQ -> @+y: B.PosQ ->
      B.Q.lt(B.Q.of_posq(g0), B.Q.of_posq(d)) -> B.Not(B.Q.eq(B.Q.of_posq(x), B.Q.of_posq(y))) ->
      B.Q.lt(STC.beta_async(d, g0, x, y), STC.beta_sync(d, g0)),
    k4_t7_t5_fuses_at_five: B.Q.le(
      M.spatial_unified_cost(STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth())),
      M.spatial_mitosis_cost(STC.async_vA(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_vB(B.PosQ.three(), B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()),
        STC.async_w(B.PosQ.one(), STC.pThreeSevenths(), STC.pFifteenth()), B.Q.five())),
    hurwitz_t3_core_continuum_gap: Sc.HasUniformContinuumGap(STC.hurwitz_T3_core_tower()),
    k4_rg_uniform_gap: @+r: B.Q -> @+hr: B.Q.pos(r) -> Sc.HasUniformContinuumGap(RG.k4_rg_tower(r, hr)),
    k4_additive_no_continuum_gap: @+c: B.Q -> @+hc: B.Q.pos(c) -> B.Not(Sc.HasUniformContinuumGap(RG.k4_additive_tower(c, hc))),
    barrier3_countermodel: B.PEx<&0, &0, Sc.ScaleTower,
      T => B.PAnd<&0, &0, Sc.HasAllFiniteGaps(T), B.Not(Sc.HasUniformContinuumGap(T))>>,
    const_degree_continuum_tower: CDT.ConstDegreeTowerCert,
    const_degree_mitosis_prime_beta_ge_6: @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
      B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))) -> B.Q.le(B.Q.six(), beta) ->
      B.Q.le(B.Q.mul(B.Q.half(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)) ->
      B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta))
  }

def step6_multiscale_continuum() -> Step6MultiScaleContinuum:
  MkStep6MultiScaleContinuum{
    +sc => +a => +b => +wc => +bt => hsc => hpr => STC.global_clock_preserves_prime(sc, a, b, wc, bt, hsc, hpr),
    +d => +g0 => +x => +y => hsub => hne => STC.async_desync_catalyzes_fusion(d, g0, x, y, hsub, hne),
    STC.K4_T7_T5_fuses_at_beta_five(),
    STC.hurwitz_T3_core_tower_has_continuum_gap(),
    +r => +hr => RG.k4_rg_has_uniform_gap(r, hr),
    +c => +hc => RG.k4_additive_tower_no_continuum_gap(c, hc),
    Sc.barrier3_finite_gaps_do_not_imply_continuum_gap(),
    CDT.ton_const_degree_continuum_tower(),
    +vA => +vB => +wCut => +beta => hns => +hb6 => hgap => CDT.tower_mitosis_prime_at_beta_ge_6(vA, vB, wCut, beta, hns, hb6, hgap)
  }

# Step 7: Foundational Closure — Reversible `ΔΦ = 0` Layer
type Step7FoundationalClosure is Type:
  MkStep7FoundationalClosure{
    reversible_layer_zero_erasure: @+A: Topos.TObj -> @+Bt: Topos.TObj -> @+f: Topos.THom<A, Bt> -> @+st: EC.OneObj ->
      B.Q.eq(EC.catErased(~Topos.topos_to_zero_potential_equicat(), A, Bt, f, st), B.Q.zero()),
    reversible_layer_yoneda_embed: FT.YonedaEmbeddingCert<FT.equicat_to_smallcat(~Topos.topos_to_zero_potential_equicat())>,
    omega_maximality: OM.OmegaMaximalityCert,
    full_topos: FT.FullToposUniversalityCert,
    structural_boundary: RB.StructuralBoundaryCert,
    hurwitz_omega: HO.HurwitzOmegaCert,
    syntactic_forcing: SF.SyntacticForcingCert
  }

def step7_foundational_closure() -> Step7FoundationalClosure:
  MkStep7FoundationalClosure{
    +A => +Bt => +f => +st => Topos.topos_arrow_zero_erasure(A, Bt, f, st),
    FT.topos_equicat_embeds_via_yoneda(),
    OM.ton_omega_maximality(),
    FT.ton_full_topos_universality(),
    RB.ton_structural_boundary(),
    HO.ton_hurwitz_omega(),
    SF.ton_syntactic_forcing()
  }

# Master 7-Step Deductive Forcing Chain (`DeductiveForcingSpine`)
type DeductiveForcingSpine is Type:
  MkDeductiveForcingSpine{
    step1_equilibrium_arrow: Step1EquilibriumArrow,
    step2_hurwitz_4d_forcing: Step2Hurwitz4DForcing,
    step3_spacetime_split: Step3SpacetimeSplitForcing,
    step4_compass_t3_k4_birth: Step4CompassT3K4Forcing,
    step5_two_cell_bochner_flow: Step5TwoCellBochnerFlow,
    step6_multiscale_continuum: Step6MultiScaleContinuum,
    step7_foundational_closure: Step7FoundationalClosure
  }

def DeductiveForcingSpine.step1(s: DeductiveForcingSpine) -> Step1EquilibriumArrow: MkDeductiveForcingSpine{x, _, _, _, _, _, _} = s; x
def DeductiveForcingSpine.step2(s: DeductiveForcingSpine) -> Step2Hurwitz4DForcing: MkDeductiveForcingSpine{_, x, _, _, _, _, _} = s; x
def DeductiveForcingSpine.step3(s: DeductiveForcingSpine) -> Step3SpacetimeSplitForcing: MkDeductiveForcingSpine{_, _, x, _, _, _, _} = s; x
def DeductiveForcingSpine.step4(s: DeductiveForcingSpine) -> Step4CompassT3K4Forcing: MkDeductiveForcingSpine{_, _, _, x, _, _, _} = s; x
def DeductiveForcingSpine.step5(s: DeductiveForcingSpine) -> Step5TwoCellBochnerFlow: MkDeductiveForcingSpine{_, _, _, _, x, _, _} = s; x
def DeductiveForcingSpine.step6(s: DeductiveForcingSpine) -> Step6MultiScaleContinuum: MkDeductiveForcingSpine{_, _, _, _, _, x, _} = s; x
def DeductiveForcingSpine.step7(s: DeductiveForcingSpine) -> Step7FoundationalClosure: MkDeductiveForcingSpine{_, _, _, _, _, _, x} = s; x

def ton_deductive_forcing_spine() -> DeductiveForcingSpine:
  MkDeductiveForcingSpine{
    step1_equilibrium_arrow(),
    step2_hurwitz_4d_forcing(),
    step3_spacetime_split_forcing(),
    step4_compass_t3_k4_forcing(),
    step5_two_cell_bochner_flow(),
    step6_multiscale_continuum(),
    step7_foundational_closure()
  }

# --- 7. Threaded `FTNCore` & Unconditional `FundamentalTheoremOfN` ---

type FTNCore is Type:
  MkFTNCore{
    spine: FTNProvedSpine,
    bridges: UnificationFunctors,
    deductive_spine: DeductiveForcingSpine,
    omega_maximality: OM.OmegaMaximalityCert,
    full_topos: FT.FullToposUniversalityCert,
    structural_boundary: RB.StructuralBoundaryCert,
    hurwitz_omega: HO.HurwitzOmegaCert,
    syntactic_forcing: SF.SyntacticForcingCert
  }

def FTNCore.spine(c: FTNCore) -> FTNProvedSpine: MkFTNCore{spine, _, _, _, _, _, _, _} = c; spine
def FTNCore.bridges(c: FTNCore) -> UnificationFunctors: MkFTNCore{_, bridges, _, _, _, _, _, _} = c; bridges
def FTNCore.deductive_spine(c: FTNCore) -> DeductiveForcingSpine: MkFTNCore{_, _, ds, _, _, _, _, _} = c; ds
def FTNCore.omega_maximality(c: FTNCore) -> OM.OmegaMaximalityCert: MkFTNCore{_, _, _, om, _, _, _, _} = c; om
def FTNCore.full_topos(c: FTNCore) -> FT.FullToposUniversalityCert: MkFTNCore{_, _, _, _, ft, _, _, _} = c; ft
def FTNCore.structural_boundary(c: FTNCore) -> RB.StructuralBoundaryCert: MkFTNCore{_, _, _, _, _, rb, _, _} = c; rb
def FTNCore.hurwitz_omega(c: FTNCore) -> HO.HurwitzOmegaCert: MkFTNCore{_, _, _, _, _, _, ho, _} = c; ho
def FTNCore.syntactic_forcing(c: FTNCore) -> SF.SyntacticForcingCert: MkFTNCore{_, _, _, _, _, _, _, sf} = c; sf

def ftn_core() -> FTNCore:
  MkFTNCore{
    ftn_proved_spine(),
    unification_functors(),
    ton_deductive_forcing_spine(),
    OM.ton_omega_maximality(),
    FT.ton_full_topos_universality(),
    RB.ton_structural_boundary(),
    HO.ton_hurwitz_omega(),
    SF.ton_syntactic_forcing()
  }

type FundamentalTheoremOfN<-ConstDegSlot: Type> is Type:
  MkFundamentalTheoremOfN{
    spine: FTNProvedSpine,
    bridges_ok: UnificationFunctors,
    const_degree_continuum: ConstDegSlot,
    deductive_spine: DeductiveForcingSpine,
    omega_maximality: OM.OmegaMaximalityCert,
    full_topos: FT.FullToposUniversalityCert,
    structural_boundary: RB.StructuralBoundaryCert,
    hurwitz_omega: HO.HurwitzOmegaCert,
    syntactic_forcing: SF.SyntacticForcingCert
  }

def FundamentalTheoremOfN.spine(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> FTNProvedSpine:
  MkFundamentalTheoremOfN{spine, _, _, _, _, _, _, _, _} = thm; spine
def FundamentalTheoremOfN.bridges_ok(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> UnificationFunctors:
  MkFundamentalTheoremOfN{_, bridges_ok, _, _, _, _, _, _, _} = thm; bridges_ok
def FundamentalTheoremOfN.const_degree_continuum(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> ConstDegSlot:
  MkFundamentalTheoremOfN{_, _, cd, _, _, _, _, _, _} = thm; cd
def FundamentalTheoremOfN.deductive_spine(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> DeductiveForcingSpine:
  MkFundamentalTheoremOfN{_, _, _, ds, _, _, _, _, _} = thm; ds
def FundamentalTheoremOfN.omega_maximality(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> OM.OmegaMaximalityCert:
  MkFundamentalTheoremOfN{_, _, _, _, om, _, _, _, _} = thm; om
def FundamentalTheoremOfN.full_topos(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> FT.FullToposUniversalityCert:
  MkFundamentalTheoremOfN{_, _, _, _, _, ft, _, _, _} = thm; ft
def FundamentalTheoremOfN.structural_boundary(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> RB.StructuralBoundaryCert:
  MkFundamentalTheoremOfN{_, _, _, _, _, _, rb, _, _} = thm; rb
def FundamentalTheoremOfN.hurwitz_omega(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> HO.HurwitzOmegaCert:
  MkFundamentalTheoremOfN{_, _, _, _, _, _, _, ho, _} = thm; ho
def FundamentalTheoremOfN.syntactic_forcing(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> SF.SyntacticForcingCert:
  MkFundamentalTheoremOfN{_, _, _, _, _, _, _, _, sf} = thm; sf

# Staged entrypoint plus unconditional discharge via `CDT.ton_const_degree_continuum_tower()`:
def prove_fundamental_theorem_of_N(-ConstDegSlot: Type, cd: ConstDegSlot) -> FundamentalTheoremOfN<ConstDegSlot>:
  MkFundamentalTheoremOfN{
    ftn_proved_spine(),
    unification_functors(),
    cd,
    ton_deductive_forcing_spine(),
    OM.ton_omega_maximality(),
    FT.ton_full_topos_universality(),
    RB.ton_structural_boundary(),
    HO.ton_hurwitz_omega(),
    SF.ton_syntactic_forcing()
  }

def ton_fundamental_theorem_of_N() -> FundamentalTheoremOfN<CDT.ConstDegreeTowerCert>:
  prove_fundamental_theorem_of_N(CDT.ConstDegreeTowerCert, CDT.ton_const_degree_continuum_tower())
