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

# ============================================================================
# Theory of N (`ToN`) — Representation Unification & Unconditional Fundamental
# Theorem of N (`kernel/unification.bend`)
#
# 100% pure constructive Bend 2: ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`,
# ZERO Classical, mandatory termination.
#   1. Constructive Bridges (`UnificationFunctors`): `Ce.TwoComplex -> Gr.Graph`
#      (vertex/edge count + K_4/Q_3 checks), `Gr.Graph` & `Ce.TwoComplex -> EC.EquiCat`
#      (zero-potential transport), `RM.RotGraph -> EC.EquiCat` (flat + dissipative
#      `L^2` contraction + coarse-graining `EC.EquiFunctor`), and Lawvere ETCS
#      `Topos.SetoidCat() -> EC.EquiCat` with proved zero erasure.
#   2. Unconditional Master Spine (`FTNProvedSpine`, `FTNCore`,
#      `FundamentalTheoremOfN`): all 6 proved foundational pillars plus the
#      concrete `CDT.ConstDegreeTowerCert` continuum tower (`q = 163`),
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

type FTNCore is Type:
  MkFTNCore{spine: FTNProvedSpine, bridges: UnificationFunctors}

def FTNCore.spine(c: FTNCore) -> FTNProvedSpine: MkFTNCore{spine, _} = c; spine
def FTNCore.bridges(c: FTNCore) -> UnificationFunctors: MkFTNCore{_, bridges} = c; bridges
def ftn_core() -> FTNCore: MkFTNCore{ftn_proved_spine(), unification_functors()}

type FundamentalTheoremOfN<-ConstDegSlot: Type> is Type:
  MkFundamentalTheoremOfN{spine: FTNProvedSpine, bridges_ok: UnificationFunctors, const_degree_continuum: ConstDegSlot}

def FundamentalTheoremOfN.spine(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> FTNProvedSpine:
  MkFundamentalTheoremOfN{spine, _, _} = thm; spine
def FundamentalTheoremOfN.bridges_ok(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> UnificationFunctors:
  MkFundamentalTheoremOfN{_, bridges_ok, _} = thm; bridges_ok
def FundamentalTheoremOfN.const_degree_continuum(-ConstDegSlot: Type, thm: FundamentalTheoremOfN<ConstDegSlot>) -> ConstDegSlot:
  MkFundamentalTheoremOfN{_, _, cd} = thm; cd

# Staged entrypoint plus unconditional discharge via `CDT.ton_const_degree_continuum_tower()`:
def prove_fundamental_theorem_of_N(-ConstDegSlot: Type, cd: ConstDegSlot) -> FundamentalTheoremOfN<ConstDegSlot>:
  MkFundamentalTheoremOfN{ftn_proved_spine(), unification_functors(), cd}

def ton_fundamental_theorem_of_N() -> FundamentalTheoremOfN<CDT.ConstDegreeTowerCert>:
  prove_fundamental_theorem_of_N(CDT.ConstDegreeTowerCert, CDT.ton_const_degree_continuum_tower())
