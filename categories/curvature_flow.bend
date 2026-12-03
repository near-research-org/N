import Base
import ./rationals.bend as B
import ./graphs.bend as Gr
import ./solids.bend as Sol

# ============================================================================
# Theory of N (`ToN`) - Category Island: Exact Discrete Augmented Forman-Ricci
# Curvature & Ricci-Surgery Flow (`categories/curvature_flow.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`,
# `categories/graphs.bend`, and `categories/solids.bend` in 100% pure
# constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination.
#
# Tests whether continuous curvature-driven neck pinching (Ricci-surgery flow)
# resolves the Spatial FTA non-confluence obstruction discovered in
# `graphs.bend` and `solids.bend`:
#   1. Combinatorial degrees, neighborhood extraction, triangle counting
#      (`edge_triangles`), and chordless 4-cycle counting (`edge_quads`)
#   2. Exact Augmented Forman-Ricci curvature in canonical `B.Z` -> `B.Q`:
#        - Triangle-augmented 2D Forman:
#            Ric_F(u, v) = 4 - deg(u) - deg(v) + 3 * T(u, v)
#        - Square+triangle-augmented 2D CW Forman (for Q_3 comparison):
#            Ric_2D(u, v) = 4 - deg(u) - deg(v) + 3 * T(u, v) + 2 * S(u, v)
#   3. Symmetric Discrete Ricci-Surgery Flow (`ricci_pinch_step`,
#      `connected_components`, `ricci_decompose`):
#        Simultaneously pinches all minimum-curvature neck edges whenever
#        k_min <= 0, splits into induced connected components, and halts at
#        irreducible strictly positively curved Ricci-prime solids (k_min > 0).
#   4. Continuous Discrete Ricci Weight Flow (`ricci_flow_step`):
#        w'_e = max(0, w_e * (1 + dt * Ric_F(e))), dropping pinched edges
#        with w'_e <= 0.
#   5. Zero-axiom `{==}` theorems certifying:
#        - Tetrahedron K_4: uniform +4 -> Ricci-prime `[4]`
#        - Octahedron K_{2,2,2}: uniform +2 -> Ricci-prime `[6]`
#        - Barbell3: min -2 on unique bridge -> `[3, 3]` (resolves `[3,3]` vs `[1,1,1,3]`)
#        - Paw: min 0 on unique tail -> `[1, 3]` (resolves 3-way non-confluence)
#        - Triangular Prism: min -2 on 3 rungs -> `[3, 3]`
#        - Coupled K_4 x_1 K_4: min -4 on 4 bridges -> `[4, 4]`
#        - Path P_4: edges [+1, 0, +1], pinches middle (1,2) -> `[2, 2]` (resolves `[1,1,2]` vs `[2,2]`)
#        - Honest edge case — Cube Q_3: triangle-only Forman gives uniform -2
#          and dissolves to `[1,1,1,1,1,1,1,1]`, while 2D square-augmented
#          Forman restores uniform +2 (proving 2D square faces are needed for Q_3!).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Nat-Set, Canonical `B.Z`/`B.Q` & Arithmetic Helpers
# ----------------------------------------------------------------------------

def z_of_nat_diff(a: Nat, b: Nat) -> B.Z:
  match a b:
    case 0n 0n:
      B.Z.zero()
    case 1n+ap 0n:
      B.Z{B.BP{B.Pos.of_nat_succ(ap)}, B.BZ{}}
    case 0n 1n+bp:
      B.Z{B.BZ{}, B.BP{B.Pos.of_nat_succ(bp)}}
    case 1n+ap 1n+bp:
      z_of_nat_diff(ap, bp)

def q_of_nat_diff(a: Nat, b: Nat) -> B.Q:
  B.Q{z_of_nat_diff(a, b), B.P1{}}

def q_quarter() -> B.Q:
  B.Q{B.Z.one(), B.Pos.four()}

def q_min_step(lt: Bool, a: B.Q, b: B.Q) -> B.Q:
  match lt:
    case True{}:
      a
    case False{}:
      b

def q_min(+a: B.Q, +b: B.Q) -> B.Q:
  q_min_step(Gr.q_lt(a, b), a, b)

def nat_mem(xs: List<&2, Nat>, +v: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Bool.or(Nat.is_eq(h, v), nat_mem(t, v))

def insert_nat_uniq_cmp(
  c: Cmp,
  x: Nat,
  y: Nat,
  yt: List<&2, Nat>,
  rec: List<&2, Nat>
) -> List<&2, Nat>:
  match c:
    case LT{}:
      Con{x, Con{y, yt}}
    case EQ{}:
      Con{y, yt}
    case GT{}:
      Con{y, rec}

def insert_nat_uniq(+x: Nat, ys: List<&2, Nat>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      Con{x, Nil{}}
    case Con{+y, +yt}:
      insert_nat_uniq_cmp(Nat.cmp(x, y), x, y, yt, insert_nat_uniq(x, yt))

def union_nat_uniq(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      ys
    case Con{x, xt}:
      union_nat_uniq(xt, insert_nat_uniq(x, ys))

def add_nat_if(cond: Bool, acc: Nat) -> Nat:
  match cond:
    case True{}:
      1n+acc
    case False{}:
      acc

def cons_edge_if(keep: Bool, e: Gr.Edge, tail: List<&2, Gr.Edge>) -> List<&2, Gr.Edge>:
  match keep:
    case True{}:
      Con{e, tail}
    case False{}:
      tail

# ----------------------------------------------------------------------------
# 2. Combinatorial Degrees, Neighborhoods, Triangle & 4-Cycle Counting
# ----------------------------------------------------------------------------

def edge_connects(+eu: Nat, +ev: Nat, +u: Nat, +v: Nat) -> Bool:
  Bool.or(
    Bool.and(Nat.is_eq(eu, u), Nat.is_eq(ev, v)),
    Bool.and(Nat.is_eq(eu, v), Nat.is_eq(ev, u)))

def has_edge_in(edges: List<&2, Gr.Edge>, +u: Nat, +v: Nat) -> Bool:
  match edges:
    case Nil{}:
      False{}
    case Con{Gr.Edge{eu, ev, _}, rest}:
      Bool.or(edge_connects(eu, ev, u, v), has_edge_in(rest, u, v))

def has_edge(g: Gr.Graph, +u: Nat, +v: Nat) -> Bool:
  has_edge_in(Gr.graph_edges(g), u, v)

def comb_degree_in(edges: List<&2, Gr.Edge>, +v: Nat) -> Nat:
  match edges:
    case Nil{}:
      0n
    case Con{Gr.Edge{eu, ev, _}, rest}:
      add_nat_if(Bool.or(Nat.is_eq(eu, v), Nat.is_eq(ev, v)), comb_degree_in(rest, v))

def comb_degree(g: Gr.Graph, +v: Nat) -> Nat:
  comb_degree_in(Gr.graph_edges(g), v)

def insert_if_true(cond: Bool, +x: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match cond:
    case True{}:
      insert_nat_uniq(x, xs)
    case False{}:
      xs

def neighbors_in(edges: List<&2, Gr.Edge>, +v: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match edges:
    case Nil{}:
      acc
    case Con{Gr.Edge{+a, +b, _}, rest}:
      acc1 = insert_if_true(Bool.and(Nat.is_eq(a, v), Bool.not(Nat.is_eq(b, v))), b, acc)
      acc2 = insert_if_true(Bool.and(Nat.is_eq(b, v), Bool.not(Nat.is_eq(a, v))), a, acc1)
      neighbors_in(rest, v, acc2)

def neighbors_of(g: Gr.Graph, +v: Nat) -> List<&2, Nat>:
  neighbors_in(Gr.graph_edges(g), v, Nil{})

def count_common(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, xt}:
      add_nat_if(nat_mem(ys, x), count_common(xt, ys))

# Number of common neighbors `w` of `u` and `v` forming a triangle `(u, v, w)`
def edge_triangles(+g: Gr.Graph, +u: Nat, +v: Nat) -> Nat:
  nu = neighbors_of(g, u)
  nv = neighbors_of(g, v)
  count_common(nu, nv)

# Chordless 4-cycle counting through edge `(u, v)`:
# Counts ordered pairs `(x, y)` with `x in N(v) \ ({u} U N(u))`,
# `y in N(u) \ ({v} U N(v))`, and `(x, y) in E(g)`.
# Each induced square face `(u, v, x, y)` containing `(u, v)` is counted once.
def quad_count_for_x(
  +edges: List<&2, Gr.Edge>,
  +x: Nat,
  ys: List<&2, Nat>,
  +v: Nat,
  +nv: List<&2, Nat>
) -> Nat:
  match ys:
    case Nil{}:
      0n
    case Con{+y, yt}:
      validY = Bool.and(
        Bool.not(Nat.is_eq(y, v)),
        Bool.and(Bool.not(nat_mem(nv, y)), has_edge_in(edges, x, y)))
      add_nat_if(validY, quad_count_for_x(edges, x, yt, v, nv))

def quad_count_if_valid(
  validX: Bool,
  edges: List<&2, Gr.Edge>,
  x: Nat,
  nu: List<&2, Nat>,
  v: Nat,
  nv: List<&2, Nat>
) -> Nat:
  match validX:
    case True{}:
      quad_count_for_x(edges, x, nu, v, nv)
    case False{}:
      0n

def quad_count_go(
  +edges: List<&2, Gr.Edge>,
  xs: List<&2, Nat>,
  +u: Nat,
  +v: Nat,
  +nu: List<&2, Nat>,
  +nv: List<&2, Nat>
) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, xt}:
      validX = Bool.and(Bool.not(Nat.is_eq(x, u)), Bool.not(nat_mem(nu, x)))
      here = quad_count_if_valid(validX, edges, x, nu, v, nv)
      Nat.add(here, quad_count_go(edges, xt, u, v, nu, nv))

def edge_quads(+g: Gr.Graph, +u: Nat, +v: Nat) -> Nat:
  +edges = Gr.graph_edges(g)
  +nu = neighbors_in(edges, u, Nil{})
  +nv = neighbors_in(edges, v, Nil{})
  quad_count_go(edges, nv, u, v, nu, nv)

# ----------------------------------------------------------------------------
# 3. Exact Augmented Forman-Ricci Curvature (`B.Z` -> `B.Q`)
# ----------------------------------------------------------------------------

type EdgeCurv is Data:
  EdgeCurv{edge: Gr.Edge, curv: B.Q}

# Exact triangle-augmented Forman-Ricci curvature:
#   Ric_F(u, v) = 4 - deg(u) - deg(v) + 3 * T(u, v)
def forman_ricci(+g: Gr.Graph, e: Gr.Edge) -> B.Q:
  Gr.Edge{+u, +v, _} = e
  du = comb_degree(g, u)
  dv = comb_degree(g, v)
  +tri = edge_triangles(g, u, v)
  posPart = Nat.add(4n, Nat.add(tri, Nat.add(tri, tri)))
  negPart = Nat.add(du, dv)
  q_of_nat_diff(posPart, negPart)

# Exact 2D CW Forman-Ricci curvature with both triangles and chordless squares:
#   Ric_2D(u, v) = 4 - deg(u) - deg(v) + 3 * T(u, v) + 2 * S(u, v)
def forman_ricci_2d(+g: Gr.Graph, e: Gr.Edge) -> B.Q:
  Gr.Edge{+u, +v, _} = e
  du = comb_degree(g, u)
  dv = comb_degree(g, v)
  +tri = edge_triangles(g, u, v)
  +sq = edge_quads(g, u, v)
  triTerm = Nat.add(tri, Nat.add(tri, tri))
  sqTerm = Nat.double(sq)
  posPart = Nat.add(4n, Nat.add(triTerm, sqTerm))
  negPart = Nat.add(du, dv)
  q_of_nat_diff(posPart, negPart)

def edge_curv_records_go(+g: Gr.Graph, edges: List<&2, Gr.Edge>) -> List<&2, EdgeCurv>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      Con{EdgeCurv{e, forman_ricci(g, e)}, edge_curv_records_go(g, rest)}

def edge_curv_records(+g: Gr.Graph) -> List<&2, EdgeCurv>:
  edge_curv_records_go(g, Gr.graph_edges(g))

def edge_curvatures_go(+g: Gr.Graph, edges: List<&2, Gr.Edge>) -> List<&1, Gr.Edge & B.Q>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{+e, rest}:
      Con{(e, forman_ricci(g, e)), edge_curvatures_go(g, rest)}

def edge_curvatures(+g: Gr.Graph) -> List<&1, Gr.Edge & B.Q>:
  edge_curvatures_go(g, Gr.graph_edges(g))

def curvatures_only_go(curvs: List<&2, EdgeCurv>) -> List<&2, B.Q>:
  match curvs:
    case Nil{}:
      Nil{}
    case Con{EdgeCurv{_, k}, rest}:
      Con{k, curvatures_only_go(rest)}

def curvatures_only(+g: Gr.Graph) -> List<&2, B.Q>:
  curvatures_only_go(edge_curv_records(g))

def curvatures_2d_only_go(+g: Gr.Graph, edges: List<&2, Gr.Edge>) -> List<&2, B.Q>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{forman_ricci_2d(g, e), curvatures_2d_only_go(g, rest)}

def curvatures_2d_only(+g: Gr.Graph) -> List<&2, B.Q>:
  curvatures_2d_only_go(g, Gr.graph_edges(g))

def edge_quads_only_go(+g: Gr.Graph, edges: List<&2, Gr.Edge>) -> List<&2, Nat>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{Gr.Edge{u, v, _}, rest}:
      Con{edge_quads(g, u, v), edge_quads_only_go(g, rest)}

def edge_quads_only(+g: Gr.Graph) -> List<&2, Nat>:
  edge_quads_only_go(g, Gr.graph_edges(g))

def min_curv_fold(curvs: List<&2, EdgeCurv>, +best: B.Q) -> B.Q:
  match curvs:
    case Nil{}:
      best
    case Con{EdgeCurv{_, k}, rest}:
      min_curv_fold(rest, q_min(k, best))

def min_curv_of(curvs: List<&2, EdgeCurv>) -> Maybe<&2, B.Q>:
  match curvs:
    case Nil{}:
      None{}
    case Con{EdgeCurv{_, k}, rest}:
      Some{min_curv_fold(rest, k)}

def min_curvature(+g: Gr.Graph) -> Maybe<&2, B.Q>:
  min_curv_of(edge_curv_records(g))

def maybe_q_is_pos(m: Maybe<&2, B.Q>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{k}:
      Gr.q_is_pos(k)

def all_edges_strictly_positive_curvature(+g: Gr.Graph) -> Bool:
  maybe_q_is_pos(min_curvature(g))

def filter_edges_eq_curv(curvs: List<&2, EdgeCurv>, +target: B.Q) -> List<&2, Gr.Edge>:
  match curvs:
    case Nil{}:
      Nil{}
    case Con{EdgeCurv{e, k}, rest}:
      cons_edge_if(Gr.q_eq_bool(k, target), e, filter_edges_eq_curv(rest, target))

def min_curv_edges_of(curvs: List<&2, EdgeCurv>, m: Maybe<&2, B.Q>) -> List<&2, Gr.Edge>:
  match m:
    case None{}:
      Nil{}
    case Some{kMin}:
      filter_edges_eq_curv(curvs, kMin)

def min_curvature_edges(+g: Gr.Graph) -> List<&2, Gr.Edge>:
  +curvs = edge_curv_records(g)
  min_curv_edges_of(curvs, min_curv_of(curvs))

# ----------------------------------------------------------------------------
# 4. Connected Components (Pure Fuel-Bounded BFS Flood-Fill)
# ----------------------------------------------------------------------------

type BfsState is Data:
  BfsState{visited: List<&2, Nat>, frontier: List<&2, Nat>}

type CcState is Data:
  CcState{comps: List<&2, Gr.Graph>, seen: List<&2, Nat>}

type WaveState is Data:
  WaveState{nextComps: List<&2, Gr.Graph>, acc: List<&2, Nat>}

def bfs_add_if_new(
  already: Bool,
  +other: Nat,
  visited: List<&2, Nat>,
  next: List<&2, Nat>
) -> BfsState:
  match already:
    case True{}:
      BfsState{visited, next}
    case False{}:
      BfsState{insert_nat_uniq(other, visited), insert_nat_uniq(other, next)}

def bfs_visit_if(
  inFront: Bool,
  +other: Nat,
  st: BfsState
) -> BfsState:
  match inFront st:
    case False{} BfsState{visited, next}:
      BfsState{visited, next}
    case True{} BfsState{+visited, next}:
      bfs_add_if_new(nat_mem(visited, other), other, visited, next)

def bfs_scan_edges(
  edges: List<&2, Gr.Edge>,
  +frontier: List<&2, Nat>,
  st: BfsState
) -> BfsState:
  match edges:
    case Nil{}:
      st
    case Con{Gr.Edge{+u, +v, _}, rest}:
      st1 = bfs_visit_if(nat_mem(frontier, u), v, st)
      st2 = bfs_visit_if(nat_mem(frontier, v), u, st1)
      bfs_scan_edges(rest, frontier, st2)

def bfs_go(
  fuel: Nat,
  +edges: List<&2, Gr.Edge>,
  st: BfsState
) -> List<&2, Nat>:
  match fuel st:
    case 0n BfsState{visited, _}:
      visited
    case 1n+_ BfsState{visited, Nil{}}:
      visited
    case 1n+f BfsState{visited, Con{h, t}}:
      bfs_go(f, edges, bfs_scan_edges(edges, Con{h, t}, BfsState{visited, Nil{}}))

def bfs_component(n: Nat, edges: List<&2, Gr.Edge>, +start: Nat) -> List<&2, Nat>:
  bfs_go(n, edges, BfsState{Con{start, Nil{}}, Con{start, Nil{}}})

def rev_graphs_go(xs: List<&2, Gr.Graph>, acc: List<&2, Gr.Graph>) -> List<&2, Gr.Graph>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_graphs_go(t, Con{h, acc})

def cc_visit_vertex(
  already: Bool,
  +v: Nat,
  +g: Gr.Graph,
  n: Nat,
  edges: List<&2, Gr.Edge>,
  comps: List<&2, Gr.Graph>,
  seen: List<&2, Nat>
) -> CcState:
  match already:
    case True{}:
      CcState{comps, seen}
    case False{}:
      +comp = bfs_component(n, edges, v)
      CcState{Con{Gr.induced_subgraph(g, comp), comps}, union_nat_uniq(comp, seen)}

def connected_components_go(
  rem: Nat,
  +v: Nat,
  +g: Gr.Graph,
  +n: Nat,
  +edges: List<&2, Gr.Edge>,
  st: CcState
) -> List<&2, Gr.Graph>:
  match rem st:
    case 0n CcState{comps, _}:
      rev_graphs_go(comps, Nil{})
    case 1n+r CcState{comps, +seen}:
      connected_components_go(
        r, 1n+v, g, n, edges,
        cc_visit_vertex(nat_mem(seen, v), v, g, n, edges, comps, seen))

def connected_components(+g: Gr.Graph) -> List<&2, Gr.Graph>:
  Gr.Graph{_, +n, edges, _} = g
  connected_components_go(n, 0n, g, n, edges, CcState{Nil{}, Nil{}})

def component_sizes_go(comps: List<&2, Gr.Graph>) -> List<&2, Nat>:
  match comps:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Gr.insert_nat(Gr.graph_n(c), component_sizes_go(rest))

def component_sizes(+g: Gr.Graph) -> List<&2, Nat>:
  component_sizes_go(connected_components(g))

# ----------------------------------------------------------------------------
# 5. Discrete Symmetric Ricci-Surgery Flow (`ricci_pinch_step`, `ricci_decompose`)
# ----------------------------------------------------------------------------

def filter_drop_min_curv(curvs: List<&2, EdgeCurv>, +kMin: B.Q) -> List<&2, Gr.Edge>:
  match curvs:
    case Nil{}:
      Nil{}
    case Con{EdgeCurv{e, k}, rest}:
      cons_edge_if(Bool.not(Gr.q_eq_bool(k, kMin)), e, filter_drop_min_curv(rest, kMin))

def ricci_pinch_check(
  isPos: Bool,
  g: Gr.Graph,
  curvs: List<&2, EdgeCurv>,
  +kMin: B.Q
) -> Maybe<&2, Gr.Graph>:
  match isPos:
    case True{}:
      None{}
    case False{}:
      Gr.Graph{name, n, _, mode} = g
      Some{Gr.Graph{name, n, filter_drop_min_curv(curvs, kMin), mode}}

def ricci_pinch_of(
  g: Gr.Graph,
  curvs: List<&2, EdgeCurv>,
  m: Maybe<&2, B.Q>
) -> Maybe<&2, Gr.Graph>:
  match m:
    case None{}:
      None{}
    case Some{+kMin}:
      ricci_pinch_check(Gr.q_is_pos(kMin), g, curvs, kMin)

# One symmetric surgery step:
#   - If k_min > 0 (or no edges), stop with `None{}` (irreducible Ricci prime!)
#   - If k_min <= 0, delete ALL edges achieving k_min simultaneously.
def ricci_pinch_step(+g: Gr.Graph) -> Maybe<&2, Gr.Graph>:
  +curvs = edge_curv_records(g)
  ricci_pinch_of(g, curvs, min_curv_of(curvs))

def collect_comp_sizes(comps: List<&2, Gr.Graph>, acc: List<&2, Nat>) -> List<&2, Nat>:
  match comps:
    case Nil{}:
      acc
    case Con{c, rest}:
      collect_comp_sizes(rest, Gr.insert_nat(Gr.graph_n(c), acc))

def ricci_wave_pinch(
  pinched: Maybe<&2, Gr.Graph>,
  n: Nat,
  nextComps: List<&2, Gr.Graph>,
  acc: List<&2, Nat>
) -> WaveState:
  match pinched:
    case None{}:
      WaveState{nextComps, Gr.insert_nat(n, acc)}
    case Some{gPinched}:
      WaveState{List.append(&2, Gr.Graph, connected_components(gPinched), nextComps), acc}

def ricci_wave_one(
  n: Nat,
  c: Gr.Graph,
  st: WaveState
) -> WaveState:
  match n:
    case 0n:
      st
    case 1n+p:
      match p:
        case 0n:
          WaveState{nextComps, acc} = st
          WaveState{nextComps, Gr.insert_nat(1n, acc)}
        case 1n+q:
          WaveState{nextComps, acc} = st
          ricci_wave_pinch(ricci_pinch_step(c), 2n+q, nextComps, acc)

def ricci_wave(
  comps: List<&2, Gr.Graph>,
  st: WaveState
) -> WaveState:
  match comps:
    case Nil{}:
      st
    case Con{+c, rest}:
      ricci_wave(rest, ricci_wave_one(Gr.graph_n(c), c, st))

def ricci_decompose_waves(
  fuel: Nat,
  st: WaveState
) -> List<&2, Nat>:
  match fuel st:
    case 0n WaveState{cs, acc}:
      collect_comp_sizes(cs, acc)
    case 1n+_ WaveState{Nil{}, acc}:
      acc
    case 1n+f WaveState{Con{h, t}, acc}:
      ricci_decompose_waves(f, ricci_wave(Con{h, t}, WaveState{Nil{}, acc}))

def ricci_decompose(fuel: Nat, +g: Gr.Graph) -> List<&2, Nat>:
  ricci_decompose_waves(fuel, WaveState{connected_components(g), Nil{}})

# ----------------------------------------------------------------------------
# 6. Weighted Continuous Ricci Flow Step (`ricci_flow_step`)
# ----------------------------------------------------------------------------

# Exact discrete Ricci weight flow step:
#   w'_e = max(0, w_e * (1 + dt * Ric_F(e)))
# Pinched edges with w'_e <= 0 are dropped.
def ricci_flow_one_edge(
  +dt: B.Q,
  e: Gr.Edge,
  +k: B.Q,
  tail: List<&2, Gr.Edge>
) -> List<&2, Gr.Edge>:
  Gr.Edge{u, v, w} = e
  factor = Gr.q_add(B.Q.one(), Gr.q_mul(dt, k))
  +wNew = Gr.q_reduce(Gr.q_mul(w, factor))
  cons_edge_if(Gr.q_is_pos(wNew), Gr.Edge{u, v, wNew}, tail)

def ricci_flow_edges(
  +dt: B.Q,
  curvs: List<&2, EdgeCurv>
) -> List<&2, Gr.Edge>:
  match curvs:
    case Nil{}:
      Nil{}
    case Con{EdgeCurv{e, k}, rest}:
      ricci_flow_one_edge(dt, e, k, ricci_flow_edges(dt, rest))

def ricci_flow_step(+dt: B.Q, +g: Gr.Graph) -> Gr.Graph:
  Gr.Graph{name, n, _, mode} = g
  Gr.Graph{name, n, ricci_flow_edges(dt, edge_curv_records(g)), mode}

def ricci_flow_iter(steps: Nat, +dt: B.Q, g: Gr.Graph) -> Gr.Graph:
  match steps:
    case 0n:
      g
    case 1n+s:
      ricci_flow_iter(s, dt, ricci_flow_step(dt, g))

def edge_weights_go(edges: List<&2, Gr.Edge>) -> List<&2, B.Q>:
  match edges:
    case Nil{}:
      Nil{}
    case Con{Gr.Edge{_, _, w}, rest}:
      Con{w, edge_weights_go(rest)}

def edge_weights(g: Gr.Graph) -> List<&2, B.Q>:
  edge_weights_go(Gr.graph_edges(g))

# ----------------------------------------------------------------------------
# 7. Zero-Axiom Kernel `{==}` Theorems Certifying Curvature-Flow Findings
# ----------------------------------------------------------------------------

# 7.1 Tetrahedron K_4: uniform +4 curvature, strictly positive, irreducible prime `[4]`
def thm_tetrahedron_uniform_pos4() ->
  {(curvatures_only(Sol.solid_tetrahedron(Gr.VolDegree{})),
    all_edges_strictly_positive_curvature(Sol.solid_tetrahedron(Gr.VolDegree{})),
    ricci_pinch_step(Sol.solid_tetrahedron(Gr.VolDegree{})),
    ricci_decompose(6n, Sol.solid_tetrahedron(Gr.VolDegree{}))) ==
   (List.replicate(B.Q, 6n, B.Q.four()),
    True{},
    None{},
    Sol.ms1(4n))
   : List<&2, B.Q> & Bool & Maybe<&2, Gr.Graph> & List<&2, Nat>}:
  {==}

# 7.2 Octahedron K_{2,2,2}: uniform +2 curvature, strictly positive, irreducible prime `[6]`
def thm_octahedron_uniform_pos2() ->
  {(curvatures_only(Sol.solid_octahedron(Gr.VolDegree{})),
    all_edges_strictly_positive_curvature(Sol.solid_octahedron(Gr.VolDegree{})),
    ricci_pinch_step(Sol.solid_octahedron(Gr.VolDegree{})),
    ricci_decompose(6n, Sol.solid_octahedron(Gr.VolDegree{}))) ==
   (List.replicate(B.Q, 12n, B.Q.two()),
    True{},
    None{},
    Sol.ms1(6n))
   : List<&2, B.Q> & Bool & Maybe<&2, Gr.Graph> & List<&2, Nat>}:
  {==}

# 7.3 Barbell3: min curvature -2 ONLY on the bridge (2,3) -> uniquely `[3, 3]`
# (Resolves the `[3,3]` vs `[1,1,1,3]` mitosis non-confluence!)
def thm_barbell3_ricci_unique() ->
  {(min_curvature(Gr.graph_barbell3(Gr.VolDegree{})),
    min_curvature_edges(Gr.graph_barbell3(Gr.VolDegree{})),
    ricci_decompose(6n, Gr.graph_barbell3(Gr.VolDegree{}))) ==
   (Some{B.Q.neg_two()},
    Con{Gr.unit_edge(2n, 3n), Nil{}},
    Sol.ms2(3n, 3n))
   : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.4 Paw: min curvature 0 ONLY on the tail (2,3) -> uniquely `[1, 3]`
# (Resolves the 3-way `[[1,1,2], [1,3], [2,2]]` mitosis non-confluence!)
def thm_paw_ricci_unique() ->
  {(min_curvature(Gr.graph_paw(Gr.VolDegree{})),
    min_curvature_edges(Gr.graph_paw(Gr.VolDegree{})),
    ricci_decompose(6n, Gr.graph_paw(Gr.VolDegree{}))) ==
   (Some{B.Q.zero()},
    Con{Gr.unit_edge(2n, 3n), Nil{}},
    Sol.ms2(1n, 3n))
   : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.5 Triangular Prism K_3 [] K_2: min curvature -2 ONLY on the 3 rungs -> uniquely `[3, 3]`
def thm_prism3_ricci_unique() ->
  {(min_curvature(Sol.solid_prism3(Gr.VolDegree{})),
    min_curvature_edges(Sol.solid_prism3(Gr.VolDegree{})),
    ricci_decompose(6n, Sol.solid_prism3(Gr.VolDegree{}))) ==
   (Some{B.Q.neg_two()},
    Con{Gr.unit_edge(0n, 3n), Con{Gr.unit_edge(1n, 4n), Con{Gr.unit_edge(2n, 5n), Nil{}}}},
    Sol.ms2(3n, 3n))
   : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.6 Coupled Tetrahedron Pair K_4 x_1 K_4: min curvature -4 ONLY on the 4 bridges -> uniquely `[4, 4]`
def thm_k4_coupled_ricci_unique() ->
  {(min_curvature(Sol.solid_k4_coupled(B.Q.one())),
    min_curvature_edges(Sol.solid_k4_coupled(B.Q.one())),
    ricci_decompose(6n, Sol.solid_k4_coupled(B.Q.one()))) ==
   (Some{B.Q.neg_four()},
    Con{Gr.unit_edge(0n, 4n),
    Con{Gr.unit_edge(1n, 5n),
    Con{Gr.unit_edge(2n, 6n),
    Con{Gr.unit_edge(3n, 7n), Nil{}}}}},
    Sol.ms2(4n, 4n))
   : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.7 Path P_4 (`0-1-2-3`):
#   End edges (0,1) and (2,3): 4 - 1 - 2 + 0 = +1 (strictly positive!)
#   Middle edge (1,2):         4 - 2 - 2 + 0 =  0 (pinches!)
# Pinches ONLY (1,2) and uniquely yields two +2-curved K_2 dimers `[2, 2]`,
# resolving P_4's `[1,1,2]` vs `[2,2]` mitosis non-confluence too!
def thm_P4_ricci_result() ->
  {(curvatures_only(Gr.graph_P(4n, Gr.VolDegree{})),
    min_curvature(Gr.graph_P(4n, Gr.VolDegree{})),
    min_curvature_edges(Gr.graph_P(4n, Gr.VolDegree{})),
    ricci_decompose(6n, Gr.graph_P(4n, Gr.VolDegree{}))) ==
   (Con{B.Q.one(), Con{B.Q.zero(), Con{B.Q.one(), Nil{}}}},
    Some{B.Q.zero()},
    Con{Gr.unit_edge(1n, 2n), Nil{}},
    Sol.ms2(2n, 2n))
   : List<&2, B.Q> & Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.8 Honest Edge Case — Cube Q_3 under triangle-only Forman:
# Every edge has deg=3, T=0 -> Ric_F = -2, so all 12 edges pinch simultaneously
# and Q_3 dissolves into 8 isolated atoms `[1,1,1,1,1,1,1,1]`.
def thm_cube_ricci_dissolves() ->
  {(curvatures_only(Sol.solid_cube(Gr.VolDegree{})),
    min_curvature(Sol.solid_cube(Gr.VolDegree{})),
    ricci_decompose(6n, Sol.solid_cube(Gr.VolDegree{}))) ==
   (List.replicate(B.Q, 12n, B.Q.neg_two()),
    Some{B.Q.neg_two()},
    List.replicate(Nat, 8n, 1n))
   : List<&2, B.Q> & Maybe<&2, B.Q> & List<&2, Nat>}:
  {==}

# 7.9 2D Square-Face Diagnosis on Cube Q_3 & Cycle C_4:
# Every edge of Q_3 bounds 2 chordless square faces (edge_quads == 2),
# lifting 2D CW Forman-Ricci curvature from -2 to uniform +2 (prime Platonic solid!).
# Likewise C_4 dissolves under triangle-only Forman (0 -> `[1,1,1,1]`),
# while 2D square-augmented Forman lifts every edge to +2.
def thm_cube_2d_square_forman_pos2() ->
  {(edge_quads_only(Sol.solid_cube(Gr.VolDegree{})),
    curvatures_2d_only(Sol.solid_cube(Gr.VolDegree{}))) ==
   (List.replicate(Nat, 12n, 2n),
    List.replicate(B.Q, 12n, B.Q.two()))
   : List<&2, Nat> & List<&2, B.Q>}:
  {==}

def thm_C4_triangle_vs_2d_square() ->
  {(curvatures_only(Gr.graph_C(4n, Gr.VolDegree{})),
    ricci_decompose(6n, Gr.graph_C(4n, Gr.VolDegree{})),
    edge_quads_only(Gr.graph_C(4n, Gr.VolDegree{})),
    curvatures_2d_only(Gr.graph_C(4n, Gr.VolDegree{}))) ==
   (List.replicate(B.Q, 4n, B.Q.zero()),
    List.replicate(Nat, 4n, 1n),
    List.replicate(Nat, 4n, 1n),
    List.replicate(B.Q, 4n, B.Q.two()))
   : List<&2, B.Q> & List<&2, Nat> & List<&2, Nat> & List<&2, B.Q>}:
  {==}

# 7.10 Diamond (two triangles glued on diagonal (0,2)): strictly positive (+2 outer, +4 diagonal) -> Ricci-prime `[4]`
def thm_diamond_ricci_prime() ->
  {(min_curvature(Gr.graph_diamond(Gr.VolDegree{})),
    all_edges_strictly_positive_curvature(Gr.graph_diamond(Gr.VolDegree{})),
    ricci_decompose(6n, Gr.graph_diamond(Gr.VolDegree{}))) ==
   (Some{B.Q.two()},
    True{},
    Sol.ms1(4n))
   : Maybe<&2, B.Q> & Bool & List<&2, Nat>}:
  {==}

# 7.11 Two-Stage Cascading Ricci Surgery (`K_4` single-bridged to `paw`):
#   Wave 1: min curvature -3 ONLY on bridge (0,4) -> splits into `K_4` + `paw`
#   Wave 2: `K_4` halts as prime `[4]`; `paw` pinches tail (6,7) (curv 0) -> `K_3` + `K_1`
#   Result: uniquely `[1, 3, 4]`!
def thm_two_stage_ricci_surgery() ->
  {(min_curvature(Gr.couple_graphs(Sol.solid_tetrahedron(Gr.VolDegree{}), Gr.graph_paw(Gr.VolDegree{}), B.Q.one(), Gr.BridgeSingle{})),
    min_curvature_edges(Gr.couple_graphs(Sol.solid_tetrahedron(Gr.VolDegree{}), Gr.graph_paw(Gr.VolDegree{}), B.Q.one(), Gr.BridgeSingle{})),
    ricci_decompose(6n, Gr.couple_graphs(Sol.solid_tetrahedron(Gr.VolDegree{}), Gr.graph_paw(Gr.VolDegree{}), B.Q.one(), Gr.BridgeSingle{}))) ==
   (Some{B.Q.neg(B.Q.three())},
    Con{Gr.unit_edge(0n, 4n), Nil{}},
    Sol.ms3(1n, 3n, 4n))
   : Maybe<&2, B.Q> & List<&2, Gr.Edge> & List<&2, Nat>}:
  {==}

# 7.12 Continuous Ricci Weight Flow (`ricci_flow_step`) Neck-Pinching & Core-Strengthening:
#   - Tetrahedron at dt = 1/4: all 6 edges strengthen from 1 -> 2
#   - Barbell3 at dt = 1/2:    bridge drops to 0 (pinched), leaving `[3, 3]`
#   - Prism3 at dt = 1/2:      3 rungs drop to 0 (pinched), leaving `[3, 3]`
#   - K_4 x_1 K_4 at dt = 1/4: 4 bridges drop to 0 (pinched), 12 core edges strengthen to 3/2, leaving `[4, 4]`
def thm_ricci_flow_continuous_pinch() ->
  {(edge_weights(ricci_flow_step(q_quarter(), Sol.solid_tetrahedron(Gr.VolDegree{}))),
    component_sizes(ricci_flow_step(B.Q.half(), Gr.graph_barbell3(Gr.VolDegree{}))),
    component_sizes(ricci_flow_step(B.Q.half(), Sol.solid_prism3(Gr.VolDegree{}))),
    edge_weights(ricci_flow_step(q_quarter(), Sol.solid_k4_coupled(B.Q.one()))),
    component_sizes(ricci_flow_step(q_quarter(), Sol.solid_k4_coupled(B.Q.one())))) ==
   (List.replicate(B.Q, 6n, B.Q.two()),
    Sol.ms2(3n, 3n),
    Sol.ms2(3n, 3n),
    List.replicate(B.Q, 12n, Gr.q_three_halves()),
    Sol.ms2(4n, 4n))
   : List<&2, B.Q> & List<&2, Nat> & List<&2, Nat> & List<&2, B.Q> & List<&2, Nat>}:
  {==}
