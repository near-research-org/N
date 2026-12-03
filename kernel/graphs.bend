import Base
import ./rationals.bend as B

# ============================================================================
# Theory of N (`ToN`) - Category Island: Core Rational Weighted Graph Data
# (`kernel/graphs.bend`)
#
# Built directly on `Base` and `kernel/rationals.bend` in 100% pure
# constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination.
#
# Core graph types, vertex volume calculation, preset graph families, and
# thin `B.Q.*` aliases used by `kernel/curvature_fta.bend` and
# `kernel/unification.bend`. (Mitosis search & `Pos` GCD live in
# `stdlib/graph_mitosis.bend`.)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Thin Rational Aliases
# ----------------------------------------------------------------------------

def q_lt(+a: B.Q, +b: B.Q) -> Bool:
  B.Q.dec_lt(a, b)

def q_nine_halves() -> B.Q:
  B.Q.nine_halves()

def q_nine_fourths() -> B.Q:
  B.Q.nine_fourths()

# ----------------------------------------------------------------------------
# 2. Core Data Types (All `Data`-kinded)
# ----------------------------------------------------------------------------

type VolumeMode is Data:
  VolDegree{}
  VolUnit{}

type Edge is Data:
  Edge{u: Nat, v: Nat, w: B.Q}

type Graph is Data:
  Graph{name: String, n: Nat, edges: List<&2, Edge>, mode: VolumeMode}

def graph_name(g: Graph) -> String:
  Graph{name, _, _, _} = g
  name

def graph_n(g: Graph) -> Nat:
  Graph{_, n, _, _} = g
  n

def graph_edges(g: Graph) -> List<&2, Edge>:
  Graph{_, _, edges, _} = g
  edges

def graph_mode(g: Graph) -> VolumeMode:
  Graph{_, _, _, mode} = g
  mode

# ----------------------------------------------------------------------------
# 3. Exact Vertex Volumes
# ----------------------------------------------------------------------------

def list_add_at(xs: List<&2, B.Q>, idx: Nat, w: B.Q) -> List<&2, B.Q>:
  match xs idx:
    case Nil{} _:
      Nil{}
    case Con{x, rest} 0n:
      Con{B.Q.add(x, w), rest}
    case Con{x, rest} 1n+p:
      Con{x, list_add_at(rest, p, w)}

def accum_degrees(edges: List<&2, Edge>, vols: List<&2, B.Q>) -> List<&2, B.Q>:
  match edges:
    case Nil{}:
      vols
    case Con{Edge{u, v, +w}, rest}:
      accum_degrees(rest, list_add_at(list_add_at(vols, u, w), v, w))

def vertex_volumes_of(n: Nat, edges: List<&2, Edge>, mode: VolumeMode) -> List<&2, B.Q>:
  match mode:
    case VolUnit{}:
      List.replicate(B.Q, n, B.Q.one())
    case VolDegree{}:
      accum_degrees(edges, List.replicate(B.Q, n, B.Q.zero()))

def vertex_volumes(g: Graph) -> List<&2, B.Q>:
  match g:
    case Graph{_, n, edges, mode}:
      vertex_volumes_of(n, edges, mode)

# ----------------------------------------------------------------------------
# 4. Preset Graph Families
# ----------------------------------------------------------------------------

def unit_edge(u: Nat, v: Nat) -> Edge:
  Edge{u, v, B.Q.one()}

def complete_edges_from(rem: Nat, +i: Nat, +j: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, j, B.Q.one()}, complete_edges_from(r, i, 1n+j)}

def complete_edges_go(+rem: Nat, +i: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      List.append(&2, Edge, complete_edges_from(r, i, 1n+i), complete_edges_go(r, 1n+i))

def graph_K(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"K" ++ Nat.show(n), n, complete_edges_go(n, 0n), mode}

def path_edges_go(rem: Nat, +i: Nat) -> List<&2, Edge>:
  match rem:
    case 0n:
      Nil{}
    case 1n+r:
      Con{Edge{i, 1n+i, B.Q.one()}, path_edges_go(r, 1n+i)}

def path_edges(n: Nat) -> List<&2, Edge>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      path_edges_go(p, 0n)

def graph_P(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"P" ++ Nat.show(n), n, path_edges(n), mode}

def cycle_edges(+n: Nat) -> List<&2, Edge>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match p:
        case 0n:
          Nil{}
        case 1n+q:
          match q:
            case 0n:
              Con{Edge{0n, 1n, B.Q.one()}, Nil{}}
            case 1n+r:
              +nn = {3n+r : Nat}
              List.append(&2, Edge, path_edges(nn), Con{Edge{0n, 2n+r, B.Q.one()}, Nil{}})

def graph_C(+n: Nat, mode: VolumeMode) -> Graph:
  Graph{"C" ++ Nat.show(n), n, cycle_edges(n), mode}

def graph_barbell3(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(1n, 2n), Con{unit_edge(0n, 2n),
           Con{unit_edge(3n, 4n), Con{unit_edge(4n, 5n), Con{unit_edge(3n, 5n),
           Con{unit_edge(2n, 3n), Nil{}}}}}}}} : List<&2, Edge>}
  Graph{"barbell3", 6n, edges, mode}

def graph_diamond(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(0n, 2n), Con{unit_edge(0n, 3n),
           Con{unit_edge(1n, 2n), Con{unit_edge(2n, 3n), Nil{}}}}}} : List<&2, Edge>}
  Graph{"diamond", 4n, edges, mode}

def graph_paw(mode: VolumeMode) -> Graph:
  edges = {Con{unit_edge(0n, 1n), Con{unit_edge(1n, 2n),
           Con{unit_edge(0n, 2n), Con{unit_edge(2n, 3n), Nil{}}}}} : List<&2, Edge>}
  Graph{"paw", 4n, edges, mode}
