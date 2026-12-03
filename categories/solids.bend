import Base
import ./rationals.bend as B
import ./graphs.bend as Gr

# ============================================================================
# Theory of N (`ToN`) - Category Island: 3D Platonic & Hurwitz Cayley Solids
# under Spatial Cubic Mitosis (`categories/solids.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`, and
# `categories/graphs.bend` in 100% pure constructive Bend 2: ZERO axioms,
# ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory termination.
#
# Probes Wall 2 (exact dense/sparse birth thresholds beta*) and Wall 3
# (mitosis confluence vs non-confluent spatial prime factorization) on the
# canonical 3D geometric solids and Hurwitz Cayley graphs:
#   1. Tetrahedron      (`solid_tetrahedron` = K_4, 4v, 6e, 3-regular,
#                        A_4 rotational symmetry of T_3)
#   2. Triangular Prism (`solid_prism3` = K_3 [] K_2, 6v, 9e, 3-regular)
#   3. Octahedron       (`solid_octahedron` = K_{2,2,2}, 6v, 12e, 4-regular,
#                        3D dual of cube, 6 unit Hurwitz axes +-i, +-j, +-k)
#   4. Cube             (`solid_cube` = Q_3, 8v, 12e, 3-regular,
#                        8 Hurwitz signs (+-1, +-1, +-1) of T_3)
#   5. Coupled Tetrahedron Pair (`solid_k4_coupled(w)` = K_4 x_w^matching K_4,
#                        8v, 16e, V-shaped coupling phase transition at w = 2)
#
# Key certified discoveries (all checked by zero-axiom `{==}` in Bend 2):
#   - Wall 2 exact birth hierarchy (degree mode):
#       Tetrahedron (9/4 < 3, dense simplex)
#       < Octahedron (3 == 3, EXACTLY on the dense/sparse boundary!)
#       < Triangular Prism (9/2 > 3) == Cube (9/2 > 3)
#       < K_4 [] K_2 at w=1 (6 > 3)
#   - Cube-Octahedron 3D duality gap:
#       Degree mode: beta*(Octa) = 3 vs beta*(Cube) = 9/2 (exact 2:3 ratio)
#       Unit mode:   beta*(Octa) = 3/4 vs beta*(Cube) = 3/2 (exact 1:2 ratio)
#   - Coupled K_4 pair V-shaped phase transition at w = 2:
#       w = 0 -> +inf; w = 1/2 -> 21/2; w = 1 -> 6; w = 2 -> 15/4 (minimum,
#       bridge == parallel tie!); w = 3 -> 9/2 (parallel cut overtakes bridge!)
#   - Wall 3 mitosis confluence across 3D Platonic solids:
#       * Tetrahedron K_4 has ZERO confluent mitosis window below beta* = 9/4:
#         all 7 cuts tie at 9/4, so it immediately bifurcates at beta = 2
#         ([[1,3], [2,2]]) and beta = 3/2 ([[1,1,2], [2,2]]) until atomization.
#       * Octahedron K_{2,2,2} has a confluent shell window [8/3, 3) -> [[3,3]]
#         (two opposite K_3 faces), then breaks Wall 3 at 5/2 ([[2,4], [3,3]])
#         and explodes into 6-way non-confluence at beta = 2!
#       * Triangular Prism K_3 [] K_2 stays strictly confluent [[3,3]] across
#         [3, 9/2), breaks Wall 3 below 3 ([[2,2,2], [3,3]] at 8/3; 3-way at
#         5/2), and hits the SAME 6-multiset spectrum as Octahedron at beta = 2!
#       * Cube Q_3 shares beta* = 9/2 with Prism, is confluent [[4,4]] across
#         [27/8, 9/2), yet ALREADY breaks into 4-way non-confluence at beta = 3
#         ([[2,2,2,2], [2,2,4], [2,3,3], [4,4]])!
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Reduced Rational Constants, Multiset & Cut Helpers
# ----------------------------------------------------------------------------

def q_six() -> B.Q:
  B.Q.of_pos(B.Pos.six())

def q_eight_thirds() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.eight()), B.Pos.three()}

def q_fifteen_fourths() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.fifteen()), B.Pos.four()}

def q_twentyone_fourths() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.seven())), B.Pos.four()}

def q_twentyone_eighths() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.seven())), B.Pos.eight()}

def q_twentyseven_eighths() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.nine())), B.Pos.eight()}

def q_144() -> B.Q:
  B.Q.of_pos(B.Pos.mul(B.Pos.twelve(), B.Pos.twelve()))

def q_1152() -> B.Q:
  B.Q.of_pos(B.Pos.mul(B.Pos.eight(), B.Pos.mul(B.Pos.twelve(), B.Pos.twelve())))

def q_1458() -> B.Q:
  B.Q.of_pos(B.Pos.mul(B.Pos.two(), B.Pos.mul(B.Pos.nine(), B.Pos.mul(B.Pos.nine(), B.Pos.nine()))))

def q_1728() -> B.Q:
  B.Q.of_pos(B.Pos.mul(B.Pos.twelve(), B.Pos.mul(B.Pos.twelve(), B.Pos.twelve())))

# Exact critical threshold beta_crit = 3*vA*vB / ((vA + vB)*wCut) for one cut
def cut_beta_of_q(+vA: B.Q, +vB: B.Q, +wCut: B.Q) -> Maybe<&2, B.Q>:
  Gr.cut_beta_crit(vA, vB, wCut, B.Q.is_zero(wCut))

def cut_beta_of_stats(stats: B.Q & B.Q & B.Q) -> Maybe<&2, B.Q>:
  (vA, vB, wCut) = stats
  cut_beta_of_q(vA, vB, wCut)

def cut_beta_at(g: Gr.Graph, +mask: Nat) -> Maybe<&2, B.Q>:
  cut_beta_of_stats(Gr.cut_stats(g, mask))

# Predicate: a branch-size spectrum has a unique prime-size multiset (confluent)
def is_confluent(branches: List<&2, List<&2, Nat>>) -> Bool:
  match branches:
    case Nil{}:
      False{}
    case Con{_, Nil{}}:
      True{}
    case Con{_, Con{_, _}}:
      False{}

# Generic zero-cost confluence/non-confluence projection lemmas
def eq_is_confluent_true(
  -xs: List<&2, List<&2, Nat>>,
  -m: List<&2, Nat>,
  h: {xs == Con{m, Nil{}} : List<&2, List<&2, Nat>>}
) -> {is_confluent(xs) == True{} : Bool}:
  Equal.cong(List<&2, List<&2, Nat>>, Bool, is_confluent, xs, Con{m, Nil{}}, h)

def eq_is_confluent_false(
  -xs: List<&2, List<&2, Nat>>,
  -m1: List<&2, Nat>,
  -m2: List<&2, Nat>,
  -rest: List<&2, List<&2, Nat>>,
  h: {xs == Con{m1, Con{m2, rest}} : List<&2, List<&2, Nat>>}
) -> {is_confluent(xs) == False{} : Bool}:
  Equal.cong(List<&2, List<&2, Nat>>, Bool, is_confluent, xs, Con{m1, Con{m2, rest}}, h)

# Compact sorted Nat-multiset builders for branch-size spectra
def ms1(a: Nat) -> List<&2, Nat>:
  Con{a, Nil{}}

def ms2(a: Nat, b: Nat) -> List<&2, Nat>:
  Con{a, Con{b, Nil{}}}

def ms3(a: Nat, b: Nat, c: Nat) -> List<&2, Nat>:
  Con{a, Con{b, Con{c, Nil{}}}}

def ms4(a: Nat, b: Nat, c: Nat, d: Nat) -> List<&2, Nat>:
  Con{a, Con{b, Con{c, Con{d, Nil{}}}}}

def ms5(a: Nat, b: Nat, c: Nat, d: Nat, e: Nat) -> List<&2, Nat>:
  Con{a, Con{b, Con{c, Con{d, Con{e, Nil{}}}}}}

# Shared 6-way non-confluent spectrum achieved by both Octahedron & Prism at beta = 2
def six_way_spectrum_at_two() -> List<&2, List<&2, Nat>>:
  Con{ms5(1n, 1n, 1n, 1n, 2n),
  Con{ms4(1n, 1n, 1n, 3n),
  Con{ms4(1n, 1n, 2n, 2n),
  Con{ms3(1n, 2n, 3n),
  Con{ms3(2n, 2n, 2n),
  Con{ms2(3n, 3n), Nil{}}}}}}}

# ----------------------------------------------------------------------------
# 2. Canonical 3D Platonic & Hurwitz Cayley Solids
# ----------------------------------------------------------------------------

# 2.1 Tetrahedron: K_4 (4 vertices, 6 edges, 3-regular, 4 triangular faces)
# A_4 rotational symmetry of T_3.
def solid_tetrahedron_edges() -> List<&2, Gr.Edge>:
  Con{Gr.unit_edge(0n, 1n),
  Con{Gr.unit_edge(0n, 2n),
  Con{Gr.unit_edge(0n, 3n),
  Con{Gr.unit_edge(1n, 2n),
  Con{Gr.unit_edge(1n, 3n),
  Con{Gr.unit_edge(2n, 3n), Nil{}}}}}}}

def solid_tetrahedron(mode: Gr.VolumeMode) -> Gr.Graph:
  Gr.Graph{"tetrahedron", 4n, solid_tetrahedron_edges(), mode}

# 2.2 Triangular Prism: K_3 [] K_2 (6 vertices, 9 edges, 3-regular)
# Top triangle {0, 1, 2}, bottom triangle {3, 4, 5}, rungs (0,3), (1,4), (2,5).
def solid_prism3_edges() -> List<&2, Gr.Edge>:
  Con{Gr.unit_edge(0n, 1n),
  Con{Gr.unit_edge(1n, 2n),
  Con{Gr.unit_edge(0n, 2n),
  Con{Gr.unit_edge(3n, 4n),
  Con{Gr.unit_edge(4n, 5n),
  Con{Gr.unit_edge(3n, 5n),
  Con{Gr.unit_edge(0n, 3n),
  Con{Gr.unit_edge(1n, 4n),
  Con{Gr.unit_edge(2n, 5n), Nil{}}}}}}}}}}

def solid_prism3(mode: Gr.VolumeMode) -> Gr.Graph:
  Gr.Graph{"prism3", 6n, solid_prism3_edges(), mode}

# 2.3 Octahedron: K_{2,2,2} (6 vertices, 12 edges, 4-regular, 8 triangular faces)
# 3D dual of the cube; vertices = 6 unit Hurwitz imaginary axes:
#   0 = +i, 1 = -i, 2 = +j, 3 = -j, 4 = +k, 5 = -k.
# Antipodal pairs (0,1), (2,3), (4,5) are non-adjacent; all other 12 pairs connect.
def solid_octahedron_edges() -> List<&2, Gr.Edge>:
  Con{Gr.unit_edge(0n, 2n),
  Con{Gr.unit_edge(0n, 3n),
  Con{Gr.unit_edge(0n, 4n),
  Con{Gr.unit_edge(0n, 5n),
  Con{Gr.unit_edge(1n, 2n),
  Con{Gr.unit_edge(1n, 3n),
  Con{Gr.unit_edge(1n, 4n),
  Con{Gr.unit_edge(1n, 5n),
  Con{Gr.unit_edge(2n, 4n),
  Con{Gr.unit_edge(2n, 5n),
  Con{Gr.unit_edge(3n, 4n),
  Con{Gr.unit_edge(3n, 5n), Nil{}}}}}}}}}}}}}

def solid_octahedron(mode: Gr.VolumeMode) -> Gr.Graph:
  Gr.Graph{"octahedron", 6n, solid_octahedron_edges(), mode}

# 2.4 Cube: Q_3 = C_4 [] K_2 (8 vertices, 12 edges, 3-regular, 6 square faces)
# Vertices 0..7 = 3-bit Hurwitz signs ((-1)^x, (-1)^y, (-1)^z) of T_3:
#   0=(0,0,0), 1=(1,0,0), 2=(0,1,0), 3=(1,1,0),
#   4=(0,0,1), 5=(1,0,1), 6=(0,1,1), 7=(1,1,1).
def solid_cube_edges() -> List<&2, Gr.Edge>:
  Con{Gr.unit_edge(0n, 1n),
  Con{Gr.unit_edge(2n, 3n),
  Con{Gr.unit_edge(4n, 5n),
  Con{Gr.unit_edge(6n, 7n),
  Con{Gr.unit_edge(0n, 2n),
  Con{Gr.unit_edge(1n, 3n),
  Con{Gr.unit_edge(4n, 6n),
  Con{Gr.unit_edge(5n, 7n),
  Con{Gr.unit_edge(0n, 4n),
  Con{Gr.unit_edge(1n, 5n),
  Con{Gr.unit_edge(2n, 6n),
  Con{Gr.unit_edge(3n, 7n), Nil{}}}}}}}}}}}}}

def solid_cube(mode: Gr.VolumeMode) -> Gr.Graph:
  Gr.Graph{"cube", 8n, solid_cube_edges(), mode}

# 2.5 Coupled Tetrahedron Pair: K_4 x_w^matching K_4 (8 vertices, 12+4 edges)
def solid_k4_coupled_mode(w: B.Q, +mode: Gr.VolumeMode) -> Gr.Graph:
  Gr.couple_graphs(
    solid_tetrahedron(mode),
    solid_tetrahedron(mode),
    w,
    Gr.BridgeMatching{})

def solid_k4_coupled(w: B.Q) -> Gr.Graph:
  solid_k4_coupled_mode(w, Gr.VolDegree{})

# ----------------------------------------------------------------------------
# 3. Structural Regularity & Edge-Count Invariants (Zero-Axiom `{==}`)
# ----------------------------------------------------------------------------

def thm_tetrahedron_3regular() ->
  {Gr.vertex_volumes(solid_tetrahedron(Gr.VolDegree{})) ==
   List.replicate(B.Q, 4n, B.Q.three()) : List<&2, B.Q>}:
  {==}

def thm_prism3_3regular() ->
  {Gr.vertex_volumes(solid_prism3(Gr.VolDegree{})) ==
   List.replicate(B.Q, 6n, B.Q.three()) : List<&2, B.Q>}:
  {==}

def thm_octahedron_4regular() ->
  {Gr.vertex_volumes(solid_octahedron(Gr.VolDegree{})) ==
   List.replicate(B.Q, 6n, B.Q.four()) : List<&2, B.Q>}:
  {==}

def thm_cube_3regular() ->
  {Gr.vertex_volumes(solid_cube(Gr.VolDegree{})) ==
   List.replicate(B.Q, 8n, B.Q.three()) : List<&2, B.Q>}:
  {==}

def thm_solid_edge_counts() ->
  {(List.length(&2, Gr.Edge, solid_tetrahedron_edges()),
    List.length(&2, Gr.Edge, solid_prism3_edges()),
    List.length(&2, Gr.Edge, solid_octahedron_edges()),
    List.length(&2, Gr.Edge, solid_cube_edges())) ==
   (6n, 9n, 12n, 12n) : Nat & Nat & Nat & Nat}:
  {==}

# ----------------------------------------------------------------------------
# 4. Wall 2: Exact Birth Thresholds & Cut Spectra (Degree & Unit Modes)
# ----------------------------------------------------------------------------

# 4.1 Tetrahedron K_4: beta* = 9/4 (degree, < 3 dense simplex matching T_3's 3/mu)
#                      beta* = 3/4 (unit)
def thm_tetrahedron_birth_degree() ->
  {Gr.birth_beta(solid_tetrahedron(Gr.VolDegree{})) == Some{Gr.q_nine_fourths()} : Maybe<&2, B.Q>}:
  {==}

def thm_tetrahedron_birth_unit() ->
  {Gr.birth_beta(solid_tetrahedron(Gr.VolUnit{})) == Some{Gr.q_three_fourths()} : Maybe<&2, B.Q>}:
  {==}

def thm_tetrahedron_prime_at_birth() ->
  {Gr.winning_cuts(solid_tetrahedron(Gr.VolDegree{}), Gr.q_nine_fourths()) == Nil{} : List<&2, Gr.WinCut>}:
  {==}

# All 7 non-trivial cuts of K_4 (four 1|3 and three 2|2) share beta_crit = 9/4,
# so all 7 simultaneously activate the instant beta drops below 9/4.
def thm_tetrahedron_all_7_cuts_win_at_two() ->
  {List.length(&2, Gr.WinCut, Gr.winning_cuts(solid_tetrahedron(Gr.VolDegree{}), B.Q.two())) == 7n : Nat}:
  {==}

# 4.2 Octahedron K_{2,2,2}: beta* = 3 (degree, EXACTLY ON DENSE/SPARSE WALL!)
#                           beta* = 3/4 (unit, same as K_4 before d=4 scaling)
def thm_octahedron_birth_degree() ->
  {Gr.birth_beta(solid_octahedron(Gr.VolDegree{})) == Some{B.Q.three()} : Maybe<&2, B.Q>}:
  {==}

def thm_octahedron_birth_unit() ->
  {Gr.birth_beta(solid_octahedron(Gr.VolUnit{})) == Some{Gr.q_three_fourths()} : Maybe<&2, B.Q>}:
  {==}

def thm_octahedron_prime_at_birth() ->
  {Gr.winning_cuts(solid_octahedron(Gr.VolDegree{}), B.Q.three()) == Nil{} : List<&2, Gr.WinCut>}:
  {==}

# Full 5-class cut spectrum of the Octahedron (degree mode):
#   mask 21 {+i,+j,+k}   (3|3 face pair):   w=6 -> beta_crit = 3    (4 cuts)
#   mask  5 {+i,+j}      (2|4 adjacent):    w=6 -> beta_crit = 8/3  (12 cuts)
#   mask  1 {+i}         (1|5 single axis): w=4 -> beta_crit = 5/2  (6 cuts)
#   mask  7 {+i,-i,+j}   (3|3 non-face):    w=8 -> beta_crit = 9/4  (6 cuts)
#   mask  3 {+i,-i}      (2|4 antipodal):   w=8 -> beta_crit = 2    (3 cuts)
def thm_octahedron_five_cut_classes() ->
  {(cut_beta_at(solid_octahedron(Gr.VolDegree{}), 21n),
    cut_beta_at(solid_octahedron(Gr.VolDegree{}), 5n),
    cut_beta_at(solid_octahedron(Gr.VolDegree{}), 1n),
    cut_beta_at(solid_octahedron(Gr.VolDegree{}), 7n),
    cut_beta_at(solid_octahedron(Gr.VolDegree{}), 3n)) ==
   (Some{B.Q.three()},
    Some{q_eight_thirds()},
    Some{Gr.q_five_halves()},
    Some{Gr.q_nine_fourths()},
    Some{B.Q.two()})
   : Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>}:
  {==}

# 4.3 Triangular Prism K_3 [] K_2: beta* = 9/2 (degree, > 3 sparse regime)
#                                  beta* = 3/2 (unit)
def thm_prism3_birth_degree() ->
  {Gr.birth_beta(solid_prism3(Gr.VolDegree{})) == Some{Gr.q_nine_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_prism3_birth_unit() ->
  {Gr.birth_beta(solid_prism3(Gr.VolUnit{})) == Some{Gr.q_three_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_prism3_prime_at_birth() ->
  {Gr.winning_cuts(solid_prism3(Gr.VolDegree{}), Gr.q_nine_halves()) == Nil{} : List<&2, Gr.WinCut>}:
  {==}

# Unique maximal rung cut (mask 7 = {0,1,2}) matches K_3 x_1^matching K_3
def thm_prism3_matches_coupled_K3_birth() ->
  {Gr.birth_beta(Gr.couple_graphs(
     Gr.graph_K(3n, Gr.VolDegree{}),
     Gr.graph_K(3n, Gr.VolDegree{}),
     B.Q.one(),
     Gr.BridgeMatching{})) == Some{Gr.q_nine_halves()} : Maybe<&2, B.Q>}:
  {==}

# 4.4 Cube Q_3 (8 vertices, 127 non-trivial cuts checked exhaustively!):
#     beta* = 9/2 (degree, ties Prism!)
#     beta* = 3/2 (unit, exact 2:1 duality ratio vs Octahedron 3/4!)
def thm_cube_birth_degree() ->
  {Gr.birth_beta(solid_cube(Gr.VolDegree{})) == Some{Gr.q_nine_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_cube_birth_unit() ->
  {Gr.birth_beta(solid_cube(Gr.VolUnit{})) == Some{Gr.q_three_halves()} : Maybe<&2, B.Q>}:
  {==}

# Key geometric cuts of the Cube Q_3 (degree mode):
#   mask  15 {0,1,2,3}   (4|4 z=0 face):   w=4  -> beta_crit = 9/2
#   mask   3 {0,1}       (2|6 edge peel):  w=4  -> beta_crit = 27/8
#   mask   7 {0,1,2}     (3|5 P_3 peel):   w=5  -> beta_crit = 27/8
#   mask   1 {0}         (1|7 corner):     w=3  -> beta_crit = 21/8
#   mask 105 {0,3,5,6}   (4|4 parity):     w=12 -> beta_crit = 3/2
def thm_cube_key_cuts() ->
  {(cut_beta_at(solid_cube(Gr.VolDegree{}), 15n),
    cut_beta_at(solid_cube(Gr.VolDegree{}), 3n),
    cut_beta_at(solid_cube(Gr.VolDegree{}), 7n),
    cut_beta_at(solid_cube(Gr.VolDegree{}), 1n),
    cut_beta_at(solid_cube(Gr.VolDegree{}), 105n)) ==
   (Some{Gr.q_nine_halves()},
    Some{q_twentyseven_eighths()},
    Some{q_twentyseven_eighths()},
    Some{q_twentyone_eighths()},
    Some{Gr.q_three_halves()})
   : Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>}:
  {==}

# 4.5 Coupled Tetrahedron Pair K_4 x_w^matching K_4 (8 vertices, 127 cuts):
# V-shaped non-monotonic coupling phase transition at w = 2!
#   - Bridge cut (mask 15 = {0,1,2,3}): beta_bridge(w)   = 3(3+w)/(2w)
#   - Parallel cut (mask 17 = {0,4}):   beta_parallel(w) = 3(3+w)/4
#   They cross at w = 2 with global minimum beta* = 15/4!
def thm_k4_coupled_zero_disconnected() ->
  {Gr.birth_beta(solid_k4_coupled(B.Q.zero())) == None{} : Maybe<&2, B.Q>}:
  {==}

def thm_k4_coupled_half_birth() ->
  {Gr.birth_beta(solid_k4_coupled(B.Q.half())) == Some{Gr.q_twentyone_halves()} : Maybe<&2, B.Q>}:
  {==}

def thm_k4_coupled_one_birth() ->
  {Gr.birth_beta(solid_k4_coupled(B.Q.one())) == Some{q_six()} : Maybe<&2, B.Q>}:
  {==}

def thm_k4_coupled_two_birth() ->
  {Gr.birth_beta(solid_k4_coupled(B.Q.two())) == Some{q_fifteen_fourths()} : Maybe<&2, B.Q>}:
  {==}

def thm_k4_coupled_three_birth() ->
  {Gr.birth_beta(solid_k4_coupled(B.Q.three())) == Some{Gr.q_nine_halves()} : Maybe<&2, B.Q>}:
  {==}

# Direct bridge-vs-parallel crossover witness at w = 1, 2, 3, 4:
#   w = 1: bridge = 6    > parallel = 3    (inter-K_4 cut dominates)
#   w = 2: bridge = 15/4 == parallel = 15/4 (exact phase-transition tie!)
#   w = 3: bridge = 3    < parallel = 9/2  (intra-K_4 parallel cut overtakes!)
#   w = 4: parallel = 21/4 (continues rising linearly as 3(3+w)/4!)
def thm_k4_coupled_phase_transition_crossover() ->
  {(cut_beta_at(solid_k4_coupled(B.Q.one()), 15n),
    cut_beta_at(solid_k4_coupled(B.Q.one()), 17n),
    cut_beta_at(solid_k4_coupled(B.Q.two()), 15n),
    cut_beta_at(solid_k4_coupled(B.Q.two()), 17n),
    cut_beta_at(solid_k4_coupled(B.Q.three()), 15n),
    cut_beta_at(solid_k4_coupled(B.Q.three()), 17n),
    cut_beta_at(solid_k4_coupled(B.Q.four()), 17n)) ==
   (Some{q_six()},
    Some{B.Q.three()},
    Some{q_fifteen_fourths()},
    Some{q_fifteen_fourths()},
    Some{B.Q.three()},
    Some{Gr.q_nine_halves()},
    Some{q_twentyone_fourths()})
   : Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>
     & Maybe<&2, B.Q> & Maybe<&2, B.Q> & Maybe<&2, B.Q>}:
  {==}

# ----------------------------------------------------------------------------
# 5. Wall 3 Experiment: Mitosis Confluence on 3D Platonic Solids
# ----------------------------------------------------------------------------

# 5.1 Tetrahedron K_4 (beta* = 9/4):
# At beta = 3: already strictly prime ([[4]]).
# ZERO confluent mitosis window below birth!
# Because all 7 cuts share beta_crit = 9/4, K_4 immediately bifurcates into
# non-confluent prime factorizations below 9/4 until full atomization below 3/2.
def thm_tetrahedron_prime_at_three() ->
  {Gr.mitosis_branch_sizes(6n, solid_tetrahedron(Gr.VolDegree{}), B.Q.three()) ==
   Con{ms1(4n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_tetrahedron_nonconfluent_at_two() ->
  {Gr.mitosis_branch_sizes(6n, solid_tetrahedron(Gr.VolDegree{}), B.Q.two()) ==
   Con{ms2(1n, 3n), Con{ms2(2n, 2n), Nil{}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_tetrahedron_nonconfluent_at_three_halves() ->
  {Gr.mitosis_branch_sizes(6n, solid_tetrahedron(Gr.VolDegree{}), Gr.q_three_halves()) ==
   Con{ms3(1n, 1n, 2n), Con{ms2(2n, 2n), Nil{}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_tetrahedron_confluent_atomic_at_one() ->
  {Gr.mitosis_branch_sizes(6n, solid_tetrahedron(Gr.VolDegree{}), B.Q.one()) ==
   Con{ms4(1n, 1n, 1n, 1n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_tetrahedron_greedy_at_two() ->
  {Gr.mitosis_greedy(6n, solid_tetrahedron(Gr.VolDegree{}), B.Q.two()) ==
   Gr.MSplit{q_six(), q_six(), B.Q.four(), q_144(), Gr.MitLeaf{2n, 1n}, Gr.MitLeaf{2n, 1n}}
   : Gr.MitosisTree}:
  {==}

# 5.2 Octahedron K_{2,2,2} (beta* = 3):
# At beta = 3: prime right on the dense/sparse boundary ([[6]]).
# Upper confluent shell window [8/3, 3) -> [[3, 3]] (two opposite K_3 faces).
# Wall 3 breaks below 8/3:
#   - beta = 5/2 -> [[2, 4], [3, 3]] (2-way: K_2 + diamond vs K_3 + K_3)
#   - beta = 2   -> 6-way non-confluent!
def thm_octahedron_prime_at_three() ->
  {Gr.mitosis_branch_sizes(6n, solid_octahedron(Gr.VolDegree{}), B.Q.three()) ==
   Con{ms1(6n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_octahedron_confluent_at_eight_thirds() ->
  {Gr.mitosis_branch_sizes(6n, solid_octahedron(Gr.VolDegree{}), q_eight_thirds()) ==
   Con{ms2(3n, 3n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_octahedron_nonconfluent_at_five_halves() ->
  {Gr.mitosis_branch_sizes(6n, solid_octahedron(Gr.VolDegree{}), Gr.q_five_halves()) ==
   Con{ms2(2n, 4n), Con{ms2(3n, 3n), Nil{}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_octahedron_6way_nonconfluent_at_two() ->
  {Gr.mitosis_branch_sizes(6n, solid_octahedron(Gr.VolDegree{}), B.Q.two()) ==
   six_way_spectrum_at_two() : List<&2, List<&2, Nat>>}:
  {==}

def thm_octahedron_greedy_at_five_halves() ->
  {Gr.mitosis_greedy(6n, solid_octahedron(Gr.VolDegree{}), Gr.q_five_halves()) ==
   Gr.MSplit{B.Q.of_pos(B.Pos.twelve()), B.Q.of_pos(B.Pos.twelve()), q_six(), q_1728(),
             Gr.MitLeaf{3n, 3n}, Gr.MitLeaf{3n, 3n}} : Gr.MitosisTree}:
  {==}

# 5.3 Triangular Prism K_3 [] K_2 (beta* = 9/2):
# Wide confluent upper phase [3, 9/2) -> [[3, 3]] (unique rung cut into K_3 + K_3).
# Wall 3 breaks below the dense/sparse boundary beta = 3:
#   - beta = 8/3 -> [[2, 2, 2], [3, 3]]
#   - beta = 5/2 -> [[1, 2, 3], [2, 2, 2], [3, 3]]
#   - beta = 2   -> 6-way non-confluent (identical 6-multiset spectrum to Octahedron!)
def thm_prism3_confluent_at_four() ->
  {Gr.mitosis_branch_sizes(6n, solid_prism3(Gr.VolDegree{}), B.Q.four()) ==
   Con{ms2(3n, 3n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_prism3_confluent_at_three() ->
  {Gr.mitosis_branch_sizes(6n, solid_prism3(Gr.VolDegree{}), B.Q.three()) ==
   Con{ms2(3n, 3n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_prism3_nonconfluent_at_eight_thirds() ->
  {Gr.mitosis_branch_sizes(6n, solid_prism3(Gr.VolDegree{}), q_eight_thirds()) ==
   Con{ms3(2n, 2n, 2n), Con{ms2(3n, 3n), Nil{}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_prism3_nonconfluent_at_five_halves() ->
  {Gr.mitosis_branch_sizes(6n, solid_prism3(Gr.VolDegree{}), Gr.q_five_halves()) ==
   Con{ms3(1n, 2n, 3n), Con{ms3(2n, 2n, 2n), Con{ms2(3n, 3n), Nil{}}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_prism3_6way_nonconfluent_at_two() ->
  {Gr.mitosis_branch_sizes(6n, solid_prism3(Gr.VolDegree{}), B.Q.two()) ==
   six_way_spectrum_at_two() : List<&2, List<&2, Nat>>}:
  {==}

def thm_prism3_greedy_at_three() ->
  {Gr.mitosis_greedy(6n, solid_prism3(Gr.VolDegree{}), B.Q.three()) ==
   Gr.MSplit{B.Q.of_pos(B.Pos.nine()), B.Q.of_pos(B.Pos.nine()), B.Q.three(), q_1458(),
             Gr.MitLeaf{3n, 3n}, Gr.MitLeaf{3n, 3n}} : Gr.MitosisTree}:
  {==}

# 5.4 Cube Q_3 (beta* = 9/2):
# Confluent coordinate-hyperplane bisection across [27/8, 9/2) -> [[4, 4]]
# (two opposite C_4 faces), yet ALREADY 4-way non-confluent right at the
# dense/sparse boundary beta = 3!
def thm_cube_confluent_at_four() ->
  {Gr.mitosis_branch_sizes(4n, solid_cube(Gr.VolDegree{}), B.Q.four()) ==
   Con{ms2(4n, 4n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_cube_confluent_at_twentyseven_eighths() ->
  {Gr.mitosis_branch_sizes(4n, solid_cube(Gr.VolDegree{}), q_twentyseven_eighths()) ==
   Con{ms2(4n, 4n), Nil{}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_cube_4way_nonconfluent_at_three() ->
  {Gr.mitosis_branch_sizes(4n, solid_cube(Gr.VolDegree{}), B.Q.three()) ==
   Con{ms4(2n, 2n, 2n, 2n),
   Con{ms3(2n, 2n, 4n),
   Con{ms3(2n, 3n, 3n),
   Con{ms2(4n, 4n), Nil{}}}}} : List<&2, List<&2, Nat>>}:
  {==}

def thm_cube_greedy_at_four() ->
  {Gr.mitosis_greedy(4n, solid_cube(Gr.VolDegree{}), B.Q.four()) ==
   Gr.MSplit{B.Q.of_pos(B.Pos.twelve()), B.Q.of_pos(B.Pos.twelve()), B.Q.four(), q_1152(),
             Gr.MitLeaf{4n, 4n}, Gr.MitLeaf{4n, 4n}} : Gr.MitosisTree}:
  {==}
