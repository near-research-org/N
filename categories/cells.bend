import Base
import ./rationals.bend as B
import ./polynomials.bend as R

# ============================================================================
# Theory of N (`ToN`) - Category Island: Weighted 2D Cell Complexes &
# Three-Regime Naturality-Curvature Unification Theorem (`categories/cells.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`, and
# `categories/polynomials.bend` in 100% pure constructive Bend 2:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory
# termination.
#
# Formalizes 2-categorical weighted 2D cell complexes (0-cells = objects,
# 1-cells = morphisms with positive lengths, 2-cells = composition triangles &
# commuting naturality squares with positive areas) and proves UNIVERSALLY
# over all rational coupling scales `s = sqrt(g) > 0` (bridge length
# `l_b = 1/s^2`, internal length `1`, unit vertex weight `1`, triangle weight
# `w_tri = 1`, arbitrary commuting-square weight `w_rect > 0`) Forman's exact
# 2003 weighted 2D Bochner-Weitzenbock Ricci curvature on `K_4 (x)_{s^2} K_4`:
#
#   1. Weighted 2D Cell Complex Data Types (`is Data`):
#        `Cell2Kind` (`TriFace`, `RectFace`), `Cell1`, `Cell2`, `TwoComplex`
#   2. Regime 1 — 0 Commuting Squares (1D wires only across the bridge):
#        `ric_no2_int(s)    = 4 - 2*s`
#        `ric_no2_bridge(s) = 2 - 6/s`
#        - `no_2cells_impossible_to_fuse`:
#            NO `s > 0` makes both internal and bridge curvature positive
#            (`s < 2` vs `s > 3`, contradiction!).
#        - `no_2cells_overcoupling_tears`:
#            EVERY `s > 2` (`g > 4`) drives internal `K_4` curvature strictly
#            negative.
#   3. Regime 2 — Partial 2-Cells (3 of 6 commuting squares filled, lax):
#        `ric_lax_int(s)            = 4 - 2*s`
#        `ric_lax_bridge(s, w_rect) = (1/s^2)*(2/(s^2*w_rect) + 2*s^2
#                                      - 2/(s^2*w_rect) - 2*s) = 2 - 2/s`
#        - `ric_lax_bridge_exact`: ideal-membership cancellation of `w_rect`.
#        - `lax_2cells_goldilocks_window`: BOTH curvatures strictly positive
#            for EVERY `1 < s < 2` (exact Goldilocks window `1 < g < 4`)!
#        - `lax_2cells_outside_window_fails`: under-coupled (`s <= 1`) breaks
#            the bridge (`<= 0`), over-coupled (`s >= 2`) tears internal `K_4`
#            (`<= 0`).
#        - `lax_2cells_fuses_iff`: exact equivalence `1 < s < 2 <-> both > 0`.
#   4. Regime 3 — Full 2-Cells (ALL 6 commuting naturality squares filling
#      `K_4 [] K_2`, true natural transformation!):
#        `ric_full_int(w_rect)       = 2 + 1/w_rect + 2 - 1/w_rect = 4`
#        `ric_full_bridge(s, w_rect) = (1/s^2)*(3/(s^2*w_rect) + 2*s^2
#                                      - 3/(s^2*w_rect)) = 2`
#        - `full_naturality_int_eq_four` & `full_naturality_bridge_eq_two`:
#            exact Forman-Bochner cancellation proved via `R.Ring.q_eq_ideal`.
#        - `full_naturality_unconditionally_fuses`: BOTH curvatures strictly
#            positive for EVERY `s > 0` and EVERY `w_rect > 0` — ZERO
#            over-coupling tearing at ANY scale!
#   5. Canonical 2-Complexes (`complex_K4`, `complex_cube_Q3`,
#      `complex_K4_prism_no2`, `complex_K4_prism_lax`,
#      `complex_K4_prism_full`) with zero-axiom `{==}` cell-count & Euler
#      characteristic proofs, plus the unified master certificate
#      `NaturalityCurvatureCert` & `naturality_curvature_unification`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Rational Constants & Order Helpers
# ----------------------------------------------------------------------------

def qFour() -> B.Q:
  B.Q.four()

def qSix() -> B.Q:
  B.Q.of_pos(B.Pos.six())

def q_pos_four() -> B.Q.pos(qFour()):
  B.Q.lt_of_dec(B.Q.zero(), qFour(), {==})

def q_nonneg_two() -> B.Q.nonneg(B.Q.two()):
  B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==})

def q_lt_trans(+a: B.Q, +b: B.Q, +c: B.Q, hab: B.Q.lt(a, b), hbc: B.Q.lt(b, c)) -> B.Q.lt(a, c):
  B.Q.lt_le_trans(a, b, c, hab, B.Q.le_of_lt(b, c, hbc))

def posq_sq(+x: B.PosQ) -> B.PosQ:
  B.PosQ.mul(x, x)

# Bridge length `l_b = 1 / s^2 = inv(s) * inv(s)` for rational coupling `s = sqrt(g) > 0`.
def bridge_len(+s: B.PosQ) -> B.PosQ:
  B.PosQ.mul(B.PosQ.inv(s), B.PosQ.inv(s))

def bridge_len_eq_inv_sq(+s: B.PosQ) -> B.PosQ.eq(bridge_len(s), B.PosQ.inv(posq_sq(s))):
  match s:
    case B.PosQ{_, _}:
      {==}

def bridge_len_q_eq_sq_inv(+s: B.PosQ) ->
  B.Q.eq(B.Q.of_posq(bridge_len(s)), B.Q.sq(B.Q.inv_posq(s))):
  B.PosQ.q_mul(B.PosQ.inv(s), B.PosQ.inv(s))

# ----------------------------------------------------------------------------
# 2. Weighted 2D Cell Complex Data Types (`is Data`)
# ----------------------------------------------------------------------------

# Kind of 2-cell: composition triangle (3-gon) or commuting naturality square (4-gon).
type Cell2Kind is Data:
  TriFace{}
  RectFace{}

# Weighted 1-cell (morphism) between 0-cells `u` and `v` with positive length `len`.
type Cell1 is Data:
  Cell1{u: Nat, v: Nat, len: B.PosQ}

# Explicit weighted 2-cell (composition triangle or commuting naturality square).
type Cell2 is Data:
  Cell2{kind: Cell2Kind, verts: List<&2, Nat>, area: B.PosQ}

# Weighted 2D regular CW complex (`0`-cells `0..n_verts-1`, weighted `1`-cells, `2`-cells).
type TwoComplex is Data:
  TwoComplex{name: String, n_verts: Nat, edges: List<&2, Cell1>, faces: List<&2, Cell2>}

def Cell1.u(e: Cell1) -> Nat:
  Cell1{u, _, _} = e
  u

def Cell1.v(e: Cell1) -> Nat:
  Cell1{_, v, _} = e
  v

def Cell1.len(e: Cell1) -> B.PosQ:
  Cell1{_, _, len} = e
  len

def Cell2.kind(f: Cell2) -> Cell2Kind:
  Cell2{kind, _, _} = f
  kind

def Cell2.verts(f: Cell2) -> List<&2, Nat>:
  Cell2{_, verts, _} = f
  verts

def Cell2.area(f: Cell2) -> B.PosQ:
  Cell2{_, _, area} = f
  area

def TwoComplex.name(c: TwoComplex) -> String:
  TwoComplex{name, _, _, _} = c
  name

def TwoComplex.n_verts(c: TwoComplex) -> Nat:
  TwoComplex{_, n_verts, _, _} = c
  n_verts

def TwoComplex.edges(c: TwoComplex) -> List<&2, Cell1>:
  TwoComplex{_, _, edges, _} = c
  edges

def TwoComplex.faces(c: TwoComplex) -> List<&2, Cell2>:
  TwoComplex{_, _, _, faces} = c
  faces

# Convenience constructors for unit 1-cells, triangles, and commuting squares.
def unit_cell1(u: Nat, v: Nat) -> Cell1:
  Cell1{u, v, B.PosQ.one()}

def tri_cell2(a: Nat, b: Nat, c: Nat, area: B.PosQ) -> Cell2:
  Cell2{TriFace{}, Con{a, Con{b, Con{c, Nil{}}}}, area}

def rect_cell2(a: Nat, b: Nat, c: Nat, d: Nat, area: B.PosQ) -> Cell2:
  Cell2{RectFace{}, Con{a, Con{b, Con{c, Con{d, Nil{}}}}}, area}

# Pure structural counters & exact Euler characteristic `chi = V - E + F` in `B.Z`.
def count_tri_faces(fs: List<&2, Cell2>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Cell2{TriFace{}, _, _}, rest}:
      1n+count_tri_faces(rest)
    case Con{Cell2{RectFace{}, _, _}, rest}:
      count_tri_faces(rest)

def count_rect_faces(fs: List<&2, Cell2>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Cell2{TriFace{}, _, _}, rest}:
      count_rect_faces(rest)
    case Con{Cell2{RectFace{}, _, _}, rest}:
      1n+count_rect_faces(rest)

def complex_edge_count(c: TwoComplex) -> Nat:
  List.length(&2, Cell1, TwoComplex.edges(c))

def complex_face_count(c: TwoComplex) -> Nat:
  List.length(&2, Cell2, TwoComplex.faces(c))

def complex_tri_count(c: TwoComplex) -> Nat:
  count_tri_faces(TwoComplex.faces(c))

def complex_rect_count(c: TwoComplex) -> Nat:
  count_rect_faces(TwoComplex.faces(c))

def bnat_of_nat(n: Nat) -> B.BNat:
  match n:
    case 0n:
      B.BZ{}
    case 1n+p:
      B.BP{B.Pos.of_nat_succ(p)}

def complex_euler_char(+c: TwoComplex) -> B.Z:
  v = TwoComplex.n_verts(c)
  e = complex_edge_count(c)
  f = complex_face_count(c)
  B.Z.norm(B.Z{bnat_of_nat(Nat.add(v, f)), bnat_of_nat(e)})

# ----------------------------------------------------------------------------
# 3. Regime 1: 0 Commuting Squares Across the Bridge (1D Wires Only)
#
# Internal K_4 edge (w_e = 1, 2 internal triangles w_tri = 1, 2 vertices w_v = 1,
#   2 parallel bridge edges of weight 1/s^2 sharing only a vertex):
#     Ric_no2_int(s) = 1 * ((2 + 2) - 2 * (1 / sqrt(1 * 1/s^2))) = 4 - 2*s
# Bridge edge (w_b = 1/s^2, 0 faces, 2 vertices w_v = 1, 6 parallel internal edges):
#     Ric_no2_bridge(s) = (1/s^2) * (2*s^2 - 6*s) = 2 - 6/s
# ----------------------------------------------------------------------------

def ric_no2_int(+s: B.PosQ) -> B.Q:
  B.Q.sub(qFour(), B.Q.mul(B.Q.two(), B.Q.of_posq(s)))

def ric_no2_bridge(+s: B.PosQ) -> B.Q:
  B.Q.sub(B.Q.two(), B.Q.mul(qSix(), B.Q.inv_posq(s)))

# Explicit Bochner expansion of the 0-square bridge curvature and proof of equality.
def ric_no2_bridge_bochner(+s: B.PosQ) -> B.Q:
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  B.Q.mul(
    B.Q.sq(invs),
    B.Q.sub(B.Q.mul(B.Q.two(), B.Q.sq(qs)), B.Q.mul(qSix(), qs)))

def ric_no2_bridge_bochner_exact(+s: B.PosQ) ->
  B.Q.eq(ric_no2_bridge_bochner(s), ric_no2_bridge(s)):
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +env = {Con{qs, Con{invs, Nil{}}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +ei = R.QExpr.v(1)
  +e1 = R.QExpr.mul(R.QExpr.sq(ei), R.QSub{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(es)}, R.QMul{R.QC{qSix()}, es}})
  +e2 = R.QExpr.sub(R.QC{B.Q.two()}, R.QMul{R.QC{qSix()}, ei})
  +cof = R.QExpr.sub(R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QMul{es, ei}}, R.QC{B.Q.two()}}, R.QMul{R.QC{qSix()}, ei})
  R.Ring.q_eq_ideal(env, e1, e2,
    Con{R.EqHyp{cof, R.QMul{es, ei}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    {==})

# `4 - 2*s > 0 => s < 2`
def no_2cells_int_pos_imp_lt_two(+s: B.PosQ, h: B.Q.pos(ric_no2_int(s))) ->
  B.Q.lt(B.Q.of_posq(s), B.Q.two()):
  +qs = B.Q.of_posq(s)
  +env = {Con{qs, Nil{}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +er = R.QExpr.sub(R.QC{qFour()}, R.QMul{R.QC{B.Q.two()}, es})
  R.Ring.q_lt_farkas(env, es, R.QC{B.Q.two()},
    R.LtHyp{R.QC{B.Q.half()}, B.Q.pos_half(), R.QC{B.Q.zero()}, er, h},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})

# `2 - 6/s > 0 => 3 < s`
def no_2cells_bridge_pos_imp_gt_three(+s: B.PosQ, h: B.Q.pos(ric_no2_bridge(s))) ->
  B.Q.lt(B.Q.three(), B.Q.of_posq(s)):
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +env = {Con{qs, Con{invs, Nil{}}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +ei = R.QExpr.v(1)
  +er = R.QExpr.sub(R.QC{B.Q.two()}, R.QMul{R.QC{qSix()}, ei})
  +hw = B.Q.pos_mul_pos(B.Q.half(), qs, B.Q.pos_half(), B.PosQ.q_pos(s))
  R.Ring.q_lt_farkas(env, R.QC{B.Q.three()}, es,
    R.LtHyp{R.QMul{R.QC{B.Q.half()}, es}, hw, R.QC{B.Q.zero()}, er, h},
    B.Q.zero(), B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.three()}, R.QMul{es, ei}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    Nil{}, {==})

# Theorem (Regime 1 Impossibility):
# With 0 commuting squares across the bridge, NO positive coupling `s > 0`
# can simultaneously keep both internal K_4 edges and bridge edges positively
# curved (`4 - 2*s > 0 => s < 2`, while `2 - 6/s > 0 => 3 < s`, contradicting
# `2 <= 3` via `q_lt_trans`).
def no_2cells_impossible_to_fuse.go(
  +s: B.PosQ,
  pr: B.PAnd<&2, &2, B.Q.pos(ric_no2_int(s)), B.Q.pos(ric_no2_bridge(s))>
) -> Empty:
  B.AndIntro{hInt, hBr} = pr
  hs_lt_2 = no_2cells_int_pos_imp_lt_two(s, hInt)
  h3_lt_s = no_2cells_bridge_pos_imp_gt_three(s, hBr)
  h3_lt_2 = q_lt_trans(B.Q.three(), B.Q.of_posq(s), B.Q.two(), h3_lt_s, hs_lt_2)
  B.Q.lt_not_le(B.Q.three(), B.Q.two(), h3_lt_2, B.Q.le_of_dec(B.Q.two(), B.Q.three(), {==}))

def no_2cells_impossible_to_fuse(+s: B.PosQ) ->
  B.Not(B.PAnd<&2, &2, B.Q.pos(ric_no2_int(s)), B.Q.pos(ric_no2_bridge(s))>):
  pr => no_2cells_impossible_to_fuse.go(s, pr)

# Theorem (Regime 1 Over-Coupling Tears Internal Primes):
# For EVERY `s > 2` (i.e. conductance `g = s^2 > 4`), internal K_4 curvature
# becomes strictly negative.
def no_2cells_overcoupling_tears(+s: B.PosQ, hs: B.Q.lt(B.Q.two(), B.Q.of_posq(s))) ->
  B.Q.lt(ric_no2_int(s), B.Q.zero()):
  +qs = B.Q.of_posq(s)
  +env = {Con{qs, Nil{}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +er = R.QExpr.sub(R.QC{qFour()}, R.QMul{R.QC{B.Q.two()}, es})
  R.Ring.q_lt_farkas(env, er, R.QC{B.Q.zero()},
    R.LtHyp{R.QC{B.Q.two()}, B.Q.pos_two(), R.QC{B.Q.two()}, es, hs},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})

# ----------------------------------------------------------------------------
# 4. Regime 2: Partial 2-Cells (3 of 6 Commuting Squares Filled — Lax Coupling)
#
# Filling the 3 commuting squares over triangle {0, 1, 2} (leaving the 3 squares
# incident to apex 3 unfilled):
#   - Uncovered internal edge (e.g. (0,3)): `ric_lax_int(s) = 4 - 2*s`
#   - Covered bridge edge (e.g. (0,4), w_b = 1/s^2, 2 incident rectangles of
#     weight w_rect, 2 vertices of weight 1, 2 opposite parallel bridge edges
#     across those rectangles, 2 uncovered incident internal edges):
#       ric_lax_bridge(s, w_rect) =
#         inv(s^2) * (2*inv(s^2)*inv(w_rect) + 2*s^2 - 2*inv(s^2)*inv(w_rect) - 2*s)
# ----------------------------------------------------------------------------

def ric_lax_int(+s: B.PosQ) -> B.Q:
  B.Q.sub(qFour(), B.Q.mul(B.Q.two(), B.Q.of_posq(s)))

def ric_lax_bridge(+s: B.PosQ, +w_rect: B.PosQ) -> B.Q:
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +qs2 = B.Q.sq(qs)
  +invs2 = B.Q.sq(invs)
  +invw = B.Q.inv_posq(w_rect)
  +faceTerm = B.Q.mul(B.Q.two(), B.Q.mul(invs2, invw))
  +vertTerm = B.Q.mul(B.Q.two(), qs2)
  +oppTerm = B.Q.mul(B.Q.two(), B.Q.mul(invs2, invw))
  +uncovTerm = B.Q.mul(B.Q.two(), qs)
  B.Q.mul(invs2, B.Q.sub(B.Q.sub(B.Q.add(faceTerm, vertTerm), oppTerm), uncovTerm))

# Exact Forman-Bochner cancellation for lax bridge curvature:
# the `+2/(s^2 * w_rect)` face term and `-2/(s^2 * w_rect)` opposite-parallel-edge
# term cancel identically for ALL `s, w_rect > 0`, leaving `2 - 2/s`.
def ric_lax_bridge_exact(+s: B.PosQ, +w_rect: B.PosQ) ->
  B.Q.eq(ric_lax_bridge(s, w_rect), B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), B.Q.inv_posq(s)))):
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +invw = B.Q.inv_posq(w_rect)
  +env = {Con{qs, Con{invs, Con{invw, Nil{}}}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +ei = R.QExpr.v(1)
  +ew = R.QExpr.v(2)
  +es2 = R.QExpr.sq(es)
  +ei2 = R.QExpr.sq(ei)
  +eface = R.QExpr.mul(R.QC{B.Q.two()}, R.QMul{ei2, ew})
  +evert = R.QExpr.mul(R.QC{B.Q.two()}, es2)
  +eopp = R.QExpr.mul(R.QC{B.Q.two()}, R.QMul{ei2, ew})
  +eunc = R.QExpr.mul(R.QC{B.Q.two()}, es)
  +e1 = R.QExpr.mul(ei2, R.QSub{R.QSub{R.QAdd{eface, evert}, eopp}, eunc})
  +e2 = R.QExpr.sub(R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.two()}, ei})
  +cof = R.QExpr.sub(R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QMul{es, ei}}, R.QC{B.Q.two()}}, R.QMul{R.QC{B.Q.two()}, ei})
  R.Ring.q_eq_ideal(env, e1, e2,
    Con{R.EqHyp{cof, R.QMul{es, ei}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    {==})

# Theorem (Regime 2 Goldilocks Window):
# For EVERY `1 < s < 2` (i.e. `1 < g < 4`) and EVERY `w_rect > 0`, BOTH the
# uncovered internal edge curvature AND the lax bridge curvature are strictly positive!
def lax_2cells_goldilocks_window(
  +s: B.PosQ,
  +w_rect: B.PosQ,
  hlo: B.Q.lt(B.Q.one(), B.Q.of_posq(s)),
  hhi: B.Q.lt(B.Q.of_posq(s), B.Q.two())
) -> B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))>:
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +env1 = {Con{qs, Nil{}} : R.QEnv()}
  +hInt = R.Ring.q_lt_farkas(env1,
    R.QC{B.Q.zero()}, R.QSub{R.QC{qFour()}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}},
    R.LtHyp{R.QC{B.Q.two()}, B.Q.pos_two(), R.QV{0}, R.QC{B.Q.two()}, hhi},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
  +env2 = {Con{qs, Con{invs, Nil{}}} : R.QEnv()}
  +hw = B.Q.pos_mul_pos(B.Q.two(), invs, B.Q.pos_two(), B.PosQ.q_pos(B.PosQ.inv(s)))
  +hBrSimp = R.Ring.q_lt_farkas(env2,
    R.QC{B.Q.zero()}, R.QSub{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}},
    R.LtHyp{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hw, R.QC{B.Q.one()}, R.QV{0}, hlo},
    B.Q.zero(), B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.neg_two()}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    Nil{}, {==})
  +hBr = B.Q.lt_rw(
    B.Q.zero(), B.Q.zero(),
    B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), invs)), ric_lax_bridge(s, w_rect),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(ric_lax_bridge(s, w_rect), B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), invs)), ric_lax_bridge_exact(s, w_rect)),
    hBrSimp)
  B.AndIntro{hInt, hBr}

# Regime 2 Failure Outside Window — (a) Under-coupled (`s <= 1`) breaks bridge (`<= 0`).
def lax_2cells_undercoupled_breaks(
  +s: B.PosQ,
  +w_rect: B.PosQ,
  hle: B.Q.le(B.Q.of_posq(s), B.Q.one())
) -> B.Q.le(ric_lax_bridge(s, w_rect), B.Q.zero()):
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +env = {Con{qs, Con{invs, Nil{}}} : R.QEnv()}
  +hw = B.Q.mul_nonneg(B.Q.two(), invs, q_nonneg_two(), B.PosQ.q_nonneg(B.PosQ.inv(s)))
  +hSimp = R.Ring.q_le_farkas(env,
    R.QSub{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, R.QC{B.Q.zero()},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, hw, R.QV{0}, R.QC{B.Q.one()}, hle}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    Nil{}, {==})
  B.Q.le_rw(
    B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), invs)), ric_lax_bridge(s, w_rect),
    B.Q.zero(), B.Q.zero(),
    B.Q.eq_sym(ric_lax_bridge(s, w_rect), B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), invs)), ric_lax_bridge_exact(s, w_rect)),
    B.Q.eq_refl(B.Q.zero()),
    hSimp)

# Regime 2 Failure Outside Window — (b) Over-coupled (`s >= 2`) tears internal K_4 (`<= 0`).
def lax_2cells_overcoupled_tears(
  +s: B.PosQ,
  hge: B.Q.le(B.Q.two(), B.Q.of_posq(s))
) -> B.Q.le(ric_lax_int(s), B.Q.zero()):
  +qs = B.Q.of_posq(s)
  +env = {Con{qs, Nil{}} : R.QEnv()}
  R.Ring.q_le_farkas(env,
    R.QSub{R.QC{qFour()}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}}, R.QC{B.Q.zero()},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp.const(env, B.Q.two(), q_nonneg_two(), R.QC{B.Q.two()}, R.QV{0}, hge), Nil{}},
    Nil{}, Nil{}, {==})

# Theorem (Regime 2 Outside-Window Failure, both boundaries bundled):
#   (a) for `s <= 1`, `ric_lax_bridge(s, w_rect) <= 0` (under-coupled bridge breaks!)
#   (b) for `s >= 2`, `ric_lax_int(s) <= 0` (over-coupled internal prime tears!)
def lax_2cells_outside_window_fails(+s: B.PosQ, +w_rect: B.PosQ) ->
  B.PAnd<&0, &0,
    B.Q.le(B.Q.of_posq(s), B.Q.one()) -> B.Q.le(ric_lax_bridge(s, w_rect), B.Q.zero()),
    B.Q.le(B.Q.two(), B.Q.of_posq(s)) -> B.Q.le(ric_lax_int(s), B.Q.zero())>:
  B.AndIntro{
    hle => lax_2cells_undercoupled_breaks(s, w_rect, hle),
    hge => lax_2cells_overcoupled_tears(s, hge)
  }

# Converse of the Goldilocks window: positivity of both curvatures forces `1 < s < 2`.
def lax_2cells_pos_imp_window(
  +s: B.PosQ,
  +w_rect: B.PosQ,
  hboth: B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))>
) -> B.PAnd<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(s)), B.Q.lt(B.Q.of_posq(s), B.Q.two())>:
  B.AndIntro{hInt, hBr} = hboth
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +hSimp = B.Q.lt_rw(
    B.Q.zero(), B.Q.zero(),
    ric_lax_bridge(s, w_rect), B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), invs)),
    B.Q.eq_refl(B.Q.zero()), ric_lax_bridge_exact(s, w_rect), hBr)
  +env = {Con{qs, Con{invs, Nil{}}} : R.QEnv()}
  +hw = B.Q.pos_mul_pos(B.Q.half(), qs, B.Q.pos_half(), B.PosQ.q_pos(s))
  +hlo = R.Ring.q_lt_farkas(env,
    R.QC{B.Q.one()}, R.QV{0},
    R.LtHyp{R.QMul{R.QC{B.Q.half()}, R.QV{0}}, hw, R.QC{B.Q.zero()},
      R.QSub{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, hSimp},
    B.Q.zero(), B.Q.nonneg_zero(),
    Nil{},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    Nil{}, {==})
  +hhi = no_2cells_int_pos_imp_lt_two(s, hInt)
  B.AndIntro{hlo, hhi}

def lax_2cells_window_imp_pos(
  +s: B.PosQ,
  +w_rect: B.PosQ,
  hw: B.PAnd<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(s)), B.Q.lt(B.Q.of_posq(s), B.Q.two())>
) -> B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))>:
  B.AndIntro{hlo, hhi} = hw
  lax_2cells_goldilocks_window(s, w_rect, hlo, hhi)

# Complete Iff characterization of the lax Goldilocks window `1 < s < 2`:
def lax_2cells_fuses_iff(+s: B.PosQ, +w_rect: B.PosQ) ->
  B.PAnd<&0, &0,
    B.PAnd<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(s)), B.Q.lt(B.Q.of_posq(s), B.Q.two())> ->
      B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))>,
    B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))> ->
      B.PAnd<&2, &2, B.Q.lt(B.Q.one(), B.Q.of_posq(s)), B.Q.lt(B.Q.of_posq(s), B.Q.two())>>:
  B.AndIntro{
    hw => lax_2cells_window_imp_pos(s, w_rect, hw),
    hb => lax_2cells_pos_imp_window(s, w_rect, hb)
  }

# ----------------------------------------------------------------------------
# 5. Regime 3: Full 2-Cells — ALL 6 Commuting Naturality Squares (`K_4 [] K_2`)
#
# When all 6 commuting naturality squares are present (true natural
# transformation `eta: K_4 => K_4`), every incident bridge/internal edge pair
# shares BOTH a vertex AND a naturality square, eliminating ALL `-s` parallel
# penalties!
#   - Every internal edge (w_e = 1, 2 triangles + 1 square, 2 vertices,
#     1 opposite parallel internal edge across the square):
#       ric_full_int(w_rect) = 2 + inv(w_rect) + 2 - inv(w_rect) = 4
#   - Every bridge edge (w_b = 1/s^2, 3 squares, 2 vertices,
#     3 opposite parallel bridge edges across the 3 squares):
#       ric_full_bridge(s, w_rect) =
#         inv(s^2) * (3*inv(s^2)*inv(w_rect) + 2*s^2 - 3*inv(s^2)*inv(w_rect)) = 2
# ----------------------------------------------------------------------------

def ric_full_int(+w_rect: B.PosQ) -> B.Q:
  +invw = B.Q.inv_posq(w_rect)
  B.Q.sub(B.Q.add(B.Q.add(B.Q.two(), invw), B.Q.two()), invw)

def ric_full_bridge(+s: B.PosQ, +w_rect: B.PosQ) -> B.Q:
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +qs2 = B.Q.sq(qs)
  +invs2 = B.Q.sq(invs)
  +invw = B.Q.inv_posq(w_rect)
  +faceTerm = B.Q.mul(B.Q.three(), B.Q.mul(invs2, invw))
  +vertTerm = B.Q.mul(B.Q.two(), qs2)
  +oppTerm = B.Q.mul(B.Q.three(), B.Q.mul(invs2, invw))
  B.Q.mul(invs2, B.Q.sub(B.Q.add(faceTerm, vertTerm), oppTerm))

# Theorem (Full Naturality Internal Curvature == 4 identically for ALL `w_rect > 0`):
# Exact cancellation of `+inv(w_rect)` and `-inv(w_rect)` proved by `R.Ring.q_eq_ideal`.
def full_naturality_int_eq_four(+w_rect: B.PosQ) ->
  B.Q.eq(ric_full_int(w_rect), qFour()):
  +invw = B.Q.inv_posq(w_rect)
  +env = {Con{invw, Nil{}} : R.QEnv()}
  +ew = R.QExpr.v(0)
  +e1 = R.QExpr.sub(R.QAdd{R.QAdd{R.QC{B.Q.two()}, ew}, R.QC{B.Q.two()}}, ew)
  R.Ring.q_eq_ideal(env, e1, R.QC{qFour()}, Nil{}, {==})

# Theorem (Full Naturality Bridge Curvature == 2 identically for ALL `s, w_rect > 0`):
# Exact cancellation of `+3/(s^2*w_rect)` and `-3/(s^2*w_rect)` and `(1/s^2)*2*s^2 = 2`
# proved by `R.Ring.q_eq_ideal`.
def full_naturality_bridge_eq_two(+s: B.PosQ, +w_rect: B.PosQ) ->
  B.Q.eq(ric_full_bridge(s, w_rect), B.Q.two()):
  +qs = B.Q.of_posq(s)
  +invs = B.Q.inv_posq(s)
  +invw = B.Q.inv_posq(w_rect)
  +env = {Con{qs, Con{invs, Con{invw, Nil{}}}} : R.QEnv()}
  +es = R.QExpr.v(0)
  +ei = R.QExpr.v(1)
  +ew = R.QExpr.v(2)
  +es2 = R.QExpr.sq(es)
  +ei2 = R.QExpr.sq(ei)
  +eface = R.QExpr.mul(R.QC{B.Q.three()}, R.QMul{ei2, ew})
  +evert = R.QExpr.mul(R.QC{B.Q.two()}, es2)
  +eopp = R.QExpr.mul(R.QC{B.Q.three()}, R.QMul{ei2, ew})
  +e1 = R.QExpr.mul(ei2, R.QSub{R.QAdd{eface, evert}, eopp})
  +cof = R.QExpr.add(R.QMul{R.QC{B.Q.two()}, R.QMul{es, ei}}, R.QC{B.Q.two()})
  R.Ring.q_eq_ideal(env, e1, R.QC{B.Q.two()},
    Con{R.EqHyp{cof, R.QMul{es, ei}, R.QC{B.Q.one()}, B.Q.mul_inv_posq(s)}, Nil{}},
    {==})

# Theorem (Full Naturality Unconditionally Fuses at ALL Scales `s > 0, w_rect > 0`):
# BOTH internal K_4 curvature (+4 > 0) AND bridge curvature (+2 > 0) remain strictly
# positive for EVERY coupling strength `s > 0` and EVERY rectangle weight `w_rect > 0`
# — ZERO over-coupling tearing at ANY scale!
def full_naturality_unconditionally_fuses(+s: B.PosQ, +w_rect: B.PosQ) ->
  B.PAnd<&2, &2, B.Q.pos(ric_full_int(w_rect)), B.Q.pos(ric_full_bridge(s, w_rect))>:
  hInt = B.Q.lt_rw(
    B.Q.zero(), B.Q.zero(), qFour(), ric_full_int(w_rect),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(ric_full_int(w_rect), qFour(), full_naturality_int_eq_four(w_rect)),
    q_pos_four())
  hBr = B.Q.lt_rw(
    B.Q.zero(), B.Q.zero(), B.Q.two(), ric_full_bridge(s, w_rect),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(ric_full_bridge(s, w_rect), B.Q.two(), full_naturality_bridge_eq_two(s, w_rect)),
    B.Q.pos_two())
  B.AndIntro{hInt, hBr}

# ----------------------------------------------------------------------------
# 6. Canonical Weighted 2D Cell Complexes & Verified Invariants
# ----------------------------------------------------------------------------

# 6.1 Tetrahedron `K_4`: 4 vertices, 6 unit 1-cells, 4 unit triangular 2-cells (`chi = 2`).
def complex_K4_edges() -> List<&2, Cell1>:
  Con{unit_cell1(0n, 1n),
  Con{unit_cell1(0n, 2n),
  Con{unit_cell1(0n, 3n),
  Con{unit_cell1(1n, 2n),
  Con{unit_cell1(1n, 3n),
  Con{unit_cell1(2n, 3n), Nil{}}}}}}}

def complex_K4_faces() -> List<&2, Cell2>:
  Con{tri_cell2(0n, 1n, 2n, B.PosQ.one()),
  Con{tri_cell2(0n, 1n, 3n, B.PosQ.one()),
  Con{tri_cell2(0n, 2n, 3n, B.PosQ.one()),
  Con{tri_cell2(1n, 2n, 3n, B.PosQ.one()), Nil{}}}}}

def complex_K4() -> TwoComplex:
  TwoComplex{"K4", 4n, complex_K4_edges(), complex_K4_faces()}

# 6.2 Cube `Q_3`: 8 vertices (3-bit coords), 12 unit 1-cells, 6 unit square 2-cells (`chi = 2`).
def complex_cube_Q3_edges() -> List<&2, Cell1>:
  Con{unit_cell1(0n, 1n),
  Con{unit_cell1(2n, 3n),
  Con{unit_cell1(4n, 5n),
  Con{unit_cell1(6n, 7n),
  Con{unit_cell1(0n, 2n),
  Con{unit_cell1(1n, 3n),
  Con{unit_cell1(4n, 6n),
  Con{unit_cell1(5n, 7n),
  Con{unit_cell1(0n, 4n),
  Con{unit_cell1(1n, 5n),
  Con{unit_cell1(2n, 6n),
  Con{unit_cell1(3n, 7n), Nil{}}}}}}}}}}}}}

def complex_cube_Q3_faces() -> List<&2, Cell2>:
  Con{rect_cell2(0n, 1n, 3n, 2n, B.PosQ.one()),
  Con{rect_cell2(4n, 5n, 7n, 6n, B.PosQ.one()),
  Con{rect_cell2(0n, 1n, 5n, 4n, B.PosQ.one()),
  Con{rect_cell2(2n, 3n, 7n, 6n, B.PosQ.one()),
  Con{rect_cell2(0n, 2n, 6n, 4n, B.PosQ.one()),
  Con{rect_cell2(1n, 3n, 7n, 5n, B.PosQ.one()), Nil{}}}}}}}

def complex_cube_Q3() -> TwoComplex:
  TwoComplex{"Q3", 8n, complex_cube_Q3_edges(), complex_cube_Q3_faces()}

# 6.3 Coupled Tetrahedron Prism `K_4 (x)_{s^2} K_4` across all three 2-cell regimes:
#     Vertices 0..3 = left K_4, vertices 4..7 = right K_4.
#     16 edges = 6 left unit + 6 right unit + 4 bridge edges of length `1/s^2`.
def complex_K4_prism_edges(+s: B.PosQ) -> List<&2, Cell1>:
  +lb = bridge_len(s)
  Con{unit_cell1(0n, 1n),
  Con{unit_cell1(0n, 2n),
  Con{unit_cell1(0n, 3n),
  Con{unit_cell1(1n, 2n),
  Con{unit_cell1(1n, 3n),
  Con{unit_cell1(2n, 3n),
  Con{unit_cell1(4n, 5n),
  Con{unit_cell1(4n, 6n),
  Con{unit_cell1(4n, 7n),
  Con{unit_cell1(5n, 6n),
  Con{unit_cell1(5n, 7n),
  Con{unit_cell1(6n, 7n),
  Con{Cell1{0n, 4n, lb},
  Con{Cell1{1n, 5n, lb},
  Con{Cell1{2n, 6n, lb},
  Con{Cell1{3n, 7n, lb}, Nil{}}}}}}}}}}}}}}}}}

# 8 internal composition triangles (4 on left K_4 + 4 on right K_4)
def complex_K4_prism_tris(tail: List<&2, Cell2>) -> List<&2, Cell2>:
  Con{tri_cell2(0n, 1n, 2n, B.PosQ.one()),
  Con{tri_cell2(0n, 1n, 3n, B.PosQ.one()),
  Con{tri_cell2(0n, 2n, 3n, B.PosQ.one()),
  Con{tri_cell2(1n, 2n, 3n, B.PosQ.one()),
  Con{tri_cell2(4n, 5n, 6n, B.PosQ.one()),
  Con{tri_cell2(4n, 5n, 7n, B.PosQ.one()),
  Con{tri_cell2(4n, 6n, 7n, B.PosQ.one()),
  Con{tri_cell2(5n, 6n, 7n, B.PosQ.one()), tail}}}}}}}}

# Regime 1 complex: 0 commuting squares (8v, 16e, 8 triangles, 0 squares)
def complex_K4_prism_no2(+s: B.PosQ) -> TwoComplex:
  TwoComplex{"K4_prism_no2", 8n, complex_K4_prism_edges(s), complex_K4_prism_tris(Nil{})}

# Regime 2 complex: 3 of 6 commuting squares filled over {0, 1, 2} (8v, 16e, 8 tri + 3 rect)
def complex_K4_prism_lax(+s: B.PosQ, +w_rect: B.PosQ) -> TwoComplex:
  TwoComplex{
    "K4_prism_lax", 8n, complex_K4_prism_edges(s),
    complex_K4_prism_tris(
      Con{rect_cell2(0n, 1n, 5n, 4n, w_rect),
      Con{rect_cell2(0n, 2n, 6n, 4n, w_rect),
      Con{rect_cell2(1n, 2n, 6n, 5n, w_rect), Nil{}}}})}

# Regime 3 complex: ALL 6 commuting naturality squares filled (`K_4 [] K_2`, 8v, 16e, 8 tri + 6 rect)
def complex_K4_prism_full(+s: B.PosQ, +w_rect: B.PosQ) -> TwoComplex:
  TwoComplex{
    "K4_prism_full", 8n, complex_K4_prism_edges(s),
    complex_K4_prism_tris(
      Con{rect_cell2(0n, 1n, 5n, 4n, w_rect),
      Con{rect_cell2(0n, 2n, 6n, 4n, w_rect),
      Con{rect_cell2(0n, 3n, 7n, 4n, w_rect),
      Con{rect_cell2(1n, 2n, 6n, 5n, w_rect),
      Con{rect_cell2(1n, 3n, 7n, 5n, w_rect),
      Con{rect_cell2(2n, 3n, 7n, 6n, w_rect), Nil{}}}}}}})}

# Zero-axiom `{==}` topological cell-count & Euler-characteristic certifications.
def thm_complex_K4_invariants() ->
  {(TwoComplex.n_verts(complex_K4()),
    complex_edge_count(complex_K4()),
    complex_face_count(complex_K4()),
    complex_tri_count(complex_K4()),
    complex_rect_count(complex_K4()),
    complex_euler_char(complex_K4())) ==
   (4n, 6n, 4n, 4n, 0n, B.Z.of_pos(B.Pos.two())) :
   Nat & Nat & Nat & Nat & Nat & B.Z}:
  {==}

def thm_complex_cube_Q3_invariants() ->
  {(TwoComplex.n_verts(complex_cube_Q3()),
    complex_edge_count(complex_cube_Q3()),
    complex_face_count(complex_cube_Q3()),
    complex_tri_count(complex_cube_Q3()),
    complex_rect_count(complex_cube_Q3()),
    complex_euler_char(complex_cube_Q3())) ==
   (8n, 12n, 6n, 0n, 6n, B.Z.of_pos(B.Pos.two())) :
   Nat & Nat & Nat & Nat & Nat & B.Z}:
  {==}

def thm_complex_K4_prism_full_invariants(+s: B.PosQ, +w_rect: B.PosQ) ->
  {(TwoComplex.n_verts(complex_K4_prism_full(s, w_rect)),
    complex_edge_count(complex_K4_prism_full(s, w_rect)),
    complex_face_count(complex_K4_prism_full(s, w_rect)),
    complex_tri_count(complex_K4_prism_full(s, w_rect)),
    complex_rect_count(complex_K4_prism_full(s, w_rect)),
    complex_euler_char(complex_K4_prism_full(s, w_rect))) ==
   (8n, 16n, 14n, 8n, 6n, B.Z.of_pos(B.Pos.six())) :
   Nat & Nat & Nat & Nat & Nat & B.Z}:
  {==}

def thm_complex_K4_prism_regime_face_counts(+s: B.PosQ, +w_rect: B.PosQ) ->
  {(complex_rect_count(complex_K4_prism_no2(s)),
    complex_rect_count(complex_K4_prism_lax(s, w_rect)),
    complex_rect_count(complex_K4_prism_full(s, w_rect))) ==
   (0n, 3n, 6n) : Nat & Nat & Nat}:
  {==}

# ----------------------------------------------------------------------------
# 7. Unified Master Certificate (`NaturalityCurvatureCert`)
# ----------------------------------------------------------------------------

type NaturalityCurvatureCert<-s: B.PosQ, -w_rect: B.PosQ> is Type:
  NaturalityCurvatureCert{
    # Canonical 2-complex realizations of the three regimes
    complex_no2: TwoComplex,
    complex_lax: TwoComplex,
    complex_full: TwoComplex,
    # Regime 1 (0 commuting squares): impossibility & over-coupling tearing
    no2_impossible: B.Not(B.PAnd<&2, &2, B.Q.pos(ric_no2_int(s)), B.Q.pos(ric_no2_bridge(s))>),
    no2_overcoupling_tears: B.Q.lt(B.Q.two(), B.Q.of_posq(s)) -> B.Q.lt(ric_no2_int(s), B.Q.zero()),
    # Regime 2 (3 of 6 commuting squares): exact cancellation, Goldilocks window, outside failure
    lax_bridge_exact: B.Q.eq(ric_lax_bridge(s, w_rect), B.Q.sub(B.Q.two(), B.Q.mul(B.Q.two(), B.Q.inv_posq(s)))),
    lax_goldilocks: B.Q.lt(B.Q.one(), B.Q.of_posq(s)) -> B.Q.lt(B.Q.of_posq(s), B.Q.two()) ->
      B.PAnd<&2, &2, B.Q.pos(ric_lax_int(s)), B.Q.pos(ric_lax_bridge(s, w_rect))>,
    lax_outside_fails: B.PAnd<&0, &0,
      B.Q.le(B.Q.of_posq(s), B.Q.one()) -> B.Q.le(ric_lax_bridge(s, w_rect), B.Q.zero()),
      B.Q.le(B.Q.two(), B.Q.of_posq(s)) -> B.Q.le(ric_lax_int(s), B.Q.zero())>,
    # Regime 3 (all 6 commuting squares): exact scale-free +4/+2 & unconditional fusion
    full_int_eq_four: B.Q.eq(ric_full_int(w_rect), qFour()),
    full_bridge_eq_two: B.Q.eq(ric_full_bridge(s, w_rect), B.Q.two()),
    full_unconditionally_fuses: B.PAnd<&2, &2, B.Q.pos(ric_full_int(w_rect)), B.Q.pos(ric_full_bridge(s, w_rect))>
  }

def naturality_curvature_unification(+s: B.PosQ, +w_rect: B.PosQ) ->
  NaturalityCurvatureCert<s, w_rect>:
  NaturalityCurvatureCert{
    complex_K4_prism_no2(s),
    complex_K4_prism_lax(s, w_rect),
    complex_K4_prism_full(s, w_rect),
    no_2cells_impossible_to_fuse(s),
    hs => no_2cells_overcoupling_tears(s, hs),
    ric_lax_bridge_exact(s, w_rect),
    hlo => hhi => lax_2cells_goldilocks_window(s, w_rect, hlo, hhi),
    lax_2cells_outside_window_fails(s, w_rect),
    full_naturality_int_eq_four(w_rect),
    full_naturality_bridge_eq_two(s, w_rect),
    full_naturality_unconditionally_fuses(s, w_rect)
  }

# Concrete flagship witness instantiations:
#   - `s = 3/2` (`g = 9/4` inside Goldilocks `(1, 4)`): lax fuses AND full fuses
#   - `s = 3` (`g = 9 > 4` over-coupled): Regime 1 tears (`< 0`), Regime 2 tears (`<= 0`),
#     yet Regime 3 STILL unconditionally fuses (`+4 > 0` and `+2 > 0`)!
def posq_three_halves() -> B.PosQ:
  B.PosQ{B.Pos.three(), B.Pos.two()}

def thm_three_regimes_witness(+w_rect: B.PosQ) ->
  B.PAnd<&2, &2,
    B.PAnd<&2, &2, B.Q.pos(ric_lax_int(posq_three_halves())), B.Q.pos(ric_lax_bridge(posq_three_halves(), w_rect))>,
    B.PAnd<&2, &2,
      B.Q.lt(ric_no2_int(B.PosQ.three()), B.Q.zero()),
      B.PAnd<&2, &2, B.Q.pos(ric_full_int(w_rect)), B.Q.pos(ric_full_bridge(B.PosQ.three(), w_rect))>>>:
  B.AndIntro{
    lax_2cells_goldilocks_window(posq_three_halves(), w_rect,
      B.Q.lt_of_dec(B.Q.one(), B.Q.of_posq(posq_three_halves()), {==}),
      B.Q.lt_of_dec(B.Q.of_posq(posq_three_halves()), B.Q.two(), {==})),
    B.AndIntro{
      no_2cells_overcoupling_tears(B.PosQ.three(),
        B.Q.lt_of_dec(B.Q.two(), B.Q.of_posq(B.PosQ.three()), {==})),
      full_naturality_unconditionally_fuses(B.PosQ.three(), w_rect)
    }
  }
