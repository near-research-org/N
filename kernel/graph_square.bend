import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./rotation_maps.bend as RM
import ./zig_zag.bend as ZZ

# ============================================================================
# Pure-Rational Graph Square (`categories/graph_square.bend`)
# Built on `categories/rotation_maps.bend` & `categories/zig_zag.bend` (Q only,
# ZERO square roots).
#   - `rot_square(G)` (runtime `G`, works inside recursive expander towers!)
#   - `square_spectral_bound(G, s, hs, hbnd)` (1-shot Cauchy-Schwarz proof:
#     takes runtime `G` AND runtime `hbnd` with ZERO `~` binders!)
#   - `rot_square_n`, `rot_square_d`, `rot_square_W_canon`, plus comptime
#     `W*W` equivalence `rot_square_W_eq(~G)` & exact `rot_square_exact(~G)`.
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
# ============================================================================

# --- 1. Canonical Walk Matrix `walk_mat(n, d, A)` (Pure `Data` from `A_hat`) ---

def vec_block_sum_len(+n: Nat, +d: Nat, +r: Vec.QVec()) -> {RM.vec_len(ZZ.vec_block_sum(n, d, r)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+n1: Equal.cong(Nat, Nat, s => 1n+s, RM.vec_len(ZZ.vec_block_sum(n1, d, RM.vec_drop(d, r))), n1, vec_block_sum_len(n1, d, RM.vec_drop(d, r)))
def qdot_block_sum(+n: Nat, +d: Nat, +r: Vec.QVec(), +f: Vec.QVec(), hr: {RM.vec_len(r) == N.nat_mul(n, d) : Nat}, hf: {RM.vec_len(f) == n : Nat}) ->
  B.Q.eq(Vec.qdot(ZZ.vec_block_sum(n, d, r), f), Vec.qdot(r, RM.vec_lift(d, f))):
  match n f hr hf:
    case 0n Nil{} _ _: B.Q.eq_sym(Vec.qdot(r, Nil{}), B.Q.zero(), Vec.qdot_all_zero_r(r, Nil{}, Unit{}))
    case 0n Con{_, xs} _ h0: B.Empty.elim(B.Q.eq(B.Q.zero(), Vec.qdot(r, RM.vec_lift(d, f))), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 Nil{} _ h0: B.Empty.elim(B.Q.eq(Vec.qdot(ZZ.vec_block_sum(1n+n1, d, r), Nil{}), Vec.qdot(r, Nil{})), N.nat_zero_ne_succ(n1, h0))
    case 1n+n1 Con{+a, +fs} +hr1 h1:
      +r0 = RM.vec_take(d, r); +rr = RM.vec_drop(d, r); +hr0 = RM.vec_take_len(d, N.nat_mul(n1, d), r, hr1); +hrr = RM.vec_drop_len(d, N.nat_mul(n1, d), r, hr1)
      +h0 = B.Q.eq_trans(B.Q.mul(RM.vec_sum(r0), a), B.Q.mul(a, RM.vec_sum(r0)), Vec.qdot(r0, RM.vec_const(d, a)),
        B.Q.mul_comm(RM.vec_sum(r0), a), B.Q.eq_sym(Vec.qdot(r0, RM.vec_const(d, a)), B.Q.mul(a, RM.vec_sum(r0)), RM.qdot_const_r(d, a, r0, hr0)))
      +hl = Equal.trans(Nat, RM.vec_len(r0), d, RM.vec_len(RM.vec_const(d, a)), hr0, Equal.sym(Nat, RM.vec_len(RM.vec_const(d, a)), d, RM.vec_const_len(d, a)))
      B.Q.eq_trans(B.Q.add(B.Q.mul(RM.vec_sum(r0), a), Vec.qdot(ZZ.vec_block_sum(n1, d, rr), fs)),
        B.Q.add(Vec.qdot(r0, RM.vec_const(d, a)), Vec.qdot(rr, RM.vec_lift(d, fs))), Vec.qdot(r, RM.vec_lift(d, Con{a, fs})),
        B.Q.add_congr(B.Q.mul(RM.vec_sum(r0), a), Vec.qdot(r0, RM.vec_const(d, a)), Vec.qdot(ZZ.vec_block_sum(n1, d, rr), fs), Vec.qdot(rr, RM.vec_lift(d, fs)), h0, qdot_block_sum(n1, d, rr, fs, hrr, N.nat_succ_inj(RM.vec_len(fs), n1, h1))),
        B.Eq.subst(Vec.QVec(), t => B.Q.eq(B.Q.add(Vec.qdot(r0, RM.vec_const(d, a)), Vec.qdot(rr, RM.vec_lift(d, fs))), Vec.qdot(t, RM.vec_lift(d, Con{a, fs}))),
          Vec.list_append(B.Q, r0, rr), r, RM.vec_take_drop_append(d, r), B.Q.eq_sym(Vec.qdot(Vec.list_append(B.Q, r0, rr), RM.vec_lift(d, Con{a, fs})), B.Q.add(Vec.qdot(r0, RM.vec_const(d, a)), Vec.qdot(rr, RM.vec_lift(d, fs))), Vec.qdot_append(r0, rr, RM.vec_const(d, a), RM.vec_lift(d, fs), hl))))
def mat_col_sum(+n: Nat, +d: Nat, A: Vec.QMat()) -> Vec.QMat():
  match A:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{ZZ.vec_block_sum(n, d, row), mat_col_sum(n, d, rest)}
def mat_col_sum_all_len(+n: Nat, +d: Nat, +A: Vec.QMat()) -> Vec.AllLen(n, mat_col_sum(n, d, A)):
  match A:
    case Nil{}: Unit{}
    case Con{+row, +rest}: B.AndIntro{vec_block_sum_len(n, d, row), mat_col_sum_all_len(n, d, rest)}
def mat_vec_col_sum(+n: Nat, +d: Nat, +A: Vec.QMat(), +f: Vec.QVec(), hA: Vec.AllLen(N.nat_mul(n, d), A), +hf: {RM.vec_len(f) == n : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(mat_col_sum(n, d, A), f), RM.mat_vec(A, RM.vec_lift(d, f))):
  match A hA:
    case Nil{} _: Unit{}
    case Con{+row, +rest} B.AndIntro{hrow, hrest}: B.AndIntro{qdot_block_sum(n, d, row, f, hrow, hf), mat_vec_col_sum(n, d, rest, f, hrest, hf)}
def mat_take_all_len(+m: Nat, +d: Nat, +M: Vec.QMat(), hM: Vec.AllLen(m, M)) -> Vec.AllLen(m, Mat.mat_take(d, M)):
  match d M hM:
    case 0n _ _: Unit{}
    case 1n+_ Nil{} _: Unit{}
    case 1n+d1 Con{_, +t} B.AndIntro{hr, ht}: B.AndIntro{hr, mat_take_all_len(m, d1, t, ht)}
def mat_drop_all_len(+m: Nat, +d: Nat, +M: Vec.QMat(), hM: Vec.AllLen(m, M)) -> Vec.AllLen(m, Mat.mat_drop(d, M)):
  match d M hM:
    case 0n _ h0: h0
    case 1n+_ Nil{} _: Unit{}
    case 1n+d1 Con{_, +t} B.AndIntro{_, ht}: mat_drop_all_len(m, d1, t, ht)
def mat_vec_take(+d: Nat, +M: Vec.QMat(), +f: Vec.QVec()) -> {RM.mat_vec(Mat.mat_take(d, M), f) == RM.vec_take(d, RM.mat_vec(M, f)) : Vec.QVec()}:
  match d M:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+d1 Con{+h, +t}: Equal.cong(Vec.QVec(), Vec.QVec(), s => Con{Vec.qdot(h, f), s}, RM.mat_vec(Mat.mat_take(d1, t), f), RM.vec_take(d1, RM.mat_vec(t, f)), mat_vec_take(d1, t, f))
def mat_vec_drop(+d: Nat, +M: Vec.QMat(), +f: Vec.QVec()) -> {RM.mat_vec(Mat.mat_drop(d, M), f) == RM.vec_drop(d, RM.mat_vec(M, f)) : Vec.QVec()}:
  match d M:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+d1 Con{_, +t}: mat_vec_drop(d1, t, f)
def rows_sum(+m: Nat, M: Vec.QMat()) -> Vec.QVec():
  match M:
    case Nil{}: Vec.qvec_zero(m)
    case Con{row, rest}: Vec.qvec_add(row, rows_sum(m, rest))
def rows_sum_len(+m: Nat, +M: Vec.QMat(), hM: Vec.AllLen(m, M)) -> {RM.vec_len(rows_sum(m, M)) == m : Nat}:
  match M hM:
    case Nil{} _: Vec.qvec_zero_len(m)
    case Con{+row, +rest} B.AndIntro{+hrow, hrest}:
      Equal.trans(Nat, RM.vec_len(Vec.qvec_add(row, rows_sum(m, rest))), RM.vec_len(row), m,
        Vec.qvec_add_len(row, rows_sum(m, rest), Equal.trans(Nat, RM.vec_len(row), m, RM.vec_len(rows_sum(m, rest)), hrow, Equal.sym(Nat, RM.vec_len(rows_sum(m, rest)), m, rows_sum_len(m, rest, hrest)))), hrow)
def qdot_rows_sum(+m: Nat, +M: Vec.QMat(), +f: Vec.QVec(), hM: Vec.AllLen(m, M)) -> B.Q.eq(Vec.qdot(rows_sum(m, M), f), RM.vec_sum(RM.mat_vec(M, f))):
  match M hM:
    case Nil{} _: Vec.qdot_all_zero_l(Vec.qvec_zero(m), f, Vec.qvec_zero_all_zero(m))
    case Con{+row, +rest} B.AndIntro{hrow, +hrest}:
      +hl = Equal.trans(Nat, RM.vec_len(row), m, RM.vec_len(rows_sum(m, rest)), hrow, Equal.sym(Nat, RM.vec_len(rows_sum(m, rest)), m, rows_sum_len(m, rest, hrest)))
      B.Q.eq_trans(Vec.qdot(Vec.qvec_add(row, rows_sum(m, rest)), f), B.Q.add(Vec.qdot(row, f), Vec.qdot(rows_sum(m, rest), f)), B.Q.add(Vec.qdot(row, f), RM.vec_sum(RM.mat_vec(rest, f))),
        RM.qdot_add_l(row, rows_sum(m, rest), f, hl), B.Q.add_congr(Vec.qdot(row, f), Vec.qdot(row, f), Vec.qdot(rows_sum(m, rest), f), RM.vec_sum(RM.mat_vec(rest, f)), B.Q.eq_refl(Vec.qdot(row, f)), qdot_rows_sum(m, rest, f, hrest)))
def walk_rows(+n: Nat, +m: Nat, +d: Nat, +M: Vec.QMat()) -> Vec.QMat():
  match n:
    case 0n: Nil{}
    case 1n+n1: Con{Vec.qvec_scale(N.q_inv_nat(d), rows_sum(m, Mat.mat_take(d, M))), walk_rows(n1, m, d, Mat.mat_drop(d, M))}
def walk_rows_shape(+n: Nat, +m: Nat, +d: Nat, +M: Vec.QMat(), +hM: Vec.AllLen(m, M)) -> Mat.mat_shape(n, m, walk_rows(n, m, d, M)):
  match n:
    case 0n: B.AndIntro{{==}, Unit{}}
    case 1n+n1:
      +ih = walk_rows_shape(n1, m, d, Mat.mat_drop(d, M), mat_drop_all_len(m, d, M, hM))
      +h0 = Equal.trans(Nat, RM.vec_len(Vec.qvec_scale(N.q_inv_nat(d), rows_sum(m, Mat.mat_take(d, M)))), RM.vec_len(rows_sum(m, Mat.mat_take(d, M))), m,
        Vec.qvec_scale_len(N.q_inv_nat(d), rows_sum(m, Mat.mat_take(d, M))), rows_sum_len(m, Mat.mat_take(d, M), mat_take_all_len(m, d, M, hM)))
      B.AndIntro{Equal.cong(Nat, Nat, s => 1n+s, Vec.list_len(Vec.QVec(), walk_rows(n1, m, d, Mat.mat_drop(d, M))), n1, ZZ.shape_rows(n1, m, walk_rows(n1, m, d, Mat.mat_drop(d, M)), ih)),
        B.AndIntro{h0, ZZ.shape_all(n1, m, walk_rows(n1, m, d, Mat.mat_drop(d, M)), ih)}}
def mat_vec_walk_rows(+n: Nat, +m: Nat, +d: Nat, +M: Vec.QMat(), +f: Vec.QVec(), +hM: Vec.AllLen(m, M)) -> Vec.qvec_eq(RM.mat_vec(walk_rows(n, m, d, M), f), RM.vec_avg(n, d, RM.mat_vec(M, f))):
  match n:
    case 0n: Unit{}
    case 1n+n1:
      +h0 = B.Q.eq_trans(Vec.qdot(Vec.qvec_scale(N.q_inv_nat(d), rows_sum(m, Mat.mat_take(d, M))), f), B.Q.mul(N.q_inv_nat(d), Vec.qdot(rows_sum(m, Mat.mat_take(d, M)), f)),
        B.Q.mul(N.q_inv_nat(d), RM.vec_sum(RM.vec_take(d, RM.mat_vec(M, f)))), Vec.qdot_scale_l(N.q_inv_nat(d), rows_sum(m, Mat.mat_take(d, M)), f),
        B.Q.mul_congr_r(N.q_inv_nat(d), Vec.qdot(rows_sum(m, Mat.mat_take(d, M)), f), RM.vec_sum(RM.vec_take(d, RM.mat_vec(M, f))),
          B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(rows_sum(m, Mat.mat_take(d, M)), f), RM.vec_sum(t)), RM.mat_vec(Mat.mat_take(d, M), f), RM.vec_take(d, RM.mat_vec(M, f)), mat_vec_take(d, M, f), qdot_rows_sum(m, Mat.mat_take(d, M), f, mat_take_all_len(m, d, M, hM)))))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(walk_rows(n1, m, d, Mat.mat_drop(d, M)), f), RM.vec_avg(n1, d, t)), RM.mat_vec(Mat.mat_drop(d, M), f), RM.vec_drop(d, RM.mat_vec(M, f)), mat_vec_drop(d, M, f),
        mat_vec_walk_rows(n1, m, d, Mat.mat_drop(d, M), f, mat_drop_all_len(m, d, M, hM)))
      B.AndIntro{h0, ht}
def walk_mat(+n: Nat, +d: Nat, +A: Vec.QMat()) -> Vec.QMat(): walk_rows(n, n, d, mat_col_sum(n, d, A))
def walk_mat_shape(+n: Nat, +d: Nat, +A: Vec.QMat()) -> Mat.mat_shape(n, n, walk_mat(n, d, A)):
  walk_rows_shape(n, n, d, mat_col_sum(n, d, A), mat_col_sum_all_len(n, d, A))
def mat_vec_walk_mat(+n: Nat, +d: Nat, +A: Vec.QMat(), +f: Vec.QVec(), hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A), +hf: {RM.vec_len(f) == n : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(walk_mat(n, d, A), f), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f)))):
  Vec.qvec_eq_trans(RM.mat_vec(walk_mat(n, d, A), f), RM.vec_avg(n, d, RM.mat_vec(mat_col_sum(n, d, A), f)), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f))),
    mat_vec_walk_rows(n, n, d, mat_col_sum(n, d, A), f, mat_col_sum_all_len(n, d, A)), RM.vec_avg_congr(n, d, RM.mat_vec(mat_col_sum(n, d, A), f), RM.mat_vec(A, RM.vec_lift(d, f)), mat_vec_col_sum(n, d, A, f, ZZ.shape_all(N.nat_mul(n, d), N.nat_mul(n, d), A, hA), hf)))
def walk_mat_self_adjoint(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +A: Vec.QMat(), +hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A), +hAs: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(n, d), A), A),
  +f: Vec.QVec(), +g: Vec.QVec(), +hf: {RM.vec_len(f) == n : Nat}, +hg: {RM.vec_len(g) == n : Nat}) -> B.Q.eq(Vec.qdot(f, RM.mat_vec(walk_mat(n, d, A), g)), Vec.qdot(RM.mat_vec(walk_mat(n, d, A), f), g)):
  +nd = N.nat_mul(n, d); +W0 = walk_mat(n, d, A); +qd = N.q_of_nat(d); +lf = RM.vec_lift(d, f); +lg = RM.vec_lift(d, g); +Alf = RM.mat_vec(A, lf); +Alg = RM.mat_vec(A, lg)
  +hL = B.Q.eq_trans(B.Q.mul(qd, Vec.qdot(f, RM.mat_vec(W0, g))), B.Q.mul(qd, Vec.qdot(f, RM.vec_avg(n, d, Alg))), Vec.qdot(lf, Alg),
    B.Q.mul_congr_r(qd, Vec.qdot(f, RM.mat_vec(W0, g)), Vec.qdot(f, RM.vec_avg(n, d, Alg)), Vec.qdot_congr(f, f, RM.mat_vec(W0, g), RM.vec_avg(n, d, Alg), Vec.qvec_eq_refl(f), mat_vec_walk_mat(n, d, A, g, hA, hg))),
    B.Q.eq_sym(Vec.qdot(lf, Alg), B.Q.mul(qd, Vec.qdot(f, RM.vec_avg(n, d, Alg))), RM.qdot_lift_eq_d_qdot_avg(n, d, f, Alg, hd, hf, RM.mat_vec_len(nd, nd, A, lg, hA))))
  +hM = B.Q.eq_trans(Vec.qdot(lf, Alg), Vec.qdot(Alf, lg), Vec.qdot(lg, Alf), ZZ.mat_self_adjoint_of_sym(nd, A, hA, hAs, lf, lg, RM.vec_lift_len_of(n, d, f, hf), RM.vec_lift_len_of(n, d, g, hg)), Vec.qdot_comm(Alf, lg))
  +hR = B.Q.eq_trans(Vec.qdot(lg, Alf), B.Q.mul(qd, Vec.qdot(g, RM.vec_avg(n, d, Alf))), B.Q.mul(qd, Vec.qdot(RM.mat_vec(W0, f), g)),
    RM.qdot_lift_eq_d_qdot_avg(n, d, g, Alf, hd, hg, RM.mat_vec_len(nd, nd, A, lf, hA)),
    B.Q.mul_congr_r(qd, Vec.qdot(g, RM.vec_avg(n, d, Alf)), Vec.qdot(RM.mat_vec(W0, f), g),
      B.Q.eq_trans(Vec.qdot(g, RM.vec_avg(n, d, Alf)), Vec.qdot(g, RM.mat_vec(W0, f)), Vec.qdot(RM.mat_vec(W0, f), g),
        Vec.qdot_congr(g, g, RM.vec_avg(n, d, Alf), RM.mat_vec(W0, f), Vec.qvec_eq_refl(g), Vec.qvec_eq_sym(RM.mat_vec(W0, f), RM.vec_avg(n, d, Alf), mat_vec_walk_mat(n, d, A, f, hA, hf))), Vec.qdot_comm(g, RM.mat_vec(W0, f)))))
  RM.q_mul_pos_cancel_eq(qd, Vec.qdot(f, RM.mat_vec(W0, g)), Vec.qdot(RM.mat_vec(W0, f), g), N.q_of_nat_pos(d, hd), B.Q.eq_t3(B.Q.mul(qd, Vec.qdot(f, RM.mat_vec(W0, g))), Vec.qdot(lf, Alg), Vec.qdot(lg, Alf), B.Q.mul(qd, Vec.qdot(RM.mat_vec(W0, f), g)), hL, hM, hR))
def walk_mat_ones(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +A: Vec.QMat(), +hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A), +hA1: Vec.qvec_eq(RM.mat_vec(A, RM.vec_ones(N.nat_mul(n, d))), RM.vec_ones(N.nat_mul(n, d)))) ->
  Vec.qvec_eq(RM.mat_vec(walk_mat(n, d, A), RM.vec_ones(n)), RM.vec_ones(n)):
  +on = RM.vec_ones(n); +ond = RM.vec_ones(N.nat_mul(n, d)); +lo = RM.vec_lift(d, on)
  +h1 = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(t, lo), RM.mat_vec(A, ond), RM.mat_vec(A, lo), Equal.sym(Vec.QVec(), RM.mat_vec(A, lo), RM.mat_vec(A, ond), Equal.cong(Vec.QVec(), Vec.QVec(), t => RM.mat_vec(A, t), lo, ond, RM.vec_lift_ones(n, d))),
    B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(A, ond), t), ond, lo, Equal.sym(Vec.QVec(), lo, ond, RM.vec_lift_ones(n, d)), hA1))
  Vec.qvec_eq_t3(RM.mat_vec(walk_mat(n, d, A), on), RM.vec_avg(n, d, RM.mat_vec(A, lo)), RM.vec_avg(n, d, lo), on, mat_vec_walk_mat(n, d, A, on, hA, RM.vec_ones_len(n)), RM.vec_avg_congr(n, d, RM.mat_vec(A, lo), lo, h1), RM.vec_avg_lift(n, d, on, hd, RM.vec_ones_len(n)))
def walk_mat_orth_const(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +A: Vec.QMat(), +hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A), +hAs: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(n, d), A), A),
  +hA1: Vec.qvec_eq(RM.mat_vec(A, RM.vec_ones(N.nat_mul(n, d))), RM.vec_ones(N.nat_mul(n, d))), +f: Vec.QVec(), +hf: {RM.vec_len(f) == n : Nat}, horth: RM.orth_const(f)) -> RM.orth_const(RM.mat_vec(walk_mat(n, d, A), f)):
  +W0 = walk_mat(n, d, A); +Wf = RM.mat_vec(W0, f); +on = RM.vec_ones(n)
  B.Q.eq_t3(RM.vec_sum(Wf), Vec.qdot(Wf, on), Vec.qdot(f, RM.mat_vec(W0, on)), B.Q.zero(),
    RM.vec_sum_eq_qdot_ones(n, Wf, RM.mat_vec_len(n, n, W0, f, walk_mat_shape(n, d, A))), B.Q.eq_sym(Vec.qdot(f, RM.mat_vec(W0, on)), Vec.qdot(Wf, on), walk_mat_self_adjoint(n, d, hd, A, hA, hAs, f, on, hf, RM.vec_ones_len(n))),
    B.Q.eq_t3(Vec.qdot(f, RM.mat_vec(W0, on)), Vec.qdot(f, on), RM.vec_sum(f), B.Q.zero(), Vec.qdot_congr(f, f, RM.mat_vec(W0, on), on, Vec.qvec_eq_refl(f), walk_mat_ones(n, d, hd, A, hA, hA1)), B.Q.eq_sym(RM.vec_sum(f), Vec.qdot(f, on), RM.vec_sum_eq_qdot_ones(n, f, hf)), horth))

# --- 2. Bilinear Block-Swap Identity (`<lift(x), (I_n (x) Swap_d) lift(y)> == d^2 * <avg(x), avg(y)>`) ---

def qdot_lift_block_swap(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +x: Vec.QVec(), +y: Vec.QVec(), hx: {RM.vec_len(x) == N.nat_mul(n, d) : Nat}, hy: {RM.vec_len(y) == N.nat_mul(n, d) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, x), ZZ.vec_block_apply(n, N.nat_mul(d, d), ZZ.mat_swap(d), RM.vec_lift(d, y))), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(RM.vec_avg(n, d, x), RM.vec_avg(n, d, y)))):
  match n hx hy:
    case 0n _ _: B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, x), Nil{}), B.Q.zero(), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), B.Q.zero()), Vec.qdot_all_zero_r(RM.vec_lift(d, x), Nil{}, Unit{}), B.Q.eq_sym(B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(N.q_of_nat(N.nat_mul(d, d)))))
    case 1n+n1 +hx1 +hy1:
      +dd = N.nat_mul(d, d); +Sd = ZZ.mat_swap(d); +x0 = RM.vec_take(d, x); +xr = RM.vec_drop(d, x); +y0 = RM.vec_take(d, y); +yr = RM.vec_drop(d, y)
      +hx0 = RM.vec_take_len(d, N.nat_mul(n1, d), x, hx1); +hy0 = RM.vec_take_len(d, N.nat_mul(n1, d), y, hy1)
      +hxr = RM.vec_drop_len(d, N.nat_mul(n1, d), x, hx1); +hyr = RM.vec_drop_len(d, N.nat_mul(n1, d), y, hy1)
      +lx0 = RM.vec_lift(d, x0); +lxr = RM.vec_lift(d, xr); +ly0 = RM.vec_lift(d, y0); +lyr = RM.vec_lift(d, yr)
      +hLx = Equal.trans(Vec.QVec(), RM.vec_lift(d, x), RM.vec_lift(d, Vec.list_append(B.Q, x0, xr)), Vec.list_append(B.Q, lx0, lxr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_lift(d, s), x, Vec.list_append(B.Q, x0, xr), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, x0, xr), x, RM.vec_take_drop_append(d, x))), ZZ.vec_lift_append(d, x0, xr))
      +hLy = Equal.trans(Vec.QVec(), RM.vec_lift(d, y), RM.vec_lift(d, Vec.list_append(B.Q, y0, yr)), Vec.list_append(B.Q, ly0, lyr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_lift(d, s), y, Vec.list_append(B.Q, y0, yr), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, y0, yr), y, RM.vec_take_drop_append(d, y))), ZZ.vec_lift_append(d, y0, yr))
      +htk = Equal.trans(Vec.QVec(), RM.vec_take(dd, RM.vec_lift(d, y)), RM.vec_take(dd, Vec.list_append(B.Q, ly0, lyr)), ly0, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(dd, s), RM.vec_lift(d, y), Vec.list_append(B.Q, ly0, lyr), hLy), RM.vec_take_append(dd, ly0, lyr, RM.vec_lift_len_of(d, d, y0, hy0)))
      +hdr = Equal.trans(Vec.QVec(), RM.vec_drop(dd, RM.vec_lift(d, y)), RM.vec_drop(dd, Vec.list_append(B.Q, ly0, lyr)), lyr, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(dd, s), RM.vec_lift(d, y), Vec.list_append(B.Q, ly0, lyr), hLy), RM.vec_drop_append(dd, ly0, lyr, RM.vec_lift_len_of(d, d, y0, hy0)))
      +b0 = RM.mat_vec(Sd, RM.vec_take(dd, RM.vec_lift(d, y))); +br = ZZ.vec_block_apply(n1, dd, Sd, RM.vec_drop(dd, RM.vec_lift(d, y)))
      +hl0 = Equal.trans(Nat, RM.vec_len(lx0), dd, RM.vec_len(b0), RM.vec_lift_len_of(d, d, x0, hx0), Equal.sym(Nat, RM.vec_len(b0), dd, RM.mat_vec_len(dd, dd, Sd, RM.vec_take(dd, RM.vec_lift(d, y)), ZZ.mat_swap_shape(d))))
      +hdot = B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, x), Vec.list_append(B.Q, b0, br)), Vec.qdot(Vec.list_append(B.Q, lx0, lxr), Vec.list_append(B.Q, b0, br)), B.Q.add(Vec.qdot(lx0, b0), Vec.qdot(lxr, br)),
        Vec.qdot_congr(RM.vec_lift(d, x), Vec.list_append(B.Q, lx0, lxr), Vec.list_append(B.Q, b0, br), Vec.list_append(B.Q, b0, br), Vec.qvec_eq_of_eq(RM.vec_lift(d, x), Vec.list_append(B.Q, lx0, lxr), hLx), Vec.qvec_eq_refl(Vec.list_append(B.Q, b0, br))),
        Vec.qdot_append(lx0, lxr, b0, br, hl0))
      +hblk = B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(lx0, RM.mat_vec(Sd, t)), B.Q.mul(RM.vec_sum(x0), RM.vec_sum(y0))), ly0, RM.vec_take(dd, RM.vec_lift(d, y)), Equal.sym(Vec.QVec(), RM.vec_take(dd, RM.vec_lift(d, y)), ly0, htk), ZZ.mat_swap_lift_bilinear(d, x0, y0, hx0, hy0))
      +ih = B.Eq.subst(Vec.QVec(), t => B.Q.eq(Vec.qdot(lxr, ZZ.vec_block_apply(n1, dd, Sd, t)), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(n1, d, xr), RM.vec_avg(n1, d, yr)))), lyr, RM.vec_drop(dd, RM.vec_lift(d, y)), Equal.sym(Vec.QVec(), RM.vec_drop(dd, RM.vec_lift(d, y)), lyr, hdr), qdot_lift_block_swap(n1, d, hd, xr, yr, hxr, hyr))
      +env = {Con{Vec.qdot(RM.vec_lift(d, x), Vec.list_append(B.Q, b0, br)), Con{Vec.qdot(lx0, b0), Con{Vec.qdot(lxr, br), Con{RM.vec_sum(x0), Con{RM.vec_sum(y0), Con{N.q_of_nat(dd), Con{N.q_of_nat(d), Con{N.q_inv_nat(d), Con{Vec.qdot(RM.vec_avg(n1, d, xr), RM.vec_avg(n1, d, yr)), Nil{}}}}}}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QV{0}, R.QMul{R.QV{5}, R.QAdd{R.QMul{R.QMul{R.QV{7}, R.QV{3}}, R.QMul{R.QV{7}, R.QV{4}}}, R.QV{8}}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}, hdot}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QV{3}, R.QV{4}}, hblk},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QMul{R.QV{5}, R.QV{8}}, ih}, Con{R.EqHyp{R.QNeg{R.QMul{R.QMul{R.QV{7}, R.QV{3}}, R.QMul{R.QV{7}, R.QV{4}}}}, R.QV{5}, R.QMul{R.QV{6}, R.QV{6}}, N.q_of_nat_mul(d, d)},
        Con{R.EqHyp{R.QMul{R.QMul{R.QV{6}, R.QV{7}}, R.QMul{R.QV{3}, R.QV{4}}}, R.QC{B.Q.one()}, R.QMul{R.QV{6}, R.QV{7}}, B.Q.eq_sym(B.Q.mul(N.q_of_nat(d), N.q_inv_nat(d)), B.Q.one(), N.q_of_nat_mul_inv(d, hd))},
        Con{R.EqHyp{R.QMul{R.QV{3}, R.QV{4}}, R.QC{B.Q.one()}, R.QMul{R.QV{6}, R.QV{7}}, B.Q.eq_sym(B.Q.mul(N.q_of_nat(d), N.q_inv_nat(d)), B.Q.one(), N.q_of_nat_mul_inv(d, hd))}, Nil{}}}}}}}, {==})
def qdot_lift_swap_lift(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +x: Vec.QVec(), +y: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(n, d) : Nat}, +hy: {RM.vec_len(y) == N.nat_mul(n, d) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(d, x), RM.mat_vec(ZZ.diag_blocks(n, ZZ.mat_swap(d)), RM.vec_lift(d, y))), B.Q.mul(N.q_of_nat(N.nat_mul(d, d)), Vec.qdot(RM.vec_avg(n, d, x), RM.vec_avg(n, d, y)))):
  +dd = N.nat_mul(d, d); +hly = Equal.trans(Nat, RM.vec_len(RM.vec_lift(d, y)), N.nat_mul(N.nat_mul(n, d), d), N.nat_mul(n, dd), RM.vec_lift_len_of(N.nat_mul(n, d), d, y, hy), N.nat_mul_assoc(n, d, d))
  B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, x), RM.mat_vec(ZZ.diag_blocks(n, ZZ.mat_swap(d)), RM.vec_lift(d, y))), Vec.qdot(RM.vec_lift(d, x), ZZ.vec_block_apply(n, dd, ZZ.mat_swap(d), RM.vec_lift(d, y))),
    B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(n, d, x), RM.vec_avg(n, d, y))),
    Vec.qdot_congr(RM.vec_lift(d, x), RM.vec_lift(d, x), RM.mat_vec(ZZ.diag_blocks(n, ZZ.mat_swap(d)), RM.vec_lift(d, y)), ZZ.vec_block_apply(n, dd, ZZ.mat_swap(d), RM.vec_lift(d, y)),
      Vec.qvec_eq_refl(RM.vec_lift(d, x)), ZZ.mat_vec_diag_blocks(n, dd, dd, ZZ.mat_swap(d), ZZ.mat_swap_shape(d), RM.vec_lift(d, y), hly)),
    qdot_lift_block_swap(n, d, hd, x, y, hx, hy))

# --- 3. Graph Square `rot_square`, Accessors & 1-Shot `square_spectral_bound` ---

def sq_A_hat(+n: Nat, +d: Nat, +A: Vec.QMat()) -> Vec.QMat():
  +nd2 = N.nat_mul(n, N.nat_mul(d, d)); +S1 = ZZ.mat_kron(A, Mat.mat_id(d)); +Sw = ZZ.diag_blocks(n, ZZ.mat_swap(d))
  Mat.mat_mul(nd2, S1, Mat.mat_mul(nd2, Sw, S1))

def sq_walk_def(+n: Nat, +d: Nat, +hd: N.NatLe(1n, d), +A: Vec.QMat(), +hA: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A),
  +hAs: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(n, d), A), A), +f: Vec.QVec(), +hf: {RM.vec_len(f) == n : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(Mat.mat_mul(n, walk_mat(n, d, A), walk_mat(n, d, A)), f), RM.vec_avg(n, N.nat_mul(d, d), RM.mat_vec(sq_A_hat(n, d, A), RM.vec_lift(N.nat_mul(d, d), f)))):
  +nd = N.nat_mul(n, d); +d2 = N.nat_mul(d, d); +nd2 = N.nat_mul(n, d2); +eass = N.nat_mul_assoc(n, d, d); +hd2 = N.nat_mul_ge1(d, d, hd, hd); +qd2 = N.q_of_nat(d2)
  +W0 = walk_mat(n, d, A); +hW0 = walk_mat_shape(n, d, A); +Wsq = Mat.mat_mul(n, W0, W0); +hWsq = Mat.mat_shape_mul(n, n, n, W0, W0, hW0, hW0)
  +S1 = ZZ.mat_kron(A, Mat.mat_id(d)); +Sw = ZZ.diag_blocks(n, ZZ.mat_swap(d)); +Asq = sq_A_hat(n, d, A)
  +hS1 = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, S1), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_shape(nd, nd, d, d, A, Mat.mat_id(d), hA, Mat.mat_shape_id(d)))
  +hS1s = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, S1), S1), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_sym(nd, d, A, Mat.mat_id(d), hA, Mat.mat_shape_id(d), hAs, ZZ.mat_transpose_id(d)))
  +hSw = ZZ.mat_kron_shape(n, n, d2, d2, Mat.mat_id(n), ZZ.mat_swap(d), Mat.mat_shape_id(n), ZZ.mat_swap_shape(d))
  +hAsq = Mat.mat_shape_mul(nd2, nd2, nd2, S1, Mat.mat_mul(nd2, Sw, S1), hS1, Mat.mat_shape_mul(nd2, nd2, nd2, Sw, S1, hSw, hS1))
  +u = RM.mat_vec(Wsq, f); +v = RM.vec_avg(n, d2, RM.mat_vec(Asq, RM.vec_lift(d2, f)))
  +hu = RM.mat_vec_len(n, n, Wsq, f, hWsq); +hv = RM.vec_avg_len(n, d2, RM.mat_vec(Asq, RM.vec_lift(d2, f)))
  +hl = Equal.trans(Nat, RM.vec_len(u), n, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), n, hv))
  +g = Vec.qvec_sub(u, v); +hg = Equal.trans(Nat, RM.vec_len(g), RM.vec_len(u), n, Vec.qvec_sub_len(u, v, hl), hu)
  +yf = RM.mat_vec(A, RM.vec_lift(d, f)); +yg = RM.mat_vec(A, RM.vec_lift(d, g)); +hyf = RM.mat_vec_len(nd, nd, A, RM.vec_lift(d, f), hA); +hyg = RM.mat_vec_len(nd, nd, A, RM.vec_lift(d, g), hA)
  +hS1f = Vec.qvec_eq_trans(RM.mat_vec(S1, RM.vec_lift(d2, f)), RM.mat_vec(S1, RM.vec_lift(d, RM.vec_lift(d, f))), RM.vec_lift(d, yf),
    RM.mat_vec_congr(S1, S1, RM.vec_lift(d2, f), RM.vec_lift(d, RM.vec_lift(d, f)), Mat.mat_eq_refl(S1), Vec.qvec_eq_of_eq(RM.vec_lift(d2, f), RM.vec_lift(d, RM.vec_lift(d, f)), ZZ.vec_lift_mul(d, d, f))), ZZ.mat_vec_kron_id_r_lift(nd, d, A, hA, RM.vec_lift(d, f), RM.vec_lift_len_of(n, d, f, hf)))
  +hS1g = Vec.qvec_eq_trans(RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.mat_vec(S1, RM.vec_lift(d, RM.vec_lift(d, g))), RM.vec_lift(d, yg),
    RM.mat_vec_congr(S1, S1, RM.vec_lift(d2, g), RM.vec_lift(d, RM.vec_lift(d, g)), Mat.mat_eq_refl(S1), Vec.qvec_eq_of_eq(RM.vec_lift(d2, g), RM.vec_lift(d, RM.vec_lift(d, g)), ZZ.vec_lift_mul(d, d, g))), ZZ.mat_vec_kron_id_r_lift(nd, d, A, hA, RM.vec_lift(d, g), RM.vec_lift_len_of(n, d, g, hg)))
  +hL = B.Q.mul_congr_r(qd2, Vec.qdot(g, u), Vec.qdot(RM.mat_vec(W0, g), RM.mat_vec(W0, f)),
    B.Q.eq_trans(Vec.qdot(g, u), Vec.qdot(g, RM.mat_vec(W0, RM.mat_vec(W0, f))), Vec.qdot(RM.mat_vec(W0, g), RM.mat_vec(W0, f)),
      Vec.qdot_congr(g, g, u, RM.mat_vec(W0, RM.mat_vec(W0, f)), Vec.qvec_eq_refl(g), RM.mat_vec_mul_assoc(n, n, n, W0, W0, f, hW0, hW0, hf)),
      walk_mat_self_adjoint(n, d, hd, A, hA, hAs, g, RM.mat_vec(W0, f), hg, RM.mat_vec_len(n, n, W0, f, hW0))))
  +hM = B.Q.eq_trans(B.Q.mul(qd2, Vec.qdot(RM.mat_vec(W0, g), RM.mat_vec(W0, f))), B.Q.mul(qd2, Vec.qdot(RM.vec_avg(n, d, yg), RM.vec_avg(n, d, yf))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(Sw, RM.vec_lift(d, yf))),
    B.Q.mul_congr_r(qd2, Vec.qdot(RM.mat_vec(W0, g), RM.mat_vec(W0, f)), Vec.qdot(RM.vec_avg(n, d, yg), RM.vec_avg(n, d, yf)), Vec.qdot_congr(RM.mat_vec(W0, g), RM.vec_avg(n, d, yg), RM.mat_vec(W0, f), RM.vec_avg(n, d, yf), mat_vec_walk_mat(n, d, A, g, hA, hg), mat_vec_walk_mat(n, d, A, f, hA, hf))),
    B.Q.eq_sym(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(Sw, RM.vec_lift(d, yf))), B.Q.mul(qd2, Vec.qdot(RM.vec_avg(n, d, yg), RM.vec_avg(n, d, yf))), qdot_lift_swap_lift(n, d, hd, yg, yf, hyg, hyf)))
  +hR = B.Q.eq_t3(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(Sw, RM.vec_lift(d, yf))), Vec.qdot(RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)))),
    Vec.qdot(RM.vec_lift(d2, g), RM.mat_vec(Asq, RM.vec_lift(d2, f))), B.Q.mul(qd2, Vec.qdot(g, v)),
    Vec.qdot_congr(RM.vec_lift(d, yg), RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.mat_vec(Sw, RM.vec_lift(d, yf)), RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f))),
      Vec.qvec_eq_sym(RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.vec_lift(d, yg), hS1g), RM.mat_vec_congr(Sw, Sw, RM.vec_lift(d, yf), RM.mat_vec(S1, RM.vec_lift(d2, f)), Mat.mat_eq_refl(Sw), Vec.qvec_eq_sym(RM.mat_vec(S1, RM.vec_lift(d2, f)), RM.vec_lift(d, yf), hS1f))),
    B.Q.eq_trans(Vec.qdot(RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)))), Vec.qdot(RM.vec_lift(d2, g), RM.mat_vec(S1, RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f))))), Vec.qdot(RM.vec_lift(d2, g), RM.mat_vec(Asq, RM.vec_lift(d2, f))),
      B.Q.eq_sym(Vec.qdot(RM.vec_lift(d2, g), RM.mat_vec(S1, RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f))))), Vec.qdot(RM.mat_vec(S1, RM.vec_lift(d2, g)), RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)))),
        ZZ.mat_self_adjoint_of_sym(nd2, S1, hS1, hS1s, RM.vec_lift(d2, g), RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f))), RM.vec_lift_len_of(n, d2, g, hg), RM.mat_vec_len(nd2, nd2, Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)), hSw))),
      Vec.qdot_congr(RM.vec_lift(d2, g), RM.vec_lift(d2, g), RM.mat_vec(S1, RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)))), RM.mat_vec(Asq, RM.vec_lift(d2, f)), Vec.qvec_eq_refl(RM.vec_lift(d2, g)), Vec.qvec_eq_sym(RM.mat_vec(Asq, RM.vec_lift(d2, f)), RM.mat_vec(S1, RM.mat_vec(Sw, RM.mat_vec(S1, RM.vec_lift(d2, f)))), ZZ.sandwich_act(nd2, S1, Sw, hS1, hSw, RM.vec_lift(d2, f), RM.vec_lift_len_of(n, d2, f, hf))))),
    RM.qdot_lift_eq_d_qdot_avg(n, d2, g, RM.mat_vec(Asq, RM.vec_lift(d2, f)), hd2, hg, RM.mat_vec_len(nd2, nd2, Asq, RM.vec_lift(d2, f), hAsq)))
  ZZ.qvec_eq_of_qdot(u, v, hl, RM.q_mul_pos_cancel_eq(qd2, Vec.qdot(g, u), Vec.qdot(g, v), N.q_of_nat_pos(d2, hd2), B.Q.eq_t3(B.Q.mul(qd2, Vec.qdot(g, u)), B.Q.mul(qd2, Vec.qdot(RM.mat_vec(W0, g), RM.mat_vec(W0, f))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(Sw, RM.vec_lift(d, yf))), B.Q.mul(qd2, Vec.qdot(g, v)), hL, hM, hR)))

def rot_square(G: RM.RotGraph) -> RM.RotGraph:
  match G:
    case RM.MkRotGraph{+n, +d, +hn, +hd, +A, +hA, +hAs, +hAi, +hA1, _, _, _}:
      +nd = N.nat_mul(n, d); +d2 = N.nat_mul(d, d); +nd2 = N.nat_mul(n, d2); +eass = N.nat_mul_assoc(n, d, d)
      +Id = Mat.mat_id(d); +In = Mat.mat_id(n); +Sd = ZZ.mat_swap(d); +S1 = ZZ.mat_kron(A, Id); +Sw = ZZ.diag_blocks(n, Sd); +Asq = sq_A_hat(n, d, A)
      +W0 = walk_mat(n, d, A); +hW0 = walk_mat_shape(n, d, A); +o = RM.vec_ones(nd2)
      +hS1 = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, S1), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_shape(nd, nd, d, d, A, Id, hA, Mat.mat_shape_id(d)))
      +hS1s = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, S1), S1), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_sym(nd, d, A, Id, hA, Mat.mat_shape_id(d), hAs, ZZ.mat_transpose_id(d)))
      +hS1i = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, S1, S1), Mat.mat_id(t)), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_inv(nd, d, A, Id, hA, Mat.mat_shape_id(d), hAi, RM.mat_mul_id_l(d, d, Id, Mat.mat_shape_id(d))))
      +hS1_1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(S1, RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(nd, d), nd2, eass, ZZ.mat_kron_ones(nd, d, A, Id, hA, Mat.mat_shape_id(d), hA1, RM.mat_vec_id(d, RM.vec_ones(d), RM.vec_ones_len(d))))
      +hSw = ZZ.mat_kron_shape(n, n, d2, d2, In, Sd, Mat.mat_shape_id(n), ZZ.mat_swap_shape(d))
      +hSws = ZZ.mat_kron_sym(n, d2, In, Sd, Mat.mat_shape_id(n), ZZ.mat_swap_shape(d), ZZ.mat_transpose_id(n), ZZ.mat_swap_sym(d))
      +hSwi = ZZ.mat_kron_inv(n, d2, In, Sd, Mat.mat_shape_id(n), ZZ.mat_swap_shape(d), RM.mat_mul_id_l(n, n, In, Mat.mat_shape_id(n)), ZZ.mat_swap_inv(d))
      +hSw1 = ZZ.mat_kron_ones(n, d2, In, Sd, Mat.mat_shape_id(n), ZZ.mat_swap_shape(d), RM.mat_vec_id(n, RM.vec_ones(n), RM.vec_ones_len(n)), ZZ.mat_swap_ones(d))
      +hAsq1 = Vec.qvec_eq_t3(RM.mat_vec(Asq, o), RM.mat_vec(S1, RM.mat_vec(Sw, RM.mat_vec(S1, o))), RM.mat_vec(S1, o), o,
        ZZ.sandwich_act(nd2, S1, Sw, hS1, hSw, o, RM.vec_ones_len(nd2)),
        RM.mat_vec_congr(S1, S1, RM.mat_vec(Sw, RM.mat_vec(S1, o)), o, Mat.mat_eq_refl(S1), Vec.qvec_eq_trans(RM.mat_vec(Sw, RM.mat_vec(S1, o)), RM.mat_vec(Sw, o), o, RM.mat_vec_congr(Sw, Sw, RM.mat_vec(S1, o), o, Mat.mat_eq_refl(Sw), hS1_1), hSw1)), hS1_1)
      RM.MkRotGraph{n, d2, hn, N.nat_mul_ge1(d, d, hd, hd), Asq,
        Mat.mat_shape_mul(nd2, nd2, nd2, S1, Mat.mat_mul(nd2, Sw, S1), hS1, Mat.mat_shape_mul(nd2, nd2, nd2, Sw, S1, hSw, hS1)),
        ZZ.sandwich_sym(nd2, S1, Sw, hS1, hSw, hS1s, hSws), ZZ.sandwich_inv(nd2, S1, Sw, hS1, hSw, hS1i, hSwi), hAsq1,
        Mat.mat_mul(n, W0, W0), Mat.mat_shape_mul(n, n, n, W0, W0, hW0, hW0), +f => hf => sq_walk_def(n, d, hd, A, hA, hAs, f, hf)}

def rot_square_n(G: RM.RotGraph) -> {RM.RotGraph.n(rot_square(G)) == RM.RotGraph.n(G) : Nat}:
  match G:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _}: {==}
def rot_square_d(G: RM.RotGraph) -> {RM.RotGraph.d(rot_square(G)) == N.nat_mul(RM.RotGraph.d(G), RM.RotGraph.d(G)) : Nat}:
  match G:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _}: {==}
def rot_square_W_canon(G: RM.RotGraph) -> {RM.RotGraph.W(rot_square(G)) == Mat.mat_mul(RM.RotGraph.n(G), walk_mat(RM.RotGraph.n(G), RM.RotGraph.d(G), RM.RotGraph.A_hat(G)), walk_mat(RM.RotGraph.n(G), RM.RotGraph.d(G), RM.RotGraph.A_hat(G))) : Vec.QMat()}:
  match G:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _}: {==}

# 1-Shot Cauchy-Schwarz Spectral Bound (`square_spectral_bound`):
# Takes RUNTIME `G` AND RUNTIME `hbnd` (consumes `hW_def` ONCE and `hbnd` ONCE!).
def q_sq_bound_of_cs.go(+s: B.Q, +a: B.Q, +b: B.Q, +c: B.Q, +hs: B.Q.nonneg(s), +ha: B.Q.nonneg(a), +hb: B.Q.nonneg(b), +hc: B.Q.nonneg(c),
  hcs: B.Q.le(B.Q.sq(b), B.Q.mul(a, c)), hbd: B.Q.le(c, B.Q.mul(s, b)), t: B.POr<&2, &2, B.Q.lt(B.Q.zero(), c), B.POr<&2, &2, B.Q.eq(B.Q.zero(), c), B.Q.lt(c, B.Q.zero())>>) ->
  B.Q.le(c, B.Q.mul(B.Q.mul(s, s), a)):
  match t:
    case B.OrL{hc_pos}:
      +sb = B.Q.mul(s, b); +s2 = B.Q.mul(s, s); +hs2 = B.Q.mul_nonneg(s, s, hs, hs)
      +hdiff = B.Q.mul_nonneg(B.Q.sub(sb, c), B.Q.add(sb, c), B.Q.nonneg_sub_of_le(c, sb, hbd), B.Q.add_nonneg(sb, c, B.Q.mul_nonneg(s, b, hs, hb), hc))
      +hsq = B.Q.le_of_nonneg_sub(B.Q.mul(c, c), B.Q.mul(s2, B.Q.sq(b)),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(sb, c), B.Q.add(sb, c)), B.Q.sub(B.Q.mul(s2, B.Q.sq(b)), B.Q.mul(c, c)), B.Q.eq_refl(B.Q.zero()),
          R.Ring.q_eq({Con{s, Con{b, Con{c, Nil{}}}} : R.QEnv()}, R.QMul{R.QSub{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}}, R.QSub{R.QMul{R.QMul{R.QV{0}, R.QV{0}}, R.QExpr.sq(R.QV{1})}, R.QMul{R.QV{2}, R.QV{2}}}, {==}), hdiff))
      +hcs2 = B.Q.le_rw(B.Q.mul(B.Q.sq(b), s2), B.Q.mul(s2, B.Q.sq(b)), B.Q.mul(B.Q.mul(a, c), s2), B.Q.mul(c, B.Q.mul(s2, a)), B.Q.mul_comm(B.Q.sq(b), s2),
        R.Ring.q_eq({Con{s, Con{a, Con{c, Nil{}}}} : R.QEnv()}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{2}, R.QMul{R.QMul{R.QV{0}, R.QV{0}}, R.QV{1}}}, {==}),
        B.Q.le_mul_nonneg(B.Q.sq(b), B.Q.mul(a, c), s2, hcs, hs2))
      B.Q.le_mul_pos_cancel_left(c, c, B.Q.mul(s2, a), hc_pos, B.Q.le_trans(B.Q.mul(c, c), B.Q.mul(s2, B.Q.sq(b)), B.Q.mul(c, B.Q.mul(s2, a)), hsq, hcs2))
    case B.OrR{B.OrL{hc0}}: B.Q.le_rw(B.Q.zero(), c, B.Q.mul(B.Q.mul(s, s), a), B.Q.mul(B.Q.mul(s, s), a), hc0, B.Q.eq_refl(B.Q.mul(B.Q.mul(s, s), a)), B.Q.mul_nonneg(B.Q.mul(s, s), a, B.Q.mul_nonneg(s, s, hs, hs), ha))
    case B.OrR{B.OrR{hneg}}: B.Empty.elim(B.Q.le(c, B.Q.mul(B.Q.mul(s, s), a)), B.Q.lt_not_le(c, B.Q.zero(), hneg, hc))
def q_sq_bound_of_cs(+s: B.Q, +a: B.Q, +b: B.Q, +c: B.Q, +hs: B.Q.nonneg(s), +ha: B.Q.nonneg(a), +hb: B.Q.nonneg(b), +hc: B.Q.nonneg(c),
  hcs: B.Q.le(B.Q.sq(b), B.Q.mul(a, c)), hbd: B.Q.le(c, B.Q.mul(s, b))) -> B.Q.le(c, B.Q.mul(B.Q.mul(s, s), a)):
  q_sq_bound_of_cs.go(s, a, b, c, hs, ha, hb, hc, hcs, hbd, B.Q.tri(B.Q.zero(), c))

def square_spectral_bound(G: RM.RotGraph, +s: B.Q, +hs_nn: B.Q.nonneg(s), hbnd: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), s)) ->
  RM.HasSpectralBound(RM.RotGraph.n(rot_square(G)), RM.RotGraph.W(rot_square(G)), B.Q.mul(s, s)):
  match G hbnd:
    case RM.MkRotGraph{+n, +d, _, +hd, +A, +hA, +hAs, _, +hA1, +W, _, hW_def} hbnd0:
      +f => +hf => horth =>
        +W0 = walk_mat(n, d, A); +hW0 = walk_mat_shape(n, d, A); +Wsq = Mat.mat_mul(n, W0, W0); +hWsq = Mat.mat_shape_mul(n, n, n, W0, W0, hW0, hW0)
        +v = RM.mat_vec(W0, f); +hv = RM.mat_vec_len(n, n, W0, f, hW0); +u = RM.mat_vec(Wsq, f); +hu = RM.mat_vec_len(n, n, Wsq, f, hWsq)
        +hWv = Vec.qvec_eq_t3(RM.mat_vec(W, v), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, v))), RM.mat_vec(W0, v), u,
          hW_def(v, hv), Vec.qvec_eq_sym(RM.mat_vec(W0, v), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, v))), mat_vec_walk_mat(n, d, A, v, hA, hv)),
          Vec.qvec_eq_sym(u, RM.mat_vec(W0, v), RM.mat_vec_mul_assoc(n, n, n, W0, W0, f, hW0, hW0, hf)))
        +hbd = B.Q.le_rw(RM.norm_sq(RM.mat_vec(W, v)), RM.norm_sq(u), B.Q.mul(s, RM.norm_sq(v)), B.Q.mul(s, RM.norm_sq(v)),
          RM.norm_sq_congr(RM.mat_vec(W, v), u, hWv), B.Q.eq_refl(B.Q.mul(s, RM.norm_sq(v))), hbnd0(v, hv, walk_mat_orth_const(n, d, hd, A, hA, hAs, hA1, f, hf, horth)))
        +hsa = B.Q.eq_trans(RM.norm_sq(v), Vec.qdot(f, RM.mat_vec(W0, v)), Vec.qdot(f, u),
          B.Q.eq_sym(Vec.qdot(f, RM.mat_vec(W0, v)), RM.norm_sq(v), walk_mat_self_adjoint(n, d, hd, A, hA, hAs, f, v, hf, hv)),
          Vec.qdot_congr(f, f, RM.mat_vec(W0, v), u, Vec.qvec_eq_refl(f), Vec.qvec_eq_sym(u, RM.mat_vec(W0, v), RM.mat_vec_mul_assoc(n, n, n, W0, W0, f, hW0, hW0, hf))))
        +hcs = B.Q.le_rw(B.Q.sq(Vec.qdot(f, u)), B.Q.sq(RM.norm_sq(v)), B.Q.mul(RM.norm_sq(f), RM.norm_sq(u)), B.Q.mul(RM.norm_sq(f), RM.norm_sq(u)),
          B.Q.mul_congr(Vec.qdot(f, u), RM.norm_sq(v), Vec.qdot(f, u), RM.norm_sq(v), B.Q.eq_sym(RM.norm_sq(v), Vec.qdot(f, u), hsa), B.Q.eq_sym(RM.norm_sq(v), Vec.qdot(f, u), hsa)),
          B.Q.eq_refl(B.Q.mul(RM.norm_sq(f), RM.norm_sq(u))), RM.cauchy_schwarz_sq(n, f, u, hf, hu))
        q_sq_bound_of_cs(s, RM.norm_sq(f), RM.norm_sq(v), RM.norm_sq(u), hs_nn, RM.norm_sq_nonneg(f), RM.norm_sq_nonneg(v), RM.norm_sq_nonneg(u), hcs, hbd)

# Comptime exact-`W*W` equivalence & wrapper (`Mat.mat_mul(n, W, W)`).
def rot_square_W_vec_eq(~G: RM.RotGraph, +f: Vec.QVec(), +hf: {RM.vec_len(f) == RM.RotGraph.n(G) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.mat_vec(Mat.mat_mul(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.W(G)), f)):
  +n = RM.RotGraph.n(G); +d = RM.RotGraph.d(G); +A = RM.RotGraph.A_hat(G); +hA = RM.RotGraph.hA_shape(G); +W = RM.RotGraph.W(G); +hW = RM.RotGraph.hW_shape(G)
  +W0 = walk_mat(n, d, A); +hW0 = walk_mat_shape(n, d, A)
  +h0 = Vec.qvec_eq_trans(RM.mat_vec(W0, f), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f))), RM.mat_vec(W, f), mat_vec_walk_mat(n, d, A, f, hA, hf), Vec.qvec_eq_sym(RM.mat_vec(W, f), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f))), RM.RotGraph.hW_def(G, f, hf)))
  +h1 = Vec.qvec_eq_trans(RM.mat_vec(W0, RM.mat_vec(W, f)), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, RM.mat_vec(W, f)))), RM.mat_vec(W, RM.mat_vec(W, f)),
    mat_vec_walk_mat(n, d, A, RM.mat_vec(W, f), hA, RM.mat_vec_len(n, n, W, f, hW)), Vec.qvec_eq_sym(RM.mat_vec(W, RM.mat_vec(W, f)), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, RM.mat_vec(W, f)))), RM.RotGraph.hW_def(G, RM.mat_vec(W, f), RM.mat_vec_len(n, n, W, f, hW))))
  B.Eq.subst(Vec.QMat(), t => Vec.qvec_eq(RM.mat_vec(t, f), RM.mat_vec(Mat.mat_mul(n, W, W), f)), Mat.mat_mul(n, W0, W0), RM.RotGraph.W(rot_square(G)), Equal.sym(Vec.QMat(), RM.RotGraph.W(rot_square(G)), Mat.mat_mul(n, W0, W0), rot_square_W_canon(G)),
    Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(n, W0, W0), f), RM.mat_vec(W0, RM.mat_vec(W0, f)), RM.mat_vec(W, RM.mat_vec(W, f)), RM.mat_vec(Mat.mat_mul(n, W, W), f),
      RM.mat_vec_mul_assoc(n, n, n, W0, W0, f, hW0, hW0, hf),
      Vec.qvec_eq_trans(RM.mat_vec(W0, RM.mat_vec(W0, f)), RM.mat_vec(W0, RM.mat_vec(W, f)), RM.mat_vec(W, RM.mat_vec(W, f)), RM.mat_vec_congr(W0, W0, RM.mat_vec(W0, f), RM.mat_vec(W, f), Mat.mat_eq_refl(W0), h0), h1),
      Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(n, W, W), f), RM.mat_vec(W, RM.mat_vec(W, f)), RM.mat_vec_mul_assoc(n, n, n, W, W, f, hW, hW, hf))))
def rot_square_W_eq(~G: RM.RotGraph) -> Mat.mat_eq(RM.RotGraph.W(rot_square(G)), Mat.mat_mul(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.W(G))):
  +n = RM.RotGraph.n(G); +W = RM.RotGraph.W(G); +hW = RM.RotGraph.hW_shape(G)
  ZZ.mat_eq_of_mat_vec(~Unit, ~(_ => RM.RotGraph.n(G)), ~(_ => RM.RotGraph.n(G)), ~(_ => RM.RotGraph.W(rot_square(G))), ~(_ => Mat.mat_mul(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.W(G))),
    ~(_ => +v => +hv => rot_square_W_vec_eq(~G, v, hv)), Unit{},
    B.Eq.subst(Nat, t => Mat.mat_shape(t, t, RM.RotGraph.W(rot_square(G))), RM.RotGraph.n(rot_square(G)), n, rot_square_n(G), RM.RotGraph.hW_shape(rot_square(G))), Mat.mat_shape_mul(n, n, n, W, W, hW, hW))
def rot_square_exact(~G: RM.RotGraph) -> RM.RotGraph:
  +n = RM.RotGraph.n(G); +d = RM.RotGraph.d(G); +d2 = N.nat_mul(d, d); +W = RM.RotGraph.W(G); +hW = RM.RotGraph.hW_shape(G)
  +hA = RM.RotGraph.hA_shape(rot_square(G)); +hAs = RM.RotGraph.hA_sym(rot_square(G)); +hAi = RM.RotGraph.hA_inv(rot_square(G)); +hA1 = RM.RotGraph.hA_ones(rot_square(G))
  +en = rot_square_n(G); +ed = rot_square_d(G)
  +end2 = Equal.trans(Nat, N.nat_mul(RM.RotGraph.n(rot_square(G)), RM.RotGraph.d(rot_square(G))), N.nat_mul(n, RM.RotGraph.d(rot_square(G))), N.nat_mul(n, d2),
    Equal.cong(Nat, Nat, t => N.nat_mul(t, RM.RotGraph.d(rot_square(G))), RM.RotGraph.n(rot_square(G)), n, en), Equal.cong(Nat, Nat, t => N.nat_mul(n, t), RM.RotGraph.d(rot_square(G)), d2, ed))
  RM.MkRotGraph{n, d2, RM.RotGraph.hn(G), N.nat_mul_ge1(d, d, RM.RotGraph.hd(G), RM.RotGraph.hd(G)), RM.RotGraph.A_hat(rot_square(G)),
    B.Eq.subst(Nat, t => Mat.mat_shape(t, t, RM.RotGraph.A_hat(rot_square(G))), N.nat_mul(RM.RotGraph.n(rot_square(G)), RM.RotGraph.d(rot_square(G))), N.nat_mul(n, d2), end2, hA),
    B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, RM.RotGraph.A_hat(rot_square(G))), RM.RotGraph.A_hat(rot_square(G))), N.nat_mul(RM.RotGraph.n(rot_square(G)), RM.RotGraph.d(rot_square(G))), N.nat_mul(n, d2), end2, hAs),
    B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, RM.RotGraph.A_hat(rot_square(G)), RM.RotGraph.A_hat(rot_square(G))), Mat.mat_id(t)), N.nat_mul(RM.RotGraph.n(rot_square(G)), RM.RotGraph.d(rot_square(G))), N.nat_mul(n, d2), end2, hAi),
    B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(RM.RotGraph.A_hat(rot_square(G)), RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(RM.RotGraph.n(rot_square(G)), RM.RotGraph.d(rot_square(G))), N.nat_mul(n, d2), end2, hA1),
    Mat.mat_mul(n, W, W), Mat.mat_shape_mul(n, n, n, W, W, hW, hW),
    +f => +hf => Vec.qvec_eq_trans(RM.mat_vec(Mat.mat_mul(n, W, W), f), RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.vec_avg(n, d2, RM.mat_vec(RM.RotGraph.A_hat(rot_square(G)), RM.vec_lift(d2, f))),
      Vec.qvec_eq_sym(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.mat_vec(Mat.mat_mul(n, W, W), f), rot_square_W_vec_eq(~G, f, hf)),
      B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.vec_avg(n, t, RM.mat_vec(RM.RotGraph.A_hat(rot_square(G)), RM.vec_lift(t, f)))), RM.RotGraph.d(rot_square(G)), d2, ed,
        B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.vec_avg(t, RM.RotGraph.d(rot_square(G)), RM.mat_vec(RM.RotGraph.A_hat(rot_square(G)), RM.vec_lift(RM.RotGraph.d(rot_square(G)), f)))), RM.RotGraph.n(rot_square(G)), n, en,
          RM.RotGraph.hW_def(rot_square(G), f, Equal.trans(Nat, RM.vec_len(f), n, RM.RotGraph.n(rot_square(G)), hf, Equal.sym(Nat, RM.RotGraph.n(rot_square(G)), n, en))))))}
def rot_square_exact_W(~G: RM.RotGraph) -> {RM.RotGraph.W(rot_square_exact(~G)) == Mat.mat_mul(RM.RotGraph.n(G), RM.RotGraph.W(G), RM.RotGraph.W(G)) : Vec.QMat()}: {==}
def square_spectral_bound_exact(~G: RM.RotGraph, +s: B.Q, +hs_nn: B.Q.nonneg(s), hbnd: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), s)) ->
  RM.HasSpectralBound(RM.RotGraph.n(rot_square_exact(~G)), RM.RotGraph.W(rot_square_exact(~G)), B.Q.mul(s, s)):
  +f => +hf => horth =>
    +n = RM.RotGraph.n(G); +W = RM.RotGraph.W(G)
    +h0 = square_spectral_bound(G, s, hs_nn, hbnd)(f, Equal.trans(Nat, RM.vec_len(f), n, RM.RotGraph.n(rot_square(G)), hf, Equal.sym(Nat, RM.RotGraph.n(rot_square(G)), n, rot_square_n(G))), horth)
    B.Q.le_rw(RM.norm_sq(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f)), RM.norm_sq(RM.mat_vec(Mat.mat_mul(n, W, W), f)), B.Q.mul(B.Q.mul(s, s), RM.norm_sq(f)), B.Q.mul(B.Q.mul(s, s), RM.norm_sq(f)),
      RM.norm_sq_congr(RM.mat_vec(RM.RotGraph.W(rot_square(G)), f), RM.mat_vec(Mat.mat_mul(n, W, W), f), rot_square_W_vec_eq(~G, f, hf)), B.Q.eq_refl(B.Q.mul(B.Q.mul(s, s), RM.norm_sq(f))), h0)

