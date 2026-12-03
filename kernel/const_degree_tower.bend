import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as Vec
import ./matrices.bend as Mat
import ./scales.bend as Sc
import ./mitosis.bend as M
import ./rotation_maps.bend as RM
import ./zig_zag.bend as ZZ
import ./finite_fields.bend as FF
import ./graph_square.bend as GSq
import ./graph_tensor.bend as GTen
import ./affine_expander.bend as AE

# ============================================================================
# Theory of N (`ToN`) — Layer 2d: Unboundedly Growing, Fixed Constant-Degree
# Uniform Continuum Spectral Gap Tower (`categories/const_degree_tower.bend`)
#
# 100% pure constructive Bend 2 over exact rationals Q (ZERO square roots):
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory
# termination.
#
# Given ANY runtime prime environment `+E : AE.PrimeEnv` with `q >= 160`
# (ZERO comptime `~` specialization on `E`, so `q = 163` NEVER evaluates
# `163^2`, `163^4`, or `163^8` at typecheck time!):
#   1. Cloud-size lift from `H0 = AE.affine_rot_graph(E)` (`q^2` vertices,
#      degree `q`, spectral bound `1/q`):
#        - `H_sq   = H0 (x) H0`      (`q^4` vertices, deg `q^2`, bound `1/q`)
#        - `H_star = H_sq (z) H0`    (`q^6` vertices, deg `q^2`, bound `4/q`)
#        - `H_ss   = H_star (z) H0`  (`q^8` vertices, deg `q^2`, bound `10/q <= 1/16`)
#   2. Recursive constant-degree growing expander tower `tower_graph(E, k)`:
#        - `G_0     = canonical(H_ss^2)`         (`q^8` vertices, deg `q^4`, bound `1/256 <= 1/4`)
#        - `G_{k+1} = canonical(G_k^2 (z) H_ss)` (`q^{8(k+2)}` vertices, deg `q^4`, bound `2*(1/16+1/16) = 1/4`)
#   3. Uniform normalized Laplacian spectral gap `>= 1/2` for EVERY scale `k`
#      and Mitosis primality for EVERY `beta >= 6` (`beta * (1/2) >= 3`).
#   4. Constructive `Sc.ScaleTower` + `Sc.HasUniformContinuumGap` packaged in
#      `ConstDegreeTowerCert`, instantiated at `q = 163` in
#      `ton_const_degree_continuum_tower()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Spectral Combinators & Nat Growth Lemmas
# ----------------------------------------------------------------------------

def q_sixteenth_nonneg() -> B.Q.nonneg(B.Q.sixteenth()): B.Q.le_of_dec(B.Q.zero(), B.Q.sixteenth(), {==})
def q_quarter_le_half_sq() -> B.Q.le(B.Q.quarter(), B.Q.sq(B.Q.half())): B.Q.le_of_dec(B.Q.quarter(), B.Q.sq(B.Q.half()), {==})
def q_sq_sixteenth_le_quarter() -> B.Q.le(B.Q.mul(B.Q.sixteenth(), B.Q.sixteenth()), B.Q.quarter()): B.Q.le_of_dec(B.Q.mul(B.Q.sixteenth(), B.Q.sixteenth()), B.Q.quarter(), {==})
def q_zz_step_le_quarter() -> B.Q.le(B.Q.mul(B.Q.two(), B.Q.add(B.Q.sixteenth(), B.Q.sixteenth())), B.Q.quarter()): B.Q.le_of_dec(B.Q.mul(B.Q.two(), B.Q.add(B.Q.sixteenth(), B.Q.sixteenth())), B.Q.quarter(), {==})
def q_half_eq_one_sub_half() -> B.Q.eq(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.half())):
  B.Q.le_antisymm(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.half()), B.Q.le_of_dec(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.half()), {==}), B.Q.le_of_dec(B.Q.sub(B.Q.one(), B.Q.half()), B.Q.half(), {==}))

# Key pure-rational bound: for ANY `q >= 160`, `2 * (2 * (1/q + 1/q) + 1/q) <= 1/16` (`10/q <= 1/16`).
def ten_inv_le_sixteenth(+q: Nat, +hq1: N.NatLe(1n, q), h160: N.NatLe(160n, q)) ->
  B.Q.le(B.Q.mul(B.Q.two(), B.Q.add(B.Q.mul(B.Q.two(), B.Q.add(N.q_inv_nat(q), N.q_inv_nat(q))), N.q_inv_nat(q))), B.Q.sixteenth()):
  +qq = N.q_of_nat(q); +qi = N.q_inv_nat(q); +s_ss = B.Q.mul(B.Q.two(), B.Q.add(B.Q.mul(B.Q.two(), B.Q.add(qi, qi)), qi))
  +hlhs = R.Ring.q_eq_ideal({Con{qq, Con{qi, Nil{}}} : R.QEnv()},
    R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{1}, R.QV{1}}}, R.QV{1}}}}, R.QC{B.Q.ten()},
    Con{R.EqHyp{R.QC{B.Q.ten()}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, N.q_of_nat_mul_inv(q, hq1)}, Nil{}}, {==})
  +hmul = B.Q.le_rw(B.Q.ten(), B.Q.mul(qq, s_ss), B.Q.mul(qq, B.Q.sixteenth()), B.Q.mul(qq, B.Q.sixteenth()),
    B.Q.eq_sym(B.Q.mul(qq, s_ss), B.Q.ten(), hlhs), B.Q.eq_refl(B.Q.mul(qq, B.Q.sixteenth())),
    B.Q.le_trans(B.Q.ten(), B.Q.mul(N.q_of_nat(160n), B.Q.sixteenth()), B.Q.mul(qq, B.Q.sixteenth()),
      B.Q.le_of_dec(B.Q.ten(), B.Q.mul(N.q_of_nat(160n), B.Q.sixteenth()), {==}),
      B.Q.le_mul_nonneg(N.q_of_nat(160n), qq, B.Q.sixteenth(), N.q_of_nat_mono(160n, q, h160), q_sixteenth_nonneg())))
  B.Q.le_mul_pos_cancel_left(qq, s_ss, B.Q.sixteenth(), N.q_of_nat_pos(q, hq1), hmul)

def spectral_bound_weaken(+n: Nat, +W: Vec.QMat(), +s1: B.Q, +s2: B.Q, hle: B.Q.le(s1, s2), hbnd: RM.HasSpectralBound(n, W, s1)) -> RM.HasSpectralBound(n, W, s2):
  +v => hv => horth => B.Q.le_trans(RM.norm_sq(RM.mat_vec(W, v)), B.Q.mul(s1, RM.norm_sq(v)), B.Q.mul(s2, RM.norm_sq(v)), hbnd(v, hv, horth), B.Q.le_mul_nonneg(s1, s2, RM.norm_sq(v), hle, RM.norm_sq_nonneg(v)))

# ----------------------------------------------------------------------------
# 2. Pure-`Data` Canonical Rotation Carrier (`RotData`) & Runtime Walk Laws
# ----------------------------------------------------------------------------

type RotData is Data:
  MkRotData{
    n: Nat, d: Nat, hn: N.NatLe(1n, n), hd: N.NatLe(1n, d), A_hat: Vec.QMat(),
    hA_shape: Mat.mat_shape(N.nat_mul(n, d), N.nat_mul(n, d), A_hat),
    hA_sym: Mat.mat_eq(Mat.mat_transpose(N.nat_mul(n, d), A_hat), A_hat),
    hA_inv: Mat.mat_eq(Mat.mat_mul(N.nat_mul(n, d), A_hat, A_hat), Mat.mat_id(N.nat_mul(n, d))),
    hA_ones: Vec.qvec_eq(RM.mat_vec(A_hat, RM.vec_ones(N.nat_mul(n, d))), RM.vec_ones(N.nat_mul(n, d)))
  }

def RotData.n(+D: RotData) -> Nat: MkRotData{n, _, _, _, _, _, _, _, _} = D; n
def RotData.d(+D: RotData) -> Nat: MkRotData{_, d, _, _, _, _, _, _, _} = D; d
def RotData.hn(+D: RotData) -> N.NatLe(1n, RotData.n(D)): MkRotData{_, _, hn, _, _, _, _, _, _} = D; hn
def RotData.hd(+D: RotData) -> N.NatLe(1n, RotData.d(D)): MkRotData{_, _, _, hd, _, _, _, _, _} = D; hd
def RotData.A(+D: RotData) -> Vec.QMat(): MkRotData{_, _, _, _, A, _, _, _, _} = D; A
def RotData.hA(+D: RotData) -> Mat.mat_shape(N.nat_mul(RotData.n(D), RotData.d(D)), N.nat_mul(RotData.n(D), RotData.d(D)), RotData.A(D)): MkRotData{_, _, _, _, _, h, _, _, _} = D; h
def RotData.hAs(+D: RotData) -> Mat.mat_eq(Mat.mat_transpose(N.nat_mul(RotData.n(D), RotData.d(D)), RotData.A(D)), RotData.A(D)): MkRotData{_, _, _, _, _, _, h, _, _} = D; h
def RotData.hAi(+D: RotData) -> Mat.mat_eq(Mat.mat_mul(N.nat_mul(RotData.n(D), RotData.d(D)), RotData.A(D), RotData.A(D)), Mat.mat_id(N.nat_mul(RotData.n(D), RotData.d(D)))): MkRotData{_, _, _, _, _, _, _, h, _} = D; h
def RotData.hA1(+D: RotData) -> Vec.qvec_eq(RM.mat_vec(RotData.A(D), RM.vec_ones(N.nat_mul(RotData.n(D), RotData.d(D)))), RM.vec_ones(N.nat_mul(RotData.n(D), RotData.d(D)))): MkRotData{_, _, _, _, _, _, _, _, h} = D; h
def RotData.W(+D: RotData) -> Vec.QMat(): MkRotData{+n, +d, _, _, +A, _, _, _, _} = D; GSq.walk_mat(n, d, A)
def RotData.hW(+D: RotData) -> Mat.mat_shape(RotData.n(D), RotData.n(D), RotData.W(D)): MkRotData{+n, +d, _, _, +A, _, _, _, _} = D; GSq.walk_mat_shape(n, d, A)

def rot_to_data(G: RM.RotGraph) -> RotData:
  match G:
    case RM.MkRotGraph{n, d, hn, hd, A, hA, hAs, hAi, hA1, _, _, _}: MkRotData{n, d, hn, hd, A, hA, hAs, hAi, hA1}
def rot_of_data(+D: RotData) -> RM.RotGraph:
  match D:
    case MkRotData{+n, +d, +hn, +hd, +A, +hA, +hAs, +hAi, +hA1}:
      RM.MkRotGraph{n, d, hn, hd, A, hA, hAs, hAi, hA1, GSq.walk_mat(n, d, A), GSq.walk_mat_shape(n, d, A), +f => hf => GSq.mat_vec_walk_mat(n, d, A, f, hA, hf)}
def rot_of_data_n(+D: RotData) -> {RM.RotGraph.n(rot_of_data(D)) == RotData.n(D) : Nat}:
  match D:
    case MkRotData{_, _, _, _, _, _, _, _, _}: {==}
def rot_of_data_d(+D: RotData) -> {RM.RotGraph.d(rot_of_data(D)) == RotData.d(D) : Nat}:
  match D:
    case MkRotData{_, _, _, _, _, _, _, _, _}: {==}
def rot_to_data_n(G: RM.RotGraph) -> {RotData.n(rot_to_data(G)) == RM.RotGraph.n(G) : Nat}:
  match G:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _}: {==}
def rot_to_data_d(G: RM.RotGraph) -> {RotData.d(rot_to_data(G)) == RM.RotGraph.d(G) : Nat}:
  match G:
    case RM.MkRotGraph{_, _, _, _, _, _, _, _, _, _, _, _}: {==}

def spectral_bound_to_data(G: RM.RotGraph, +s: B.Q, hbnd: RM.HasSpectralBound(RM.RotGraph.n(G), RM.RotGraph.W(G), s)) ->
  RM.HasSpectralBound(RotData.n(rot_to_data(G)), RotData.W(rot_to_data(G)), s):
  match G hbnd:
    case RM.MkRotGraph{+n, +d, _, _, +A, +hA, _, _, _, +W, _, hW_def} hbnd0:
      +f => +hf => horth =>
        +heq = Vec.qvec_eq_trans(RM.mat_vec(W, f), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f))), RM.mat_vec(GSq.walk_mat(n, d, A), f),
          hW_def(f, hf), Vec.qvec_eq_sym(RM.mat_vec(GSq.walk_mat(n, d, A), f), RM.vec_avg(n, d, RM.mat_vec(A, RM.vec_lift(d, f))), GSq.mat_vec_walk_mat(n, d, A, f, hA, hf)))
        B.Q.le_rw(RM.norm_sq(RM.mat_vec(W, f)), RM.norm_sq(RM.mat_vec(GSq.walk_mat(n, d, A), f)), B.Q.mul(s, RM.norm_sq(f)), B.Q.mul(s, RM.norm_sq(f)),
          RM.norm_sq_congr(RM.mat_vec(W, f), RM.mat_vec(GSq.walk_mat(n, d, A), f), heq), B.Q.eq_refl(B.Q.mul(s, RM.norm_sq(f))), hbnd0(f, hf, horth))

def spectral_bound_of_data(+D: RotData, +s: B.Q, hbnd: RM.HasSpectralBound(RotData.n(D), RotData.W(D), s)) ->
  RM.HasSpectralBound(RM.RotGraph.n(rot_of_data(D)), RM.RotGraph.W(rot_of_data(D)), s):
  match D hbnd:
    case MkRotData{_, _, _, _, _, _, _, _, _} hbnd0: hbnd0

def RotData.W_def(+D: RotData, +f: Vec.QVec(), +hf: {RM.vec_len(f) == RotData.n(D) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(RotData.W(D), f), RM.vec_avg(RotData.n(D), RotData.d(D), RM.mat_vec(RotData.A(D), RM.vec_lift(RotData.d(D), f)))):
  match D hf:
    case MkRotData{+n, +d, _, _, +A, +hA, _, _, _} +hf0: GSq.mat_vec_walk_mat(n, d, A, f, hA, hf0)

def RotData.W_sa(+D: RotData, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == RotData.n(D) : Nat}, hv: {RM.vec_len(v) == RotData.n(D) : Nat}) ->
  B.Q.eq(Vec.qdot(u, RM.mat_vec(RotData.W(D), v)), Vec.qdot(RM.mat_vec(RotData.W(D), u), v)):
  match D hu hv:
    case MkRotData{+n, +d, _, +hd, +A, +hA, +hAs, _, _} +hu0 +hv0: GSq.walk_mat_self_adjoint(n, d, hd, A, hA, hAs, u, v, hu0, hv0)

def RotData.W_sym(+D: RotData) -> Mat.mat_eq(Mat.mat_transpose(RotData.n(D), RotData.W(D)), RotData.W(D)):
  ZZ.mat_sym_of_self_adjoint(~RotData, ~RotData.n, ~RotData.W, ~RotData.hW, ~RotData.W_sa, D)

def RotData.W_ones(+D: RotData) -> Vec.qvec_eq(RM.mat_vec(RotData.W(D), RM.vec_ones(RotData.n(D))), RM.vec_ones(RotData.n(D))):
  match D:
    case MkRotData{+n, +d, _, +hd, +A, +hA, _, _, +hA1}: GSq.walk_mat_ones(n, d, hd, A, hA, hA1)

def RotData.W_contraction(+D: RotData, +f: Vec.QVec(), +hf: {RM.vec_len(f) == RotData.n(D) : Nat}) -> B.Q.le(RM.norm_sq(RM.mat_vec(RotData.W(D), f)), RM.norm_sq(f)):
  match D hf:
    case MkRotData{+n, +d, _, +hd, +A, +hA, +hAs, +hAi, _} +hf0:
      +nd = N.nat_mul(n, d); +qd = N.q_of_nat(d); +lf = RM.vec_lift(d, f); +x = RM.mat_vec(A, lf); +Wf = RM.mat_vec(GSq.walk_mat(n, d, A), f)
      +np = RM.norm_sq(RM.cloud_par(n, d, x)); +nq = RM.norm_sq(RM.cloud_perp(n, d, x))
      +hlhs = B.Q.eq_trans(B.Q.mul(qd, RM.norm_sq(Wf)), B.Q.mul(qd, RM.norm_sq(RM.vec_avg(n, d, x))), np,
        B.Q.mul_congr_r(qd, RM.norm_sq(Wf), RM.norm_sq(RM.vec_avg(n, d, x)), RM.norm_sq_congr(Wf, RM.vec_avg(n, d, x), GSq.mat_vec_walk_mat(n, d, A, f, hA, hf0))),
        B.Q.eq_sym(np, B.Q.mul(qd, RM.norm_sq(RM.vec_avg(n, d, x))), RM.cloud_par_norm_sq(n, d, x, hd)))
      +hrhs = B.Q.eq_t3(B.Q.add(np, nq), RM.norm_sq(x), RM.norm_sq(lf), B.Q.mul(qd, RM.norm_sq(f)),
        B.Q.eq_sym(RM.norm_sq(x), B.Q.add(np, nq), RM.cloud_pythagoras(n, d, x, hd, RM.mat_vec_len(nd, nd, A, lf, hA))),
        ZZ.mat_preserves_norm_sq(nd, A, hA, hAs, hAi, lf, RM.vec_lift_len_of(n, d, f, hf0)), RM.norm_sq_lift(n, d, f, hd, hf0))
      B.Q.le_mul_pos_cancel_left(qd, RM.norm_sq(Wf), RM.norm_sq(f), N.q_of_nat_pos(d, hd),
        B.Q.le_rw(np, B.Q.mul(qd, RM.norm_sq(Wf)), B.Q.add(np, nq), B.Q.mul(qd, RM.norm_sq(f)), B.Q.eq_sym(B.Q.mul(qd, RM.norm_sq(Wf)), np, hlhs), hrhs,
          B.Q.le_rw(B.Q.add(np, B.Q.zero()), np, B.Q.add(np, nq), B.Q.add(np, nq), B.Q.add_zero_r(np), B.Q.eq_refl(B.Q.add(np, nq)), B.Q.le_add_le(np, np, B.Q.zero(), nq, B.Q.le_refl(np), RM.norm_sq_nonneg(RM.cloud_perp(n, d, x))))))

def rt_block_contraction(+DH: RotData, +n: Nat, +x: Vec.QVec(), hx: {RM.vec_len(x) == N.nat_mul(n, RotData.n(DH)) : Nat}) ->
  B.Q.le(RM.norm_sq(ZZ.vec_block_apply(n, RotData.n(DH), RotData.W(DH), x)), RM.norm_sq(x)):
  match n hx:
    case 0n hx0:
      match x hx0:
        case Nil{} _: B.Q.le_refl(B.Q.zero())
        case Con{_, xs} h0: B.Empty.elim(B.Q.le(B.Q.zero(), RM.norm_sq(x)), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 +hx1:
      +m = RotData.n(DH); +W = RotData.W(DH); +x0 = RM.vec_take(m, x); +xr = RM.vec_drop(m, x); +Wx0 = RM.mat_vec(W, x0); +br = ZZ.vec_block_apply(n1, m, W, xr)
      +hR = B.Q.eq_trans(B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), RM.norm_sq(Vec.list_append(B.Q, x0, xr)), RM.norm_sq(x),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, x0, xr)), B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), Vec.qdot_append(x0, xr, x0, xr, {==})),
        RM.norm_sq_congr(Vec.list_append(B.Q, x0, xr), x, Vec.qvec_eq_of_eq(Vec.list_append(B.Q, x0, xr), x, RM.vec_take_drop_append(m, x))))
      B.Q.le_rw(B.Q.add(RM.norm_sq(Wx0), RM.norm_sq(br)), RM.norm_sq(Vec.list_append(B.Q, Wx0, br)), B.Q.add(RM.norm_sq(x0), RM.norm_sq(xr)), RM.norm_sq(x),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, Wx0, br)), B.Q.add(RM.norm_sq(Wx0), RM.norm_sq(br)), Vec.qdot_append(Wx0, br, Wx0, br, {==})), hR,
        B.Q.le_add_le(RM.norm_sq(Wx0), RM.norm_sq(x0), RM.norm_sq(br), RM.norm_sq(xr), RotData.W_contraction(DH, x0, RM.vec_take_len(m, N.nat_mul(n1, m), x, hx1)), rt_block_contraction(DH, n1, xr, RM.vec_drop_len(m, N.nat_mul(n1, m), x, hx1))))

def rt_B_tilde_contraction(+DH: RotData, +n: Nat, +x: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(n, RotData.n(DH)) : Nat}) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(ZZ.zz_B_tilde(n, RotData.W(DH)), x)), RM.norm_sq(x)):
  +m = RotData.n(DH); +W = RotData.W(DH)
  B.Q.le_rw(RM.norm_sq(ZZ.vec_block_apply(n, m, W, x)), RM.norm_sq(RM.mat_vec(ZZ.zz_B_tilde(n, W), x)), RM.norm_sq(x), RM.norm_sq(x),
    RM.norm_sq_congr(ZZ.vec_block_apply(n, m, W, x), RM.mat_vec(ZZ.zz_B_tilde(n, W), x), Vec.qvec_eq_sym(RM.mat_vec(ZZ.zz_B_tilde(n, W), x), ZZ.vec_block_apply(n, m, W, x), ZZ.mat_vec_diag_blocks(n, m, m, W, RotData.hW(DH), x, hx))),
    B.Q.eq_refl(RM.norm_sq(x)), rt_block_contraction(DH, n, x, hx))

def rt_block_perp_bound(~Env: Data, ~mkD: @+e: Env -> RotData, ~mkS: @+e: Env -> B.Q,
  ~mkH: @+e: Env -> RM.HasSpectralBound(RotData.n(mkD(e)), RotData.W(mkD(e)), mkS(e)),
  +e: Env, +n: Nat, +z: Vec.QVec(), hz: {RM.vec_len(z) == N.nat_mul(n, RotData.n(mkD(e))) : Nat}) ->
  B.Q.le(RM.norm_sq(ZZ.vec_block_apply(n, RotData.n(mkD(e)), RotData.W(mkD(e)), RM.cloud_perp(n, RotData.n(mkD(e)), z))),
         B.Q.mul(mkS(e), RM.norm_sq(RM.cloud_perp(n, RotData.n(mkD(e)), z)))):
  match n hz:
    case 0n hz0:
      match z hz0:
        case Nil{} _: B.Q.le_of_eq(B.Q.zero(), B.Q.mul(mkS(e), B.Q.zero()), B.Q.eq_sym(B.Q.mul(mkS(e), B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(mkS(e))))
        case Con{_, xs} h0: B.Empty.elim(B.Q.le(B.Q.zero(), B.Q.mul(mkS(e), RM.norm_sq(Vec.qvec_sub(z, Nil{})))), N.nat_succ_ne_zero(RM.vec_len(xs), h0))
    case 1n+n1 +hz1:
      +DH = mkD(e); +sH = mkS(e); +m = RotData.n(DH); +hm = RotData.hn(DH); +W = RotData.W(DH)
      +z0 = RM.vec_take(m, z); +zr = RM.vec_drop(m, z); +hz0 = RM.vec_take_len(m, N.nat_mul(n1, m), z, hz1)
      +c0 = RM.vec_const(m, B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0))); +p0 = Vec.qvec_sub(z0, c0); +pr = RM.cloud_perp(n1, m, zr); +p = RM.cloud_perp(1n+n1, m, z)
      +hzc = Equal.trans(Nat, RM.vec_len(z0), m, RM.vec_len(c0), hz0, Equal.sym(Nat, RM.vec_len(c0), m, RM.vec_const_len(m, B.Q.mul(N.q_inv_nat(m), RM.vec_sum(z0)))))
      +hp0 = Equal.trans(Nat, RM.vec_len(p0), RM.vec_len(z0), m, Vec.qvec_sub_len(z0, c0, hzc), hz0)
      +hsplit = Equal.trans(Vec.QVec(), p, Vec.qvec_sub(Vec.list_append(B.Q, z0, zr), Vec.list_append(B.Q, c0, RM.cloud_par(n1, m, zr))), Vec.list_append(B.Q, p0, pr),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => Vec.qvec_sub(s, RM.cloud_par(1n+n1, m, z)), z, Vec.list_append(B.Q, z0, zr), Equal.sym(Vec.QVec(), Vec.list_append(B.Q, z0, zr), z, RM.vec_take_drop_append(m, z))), ZZ.qvec_sub_append(z0, zr, c0, RM.cloud_par(n1, m, zr), hzc))
      +Wp0 = RM.mat_vec(W, p0); +bpr = ZZ.vec_block_apply(n1, m, W, pr)
      +hact = ZZ.app_cong(B.Q, RM.mat_vec(W, RM.vec_take(m, p)), Wp0, ZZ.vec_block_apply(n1, m, W, RM.vec_drop(m, p)), bpr,
        Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.mat_vec(W, s), RM.vec_take(m, p), p0, Equal.trans(Vec.QVec(), RM.vec_take(m, p), RM.vec_take(m, Vec.list_append(B.Q, p0, pr)), p0, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(m, s), p, Vec.list_append(B.Q, p0, pr), hsplit), RM.vec_take_append(m, p0, pr, hp0))),
        Equal.cong(Vec.QVec(), Vec.QVec(), s => ZZ.vec_block_apply(n1, m, W, s), RM.vec_drop(m, p), pr, Equal.trans(Vec.QVec(), RM.vec_drop(m, p), RM.vec_drop(m, Vec.list_append(B.Q, p0, pr)), pr, Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(m, s), p, Vec.list_append(B.Q, p0, pr), hsplit), RM.vec_drop_append(m, p0, pr, hp0))))
      +hL = B.Q.eq_trans(B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), RM.norm_sq(Vec.list_append(B.Q, Wp0, bpr)), RM.norm_sq(ZZ.vec_block_apply(1n+n1, m, W, p)),
        B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, Wp0, bpr)), B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), Vec.qdot_append(Wp0, bpr, Wp0, bpr, {==})),
        RM.norm_sq_congr(Vec.list_append(B.Q, Wp0, bpr), ZZ.vec_block_apply(1n+n1, m, W, p), Vec.qvec_eq_of_eq(Vec.list_append(B.Q, Wp0, bpr), ZZ.vec_block_apply(1n+n1, m, W, p), Equal.sym(Vec.QVec(), ZZ.vec_block_apply(1n+n1, m, W, p), Vec.list_append(B.Q, Wp0, bpr), hact))))
      +hR = B.Q.eq_t3(B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr))), B.Q.mul(sH, RM.norm_sq(Vec.list_append(B.Q, p0, pr))), B.Q.mul(sH, RM.norm_sq(p)),
        B.Q.eq_sym(B.Q.mul(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr))), B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul_add(sH, RM.norm_sq(p0), RM.norm_sq(pr))),
        B.Q.mul_congr_r(sH, B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr)), RM.norm_sq(Vec.list_append(B.Q, p0, pr)), B.Q.eq_sym(RM.norm_sq(Vec.list_append(B.Q, p0, pr)), B.Q.add(RM.norm_sq(p0), RM.norm_sq(pr)), Vec.qdot_append(p0, pr, p0, pr, {==}))),
        B.Q.mul_congr_r(sH, RM.norm_sq(Vec.list_append(B.Q, p0, pr)), RM.norm_sq(p), RM.norm_sq_congr(Vec.list_append(B.Q, p0, pr), p, Vec.qvec_eq_of_eq(Vec.list_append(B.Q, p0, pr), p, Equal.sym(Vec.QVec(), p, Vec.list_append(B.Q, p0, pr), hsplit)))))
      B.Q.le_rw(B.Q.add(RM.norm_sq(Wp0), RM.norm_sq(bpr)), RM.norm_sq(ZZ.vec_block_apply(1n+n1, m, W, p)), B.Q.add(B.Q.mul(sH, RM.norm_sq(p0)), B.Q.mul(sH, RM.norm_sq(pr))), B.Q.mul(sH, RM.norm_sq(p)),
        hL, hR, B.Q.le_add_le(RM.norm_sq(Wp0), B.Q.mul(sH, RM.norm_sq(p0)), RM.norm_sq(bpr), B.Q.mul(sH, RM.norm_sq(pr)),
          mkH(e)(p0, hp0, ZZ.cloud_perp_block0_orth(m, hm, z0, hz0)), rt_block_perp_bound(~Env, ~mkD, ~mkS, ~mkH, e, n1, zr, RM.vec_drop_len(m, N.nat_mul(n1, m), z, hz1))))

def rt_B_tilde_perp_bound(~Env: Data, ~mkD: @+e: Env -> RotData, ~mkS: @+e: Env -> B.Q,
  ~mkH: @+e: Env -> RM.HasSpectralBound(RotData.n(mkD(e)), RotData.W(mkD(e)), mkS(e)),
  +e: Env, +n: Nat, +z: Vec.QVec(), +hz: {RM.vec_len(z) == N.nat_mul(n, RotData.n(mkD(e))) : Nat}) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(ZZ.zz_B_tilde(n, RotData.W(mkD(e))), RM.cloud_perp(n, RotData.n(mkD(e)), z))),
         B.Q.mul(mkS(e), RM.norm_sq(RM.cloud_perp(n, RotData.n(mkD(e)), z)))):
  +DH = mkD(e); +sH = mkS(e); +m = RotData.n(DH); +nm = N.nat_mul(n, m); +W = RotData.W(DH); +p = RM.cloud_perp(n, m, z)
  +hp = Equal.trans(Nat, RM.vec_len(p), RM.vec_len(z), nm, Vec.qvec_sub_len(z, RM.cloud_par(n, m, z), Equal.trans(Nat, RM.vec_len(z), nm, RM.vec_len(RM.cloud_par(n, m, z)), hz, Equal.sym(Nat, RM.vec_len(RM.cloud_par(n, m, z)), nm, RM.cloud_par_len(n, m, z)))), hz)
  B.Q.le_rw(RM.norm_sq(ZZ.vec_block_apply(n, m, W, p)), RM.norm_sq(RM.mat_vec(ZZ.zz_B_tilde(n, W), p)), B.Q.mul(sH, RM.norm_sq(p)), B.Q.mul(sH, RM.norm_sq(p)),
    RM.norm_sq_congr(ZZ.vec_block_apply(n, m, W, p), RM.mat_vec(ZZ.zz_B_tilde(n, W), p), Vec.qvec_eq_sym(RM.mat_vec(ZZ.zz_B_tilde(n, W), p), ZZ.vec_block_apply(n, m, W, p), ZZ.mat_vec_diag_blocks(n, m, m, W, RotData.hW(DH), p, hp))),
    B.Q.eq_refl(B.Q.mul(sH, RM.norm_sq(p))), rt_block_perp_bound(~Env, ~mkD, ~mkS, ~mkH, e, n, z, hz))

# ----------------------------------------------------------------------------
# 3. Runtime Graph Tensor (`rt_tensor_data` + `rt_tensor_spectral_bound`)
# ----------------------------------------------------------------------------

def rt_ten_oc(+D1: RotData, +D2: RotData) -> GTen.OrthConj:
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +d1 = RotData.d(D1); +d2 = RotData.d(D2); +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2)
  +A1 = RotData.A(D1); +A2 = RotData.A(D2); +hA1 = RotData.hA(D1); +hA2 = RotData.hA(D2)
  GTen.MkOrthConj{N.nat_mul(m1, m2), N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2)), GTen.tensor_P(n1, n2, d1, d2), GTen.tensor_Q(n1, n2, d1, d2), ZZ.mat_kron(A1, A2),
    GTen.tensor_P_shape(n1, n2, d1, d2), GTen.tensor_P_shape(n1, d1, n2, d2), ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, hA1, hA2),
    GTen.tensor_P_transpose(n1, n2, d1, d2), ZZ.mat_kron_sym(m1, m2, A1, A2, hA1, hA2, RotData.hAs(D1), RotData.hAs(D2)),
    GTen.tensor_QP_inv(n1, d1, n2, d2), GTen.tensor_QP_inv(n1, n2, d1, d2), ZZ.mat_kron_inv(m1, m2, A1, A2, hA1, hA2, RotData.hAi(D1), RotData.hAi(D2))}

def rt_ten_A(+D1: RotData, +D2: RotData) -> Vec.QMat():
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +d1 = RotData.d(D1); +d2 = RotData.d(D2); +Ntot = N.nat_mul(N.nat_mul(n1, n2), N.nat_mul(d1, d2))
  Mat.mat_mul(Ntot, GTen.tensor_Q(n1, n2, d1, d2), Mat.mat_mul(Ntot, ZZ.mat_kron(RotData.A(D1), RotData.A(D2)), GTen.tensor_P(n1, n2, d1, d2)))

def rt_tensor_data(+D1: RotData, +D2: RotData) -> RotData:
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +d1 = RotData.d(D1); +d2 = RotData.d(D2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2)
  +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2); +Mtot = N.nat_mul(m1, m2); +Ntot = N.nat_mul(n12, d12)
  +A1 = RotData.A(D1); +A2 = RotData.A(D2); +K12 = ZZ.mat_kron(A1, A2); +P = GTen.tensor_P(n1, n2, d1, d2); +Q = GTen.tensor_Q(n1, n2, d1, d2)
  +oc = rt_ten_oc(D1, D2); +oN = RM.vec_ones(Ntot); +oM = RM.vec_ones(Mtot)
  +hA1 = Vec.qvec_eq_t3(RM.mat_vec(rt_ten_A(D1, D2), oN), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, oN))), RM.mat_vec(Q, oM), oN,
    GTen.orth_conj_act(Mtot, Ntot, P, Q, K12, GTen.tensor_P_shape(n1, n2, d1, d2), GTen.tensor_P_shape(n1, d1, n2, d2), ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, RotData.hA(D1), RotData.hA(D2)), oN, RM.vec_ones_len(Ntot)),
    RM.mat_vec_congr(Q, Q, RM.mat_vec(K12, RM.mat_vec(P, oN)), oM, Mat.mat_eq_refl(Q),
      Vec.qvec_eq_trans(RM.mat_vec(K12, RM.mat_vec(P, oN)), RM.mat_vec(K12, oM), oM, RM.mat_vec_congr(K12, K12, RM.mat_vec(P, oN), oM, Mat.mat_eq_refl(K12), GTen.tensor_P_ones(n1, n2, d1, d2)),
        ZZ.mat_kron_ones(m1, m2, A1, A2, RotData.hA(D1), RotData.hA(D2), RotData.hA1(D1), RotData.hA1(D2)))),
    GTen.tensor_P_ones(n1, d1, n2, d2))
  MkRotData{n12, d12, N.nat_mul_ge1(n1, n2, RotData.hn(D1), RotData.hn(D2)), N.nat_mul_ge1(d1, d2, RotData.hd(D1), RotData.hd(D2)),
    rt_ten_A(D1, D2), GTen.OrthConj.hA(oc), GTen.orth_conj_sym(oc), GTen.orth_conj_inv(oc), hA1}

def rt_qdot_lift_A(+D: RotData, +u: Vec.QVec(), +v: Vec.QVec(), +hu: {RM.vec_len(u) == RotData.n(D) : Nat}, +hv: {RM.vec_len(v) == RotData.n(D) : Nat}) ->
  B.Q.eq(Vec.qdot(RM.vec_lift(RotData.d(D), u), RM.mat_vec(RotData.A(D), RM.vec_lift(RotData.d(D), v))), B.Q.mul(N.q_of_nat(RotData.d(D)), Vec.qdot(u, RM.mat_vec(RotData.W(D), v)))):
  +n = RotData.n(D); +d = RotData.d(D); +A = RotData.A(D); +Av = RM.mat_vec(A, RM.vec_lift(d, v))
  B.Q.eq_trans(Vec.qdot(RM.vec_lift(d, u), Av), B.Q.mul(N.q_of_nat(d), Vec.qdot(u, RM.vec_avg(n, d, Av))), B.Q.mul(N.q_of_nat(d), Vec.qdot(u, RM.mat_vec(RotData.W(D), v))),
    RM.qdot_lift_eq_d_qdot_avg(n, d, u, Av, RotData.hd(D), hu, RM.mat_vec_len(N.nat_mul(n, d), N.nat_mul(n, d), A, RM.vec_lift(d, v), RotData.hA(D))),
    B.Q.mul_congr_r(N.q_of_nat(d), Vec.qdot(u, RM.vec_avg(n, d, Av)), Vec.qdot(u, RM.mat_vec(RotData.W(D), v)),
      Vec.qdot_congr(u, u, RM.vec_avg(n, d, Av), RM.mat_vec(RotData.W(D), v), Vec.qvec_eq_refl(u), Vec.qvec_eq_sym(RM.mat_vec(RotData.W(D), v), RM.vec_avg(n, d, Av), RotData.W_def(D, v, hv)))))

def rt_ten_LHS(+D1: RotData, +D2: RotData) -> Vec.QMat(): ZZ.mat_scale(N.q_of_nat(N.nat_mul(RotData.d(D1), RotData.d(D2))), ZZ.mat_kron(RotData.W(D1), RotData.W(D2)))
def rt_ten_RHS(+D1: RotData, +D2: RotData) -> Vec.QMat():
  +n12 = N.nat_mul(RotData.n(D1), RotData.n(D2)); +L = GTen.mat_lift(n12, N.nat_mul(RotData.d(D1), RotData.d(D2)))
  Mat.mat_mul(n12, Mat.mat_transpose(n12, L), Mat.mat_mul(n12, rt_ten_A(D1, D2), L))
def rt_ten_LHS_sh(+D1: RotData, +D2: RotData) -> Mat.mat_shape(N.nat_mul(RotData.n(D1), RotData.n(D2)), N.nat_mul(RotData.n(D1), RotData.n(D2)), rt_ten_LHS(D1, D2)):
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(RotData.d(D1), RotData.d(D2))
  +Wt = ZZ.mat_kron(RotData.W(D1), RotData.W(D2)); +hWt = ZZ.mat_kron_shape(n1, n1, n2, n2, RotData.W(D1), RotData.W(D2), RotData.hW(D1), RotData.hW(D2))
  B.AndIntro{Equal.trans(Nat, Vec.list_len(Vec.QVec(), rt_ten_LHS(D1, D2)), Vec.list_len(Vec.QVec(), Wt), n12, ZZ.mat_scale_len(N.q_of_nat(d12), Wt), ZZ.shape_rows(n12, n12, Wt, hWt)),
    ZZ.mat_scale_all_len(n12, N.q_of_nat(d12), Wt, ZZ.shape_all(n12, n12, Wt, hWt))}
def rt_ten_RHS_sh(+D1: RotData, +D2: RotData) -> Mat.mat_shape(N.nat_mul(RotData.n(D1), RotData.n(D2)), N.nat_mul(RotData.n(D1), RotData.n(D2)), rt_ten_RHS(D1, D2)):
  +n12 = N.nat_mul(RotData.n(D1), RotData.n(D2)); +d12 = N.nat_mul(RotData.d(D1), RotData.d(D2)); +Ntot = N.nat_mul(n12, d12); +L = GTen.mat_lift(n12, d12); +hL = GTen.mat_lift_shape(n12, d12)
  Mat.mat_shape_mul(n12, Ntot, n12, Mat.mat_transpose(n12, L), Mat.mat_mul(n12, rt_ten_A(D1, D2), L), Mat.mat_shape_transpose(Ntot, n12, L, hL),
    Mat.mat_shape_mul(Ntot, Ntot, n12, rt_ten_A(D1, D2), L, GTen.OrthConj.hA(rt_ten_oc(D1, D2)), hL))

type TenQEnv is Data:
  MkTenQEnv{D1: RotData, D2: RotData, u2: Vec.QVec(), v2: Vec.QVec(), hu2: {RM.vec_len(u2) == RotData.n(D1) : Nat}, hv2: {RM.vec_len(v2) == RotData.n(D2) : Nat}}
def TenQEnv.n1(+e: TenQEnv) -> Nat: MkTenQEnv{D1, _, _, _, _, _} = e; RotData.n(D1)
def TenQEnv.n2(+e: TenQEnv) -> Nat: MkTenQEnv{_, D2, _, _, _, _} = e; RotData.n(D2)
def TenQEnv.L(+e: TenQEnv) -> Vec.QVec(): MkTenQEnv{+D1, +D2, +u2, +v2, _, _} = e; RM.mat_vec(rt_ten_LHS(D1, D2), ZZ.vec_kron(u2, v2))
def TenQEnv.R(+e: TenQEnv) -> Vec.QVec(): MkTenQEnv{+D1, +D2, +u2, +v2, _, _} = e; RM.mat_vec(rt_ten_RHS(D1, D2), ZZ.vec_kron(u2, v2))

def rt_ten_qdot_rank1(+e: TenQEnv, +u1: Vec.QVec(), +v1: Vec.QVec(), hu1: {RM.vec_len(u1) == TenQEnv.n1(e) : Nat}, hv1: {RM.vec_len(v1) == TenQEnv.n2(e) : Nat}) ->
  B.Q.eq(Vec.qdot(ZZ.vec_kron(u1, v1), TenQEnv.L(e)), Vec.qdot(ZZ.vec_kron(u1, v1), TenQEnv.R(e))):
  match e hu1 hv1:
    case MkTenQEnv{+D1, +D2, +u2, +v2, +hu2, +hv2} +hu10 +hv10:
      +n1 = RotData.n(D1); +n2 = RotData.n(D2); +d1 = RotData.d(D1); +d2 = RotData.d(D2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2)
      +m1 = N.nat_mul(n1, d1); +m2 = N.nat_mul(n2, d2); +Mtot = N.nat_mul(m1, m2); +Ntot = N.nat_mul(n12, d12)
      +W1 = RotData.W(D1); +W2 = RotData.W(D2); +A1 = RotData.A(D1); +A2 = RotData.A(D2); +hA1 = RotData.hA(D1); +hA2 = RotData.hA(D2)
      +K12 = ZZ.mat_kron(A1, A2); +hK12 = ZZ.mat_kron_shape(m1, m1, m2, m2, A1, A2, hA1, hA2); +P = GTen.tensor_P(n1, n2, d1, d2); +Q = GTen.tensor_Q(n1, n2, d1, d2); +hP = GTen.tensor_P_shape(n1, n2, d1, d2)
      +x1 = ZZ.vec_kron(u1, v1); +x2 = ZZ.vec_kron(u2, v2); +hx1 = ZZ.vec_kron_len_of(n1, n2, u1, v1, hu10, hv10); +hx2 = ZZ.vec_kron_len_of(n1, n2, u2, v2, hu2, hv2)
      +lu1 = RM.vec_lift(d1, u1); +lv1 = RM.vec_lift(d2, v1); +lu2 = RM.vec_lift(d1, u2); +lv2 = RM.vec_lift(d2, v2)
      +d1w1 = Vec.qdot(u1, RM.mat_vec(W1, u2)); +d2w2 = Vec.qdot(v1, RM.mat_vec(W2, v2)); +mid = B.Q.mul(B.Q.mul(N.q_of_nat(d1), d1w1), B.Q.mul(N.q_of_nat(d2), d2w2))
      +hL = B.Q.eq_t3(Vec.qdot(x1, RM.mat_vec(rt_ten_LHS(D1, D2), x2)), B.Q.mul(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))), B.Q.mul(N.q_of_nat(d12), B.Q.mul(d1w1, d2w2)), mid,
        B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(rt_ten_LHS(D1, D2), x2)), Vec.qdot(x1, Vec.qvec_scale(N.q_of_nat(d12), RM.mat_vec(ZZ.mat_kron(W1, W2), x2))), B.Q.mul(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))),
          Vec.qdot_congr(x1, x1, RM.mat_vec(rt_ten_LHS(D1, D2), x2), Vec.qvec_scale(N.q_of_nat(d12), RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), Vec.qvec_eq_refl(x1), GTen.mat_vec_scale_mat(N.q_of_nat(d12), ZZ.mat_kron(W1, W2), x2)), Vec.qdot_scale_r(N.q_of_nat(d12), x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2))),
        B.Q.mul_congr_r(N.q_of_nat(d12), Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), B.Q.mul(d1w1, d2w2),
          B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2)), Vec.qdot(x1, ZZ.vec_kron(RM.mat_vec(W1, u2), RM.mat_vec(W2, v2))), B.Q.mul(d1w1, d2w2),
            Vec.qdot_congr(x1, x1, RM.mat_vec(ZZ.mat_kron(W1, W2), x2), ZZ.vec_kron(RM.mat_vec(W1, u2), RM.mat_vec(W2, v2)), Vec.qvec_eq_refl(x1), ZZ.mat_vec_kron(n1, n2, W1, W2, u2, v2, ZZ.shape_all(n1, n1, W1, RotData.hW(D1)), ZZ.shape_all(n2, n2, W2, RotData.hW(D2)), hu2, hv2)),
            ZZ.qdot_vec_kron(u1, RM.mat_vec(W1, u2), v1, RM.mat_vec(W2, v2), Equal.trans(Nat, RM.vec_len(u1), n1, RM.vec_len(RM.mat_vec(W1, u2)), hu10, Equal.sym(Nat, RM.vec_len(RM.mat_vec(W1, u2)), n1, RM.mat_vec_len(n1, n1, W1, u2, RotData.hW(D1)))), Equal.trans(Nat, RM.vec_len(v1), n2, RM.vec_len(RM.mat_vec(W2, v2)), hv10, Equal.sym(Nat, RM.vec_len(RM.mat_vec(W2, v2)), n2, RM.mat_vec_len(n2, n2, W2, v2, RotData.hW(D2))))))),
        R.Ring.q_eq_ideal({Con{N.q_of_nat(d12), Con{N.q_of_nat(d1), Con{N.q_of_nat(d2), Con{d1w1, Con{d2w2, Nil{}}}}}} : R.QEnv()}, R.QMul{R.QV{0}, R.QMul{R.QV{3}, R.QV{4}}}, R.QMul{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{2}, R.QV{4}}}, Con{R.EqHyp{R.QMul{R.QV{3}, R.QV{4}}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, N.q_of_nat_mul(d1, d2)}, Nil{}}, {==}))
      +hR1 = B.Q.eq_t3(Vec.qdot(x1, RM.mat_vec(rt_ten_RHS(D1, D2), x2)), Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(rt_ten_A(D1, D2), RM.vec_lift(d12, x2))),
        Vec.qdot(RM.mat_vec(P, RM.vec_lift(d12, x1)), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))), Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))),
        GTen.qdot_LAL(n12, d12, rt_ten_A(D1, D2), GTen.OrthConj.hA(rt_ten_oc(D1, D2)), x1, x2, hx1, hx2),
        B.Q.eq_trans(Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(rt_ten_A(D1, D2), RM.vec_lift(d12, x2))), Vec.qdot(RM.vec_lift(d12, x1), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))))), Vec.qdot(RM.mat_vec(P, RM.vec_lift(d12, x1)), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))),
          Vec.qdot_congr(RM.vec_lift(d12, x1), RM.vec_lift(d12, x1), RM.mat_vec(rt_ten_A(D1, D2), RM.vec_lift(d12, x2)), RM.mat_vec(Q, RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2)))), Vec.qvec_eq_refl(RM.vec_lift(d12, x1)), GTen.orth_conj_act(Mtot, Ntot, P, Q, K12, hP, GTen.tensor_P_shape(n1, d1, n2, d2), hK12, RM.vec_lift(d12, x2), RM.vec_lift_len_of(n12, d12, x2, hx2))),
          GTen.orth_conj_adj_Q(Mtot, Ntot, P, Q, hP, GTen.tensor_P_transpose(n1, n2, d1, d2), RM.vec_lift(d12, x1), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))), RM.vec_lift_len_of(n12, d12, x1, hx1), RM.mat_vec_len(Mtot, Mtot, K12, RM.mat_vec(P, RM.vec_lift(d12, x2)), hK12))),
        Vec.qdot_congr(RM.mat_vec(P, RM.vec_lift(d12, x1)), ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, RM.mat_vec(P, RM.vec_lift(d12, x2))), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2)),
          GTen.tensor_P_lift_kron(n1, n2, d1, d2, u1, v1, hu10, hv10), RM.mat_vec_congr(K12, K12, RM.mat_vec(P, RM.vec_lift(d12, x2)), ZZ.vec_kron(lu2, lv2), Mat.mat_eq_refl(K12), GTen.tensor_P_lift_kron(n1, n2, d1, d2, u2, v2, hu2, hv2))))
      +hR2 = B.Q.eq_t3(Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))), Vec.qdot(ZZ.vec_kron(lu1, lv1), ZZ.vec_kron(RM.mat_vec(A1, lu2), RM.mat_vec(A2, lv2))), B.Q.mul(Vec.qdot(lu1, RM.mat_vec(A1, lu2)), Vec.qdot(lv1, RM.mat_vec(A2, lv2))), mid,
        Vec.qdot_congr(ZZ.vec_kron(lu1, lv1), ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2)), ZZ.vec_kron(RM.mat_vec(A1, lu2), RM.mat_vec(A2, lv2)), Vec.qvec_eq_refl(ZZ.vec_kron(lu1, lv1)), ZZ.mat_vec_kron(m1, m2, A1, A2, lu2, lv2, ZZ.shape_all(m1, m1, A1, hA1), ZZ.shape_all(m2, m2, A2, hA2), RM.vec_lift_len_of(n1, d1, u2, hu2), RM.vec_lift_len_of(n2, d2, v2, hv2))),
        ZZ.qdot_vec_kron(lu1, RM.mat_vec(A1, lu2), lv1, RM.mat_vec(A2, lv2), Equal.trans(Nat, RM.vec_len(lu1), m1, RM.vec_len(RM.mat_vec(A1, lu2)), RM.vec_lift_len_of(n1, d1, u1, hu10), Equal.sym(Nat, RM.vec_len(RM.mat_vec(A1, lu2)), m1, RM.mat_vec_len(m1, m1, A1, lu2, hA1))), Equal.trans(Nat, RM.vec_len(lv1), m2, RM.vec_len(RM.mat_vec(A2, lv2)), RM.vec_lift_len_of(n2, d2, v1, hv10), Equal.sym(Nat, RM.vec_len(RM.mat_vec(A2, lv2)), m2, RM.mat_vec_len(m2, m2, A2, lv2, hA2)))),
        B.Q.mul_congr(Vec.qdot(lu1, RM.mat_vec(A1, lu2)), B.Q.mul(N.q_of_nat(d1), d1w1), Vec.qdot(lv1, RM.mat_vec(A2, lv2)), B.Q.mul(N.q_of_nat(d2), d2w2), rt_qdot_lift_A(D1, u1, u2, hu10, hu2), rt_qdot_lift_A(D2, v1, v2, hv10, hv2)))
      B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(rt_ten_LHS(D1, D2), x2)), mid, Vec.qdot(x1, RM.mat_vec(rt_ten_RHS(D1, D2), x2)), hL,
        B.Q.eq_sym(Vec.qdot(x1, RM.mat_vec(rt_ten_RHS(D1, D2), x2)), mid, B.Q.eq_trans(Vec.qdot(x1, RM.mat_vec(rt_ten_RHS(D1, D2), x2)), Vec.qdot(ZZ.vec_kron(lu1, lv1), RM.mat_vec(K12, ZZ.vec_kron(lu2, lv2))), mid, hR1, hR2)))

def TenQEnv.one(+e: TenQEnv) -> Nat: 1n
def TenQEnv.Lrow(+e: TenQEnv) -> Vec.QMat(): Con{TenQEnv.L(e), Nil{}}
def TenQEnv.Rrow(+e: TenQEnv) -> Vec.QMat(): Con{TenQEnv.R(e), Nil{}}
def TenQEnv.act(+e: TenQEnv, +u: Vec.QVec(), +v: Vec.QVec(), hu: {RM.vec_len(u) == TenQEnv.n1(e) : Nat}, hv: {RM.vec_len(v) == TenQEnv.n2(e) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(TenQEnv.Lrow(e), ZZ.vec_kron(u, v)), RM.mat_vec(TenQEnv.Rrow(e), ZZ.vec_kron(u, v))):
  B.AndIntro{B.Q.eq_t3(Vec.qdot(TenQEnv.L(e), ZZ.vec_kron(u, v)), Vec.qdot(ZZ.vec_kron(u, v), TenQEnv.L(e)), Vec.qdot(ZZ.vec_kron(u, v), TenQEnv.R(e)), Vec.qdot(TenQEnv.R(e), ZZ.vec_kron(u, v)),
    Vec.qdot_comm(TenQEnv.L(e), ZZ.vec_kron(u, v)), rt_ten_qdot_rank1(e, u, v, hu, hv), Vec.qdot_comm(ZZ.vec_kron(u, v), TenQEnv.R(e))), Unit{}}

def rt_ten_walk_mat_eq(+D1: RotData, +D2: RotData) -> Mat.mat_eq(rt_ten_LHS(D1, D2), rt_ten_RHS(D1, D2)):
  GTen.mat_eq_of_kron_vec(~Vec.DPair<RotData, RotData>,
    ~(+p => N.nat_mul(RotData.n(Vec.DPair.fst(RotData, RotData, p)), RotData.n(Vec.DPair.snd(RotData, RotData, p)))),
    ~(+p => RotData.n(Vec.DPair.fst(RotData, RotData, p))), ~(+p => RotData.n(Vec.DPair.snd(RotData, RotData, p))),
    ~(+p => rt_ten_LHS(Vec.DPair.fst(RotData, RotData, p), Vec.DPair.snd(RotData, RotData, p))),
    ~(+p => rt_ten_RHS(Vec.DPair.fst(RotData, RotData, p), Vec.DPair.snd(RotData, RotData, p))),
    ~(+p => +u2 => +v2 => hu2 => hv2 =>
      +a = Vec.DPair.fst(RotData, RotData, p); +b = Vec.DPair.snd(RotData, RotData, p); +n12 = N.nat_mul(RotData.n(a), RotData.n(b)); +x2 = ZZ.vec_kron(u2, v2)
      +e = {MkTenQEnv{a, b, u2, v2, hu2, hv2} : TenQEnv}
      B.PAnd.fst(&2, &2, Vec.qvec_eq(TenQEnv.L(e), TenQEnv.R(e)), Unit,
        GTen.mat_eq_of_kron_vec(~TenQEnv, ~TenQEnv.one, ~TenQEnv.n1, ~TenQEnv.n2, ~TenQEnv.Lrow, ~TenQEnv.Rrow, ~TenQEnv.act, e,
          B.AndIntro{{==}, B.AndIntro{RM.mat_vec_len(n12, n12, rt_ten_LHS(a, b), x2, rt_ten_LHS_sh(a, b)), Unit{}}},
          B.AndIntro{{==}, B.AndIntro{RM.mat_vec_len(n12, n12, rt_ten_RHS(a, b), x2, rt_ten_RHS_sh(a, b)), Unit{}}}))),
    Vec.MkDPair{D1, D2}, rt_ten_LHS_sh(D1, D2), rt_ten_RHS_sh(D1, D2))

def rt_ten_walk_vec(+D1: RotData, +D2: RotData, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(RotData.n(D1), RotData.n(D2)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(RotData.W(rt_tensor_data(D1, D2)), f), RM.mat_vec(ZZ.mat_kron(RotData.W(D1), RotData.W(D2)), f)):
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +d1 = RotData.d(D1); +d2 = RotData.d(D2); +n12 = N.nat_mul(n1, n2); +d12 = N.nat_mul(d1, d2); +Ntot = N.nat_mul(n12, d12)
  +hd12 = N.nat_mul_ge1(d1, d2, RotData.hd(D1), RotData.hd(D2)); +qd = N.q_of_nat(d12); +Wt = ZZ.mat_kron(RotData.W(D1), RotData.W(D2))
  +At = rt_ten_A(D1, D2); +hAt = GTen.OrthConj.hA(rt_ten_oc(D1, D2)); +u = RM.mat_vec(Wt, f); +v = RM.vec_avg(n12, d12, RM.mat_vec(At, RM.vec_lift(d12, f)))
  +hu = RM.mat_vec_len(n12, n12, Wt, f, ZZ.mat_kron_shape(n1, n1, n2, n2, RotData.W(D1), RotData.W(D2), RotData.hW(D1), RotData.hW(D2)))
  +hl = Equal.trans(Nat, RM.vec_len(u), n12, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), n12, RM.vec_avg_len(n12, d12, RM.mat_vec(At, RM.vec_lift(d12, f)))))
  +g = Vec.qvec_sub(u, v); +hg = Equal.trans(Nat, RM.vec_len(g), RM.vec_len(u), n12, Vec.qvec_sub_len(u, v, hl), hu)
  +hL = B.Q.eq_trans(B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot(g, Vec.qvec_scale(qd, u)), Vec.qdot(g, RM.mat_vec(rt_ten_LHS(D1, D2), f)),
    B.Q.eq_sym(Vec.qdot(g, Vec.qvec_scale(qd, u)), B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot_scale_r(qd, g, u)),
    Vec.qdot_congr(g, g, Vec.qvec_scale(qd, u), RM.mat_vec(rt_ten_LHS(D1, D2), f), Vec.qvec_eq_refl(g), Vec.qvec_eq_sym(RM.mat_vec(rt_ten_LHS(D1, D2), f), Vec.qvec_scale(qd, u), GTen.mat_vec_scale_mat(qd, Wt, f))))
  +hR = B.Q.eq_trans(Vec.qdot(g, RM.mat_vec(rt_ten_RHS(D1, D2), f)), Vec.qdot(RM.vec_lift(d12, g), RM.mat_vec(At, RM.vec_lift(d12, f))), B.Q.mul(qd, Vec.qdot(g, v)),
    GTen.qdot_LAL(n12, d12, At, hAt, g, f, hg, hf), RM.qdot_lift_eq_d_qdot_avg(n12, d12, g, RM.mat_vec(At, RM.vec_lift(d12, f)), hd12, hg, RM.mat_vec_len(Ntot, Ntot, At, RM.vec_lift(d12, f), hAt)))
  +huv = ZZ.qvec_eq_of_qdot(u, v, hl, RM.q_mul_pos_cancel_eq(qd, Vec.qdot(g, u), Vec.qdot(g, v), N.q_of_nat_pos(d12, hd12),
    B.Q.eq_t3(B.Q.mul(qd, Vec.qdot(g, u)), Vec.qdot(g, RM.mat_vec(rt_ten_LHS(D1, D2), f)), Vec.qdot(g, RM.mat_vec(rt_ten_RHS(D1, D2), f)), B.Q.mul(qd, Vec.qdot(g, v)),
      hL, Vec.qdot_congr(g, g, RM.mat_vec(rt_ten_LHS(D1, D2), f), RM.mat_vec(rt_ten_RHS(D1, D2), f), Vec.qvec_eq_refl(g), RM.mat_vec_congr(rt_ten_LHS(D1, D2), rt_ten_RHS(D1, D2), f, f, rt_ten_walk_mat_eq(D1, D2), Vec.qvec_eq_refl(f))), hR)))
  Vec.qvec_eq_trans(RM.mat_vec(GSq.walk_mat(n12, d12, At), f), v, u, GSq.mat_vec_walk_mat(n12, d12, At, f, hAt, hf), Vec.qvec_eq_sym(u, v, huv))

def rt_kron_W_id_contraction(+D1: RotData, +n2: Nat, +z: Vec.QVec(), +hz: {RM.vec_len(z) == N.nat_mul(RotData.n(D1), n2) : Nat}) ->
  B.Q.le(RM.norm_sq(RM.mat_vec(ZZ.mat_kron(RotData.W(D1), Mat.mat_id(n2)), z)), RM.norm_sq(z)):
  +n1 = RotData.n(D1); +n12 = N.nat_mul(n1, n2); +n21 = N.nat_mul(n2, n1); +W1 = RotData.W(D1); +hW1 = RotData.hW(D1)
  +M1 = ZZ.mat_kron(W1, Mat.mat_id(n2)); +hM1 = ZZ.mat_kron_shape(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2))
  +B1 = ZZ.zz_B_tilde(n2, W1); +hB1 = ZZ.mat_kron_shape(n2, n2, n1, n1, Mat.mat_id(n2), W1, Mat.mat_shape_id(n2), hW1); +S = GTen.rect_swap(n1, n2); +hS = GTen.rect_swap_shape(n1, n2)
  +hsw = Vec.qvec_eq_t3(RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec(Mat.mat_mul(n12, S, M1), z), RM.mat_vec(Mat.mat_mul(n12, B1, S), z), RM.mat_vec(B1, RM.mat_vec(S, z)),
    Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(n12, S, M1), z), RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec_mul_assoc(n21, n12, n12, S, M1, z, hS, hM1, hz)),
    RM.mat_vec_congr(Mat.mat_mul(n12, S, M1), Mat.mat_mul(n12, B1, S), z, z, GTen.rect_swap_kron_comm(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2)), Vec.qvec_eq_refl(z)),
    RM.mat_vec_mul_assoc(n21, n21, n12, B1, S, z, hB1, hS, hz))
  B.Q.le_rw(RM.norm_sq(RM.mat_vec(B1, RM.mat_vec(S, z))), RM.norm_sq(RM.mat_vec(M1, z)), RM.norm_sq(RM.mat_vec(S, z)), RM.norm_sq(z),
    B.Q.eq_trans(RM.norm_sq(RM.mat_vec(B1, RM.mat_vec(S, z))), RM.norm_sq(RM.mat_vec(S, RM.mat_vec(M1, z))), RM.norm_sq(RM.mat_vec(M1, z)),
      RM.norm_sq_congr(RM.mat_vec(B1, RM.mat_vec(S, z)), RM.mat_vec(S, RM.mat_vec(M1, z)), Vec.qvec_eq_sym(RM.mat_vec(S, RM.mat_vec(M1, z)), RM.mat_vec(B1, RM.mat_vec(S, z)), hsw)),
      GTen.rect_swap_norm_sq(n1, n2, RM.mat_vec(M1, z), RM.mat_vec_len(n12, n12, M1, z, hM1))),
    GTen.rect_swap_norm_sq(n1, n2, z, hz), rt_B_tilde_contraction(D1, n2, RM.mat_vec(S, z), RM.mat_vec_len(n21, n12, S, z, hS)))

def rt_ten_W_factor(+D1: RotData, +D2: RotData, +x: Vec.QVec(), +hx: {RM.vec_len(x) == N.nat_mul(RotData.n(D1), RotData.n(D2)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(ZZ.mat_kron(RotData.W(D1), RotData.W(D2)), x), RM.mat_vec(ZZ.mat_kron(RotData.W(D1), Mat.mat_id(RotData.n(D2))), RM.mat_vec(ZZ.zz_B_tilde(RotData.n(D1), RotData.W(D2)), x))):
  +n1 = RotData.n(D1); +n2 = RotData.n(D2); +n12 = N.nat_mul(n1, n2); +W1 = RotData.W(D1); +W2 = RotData.W(D2); +hW1 = RotData.hW(D1); +hW2 = RotData.hW(D2)
  +M1 = ZZ.mat_kron(W1, Mat.mat_id(n2)); +M2 = ZZ.zz_B_tilde(n1, W2)
  +hM1 = ZZ.mat_kron_shape(n1, n1, n2, n2, W1, Mat.mat_id(n2), hW1, Mat.mat_shape_id(n2)); +hM2 = ZZ.mat_kron_shape(n1, n1, n2, n2, Mat.mat_id(n1), W2, Mat.mat_shape_id(n1), hW2)
  +hfac = GTen.mat_eq_of_kron_vec(~Vec.DPair<RotData, RotData>,
    ~(+p => N.nat_mul(RotData.n(Vec.DPair.fst(RotData, RotData, p)), RotData.n(Vec.DPair.snd(RotData, RotData, p)))),
    ~(+p => RotData.n(Vec.DPair.fst(RotData, RotData, p))), ~(+p => RotData.n(Vec.DPair.snd(RotData, RotData, p))),
    ~(+p => ZZ.mat_kron(RotData.W(Vec.DPair.fst(RotData, RotData, p)), RotData.W(Vec.DPair.snd(RotData, RotData, p)))),
    ~(+p => Mat.mat_mul(N.nat_mul(RotData.n(Vec.DPair.fst(RotData, RotData, p)), RotData.n(Vec.DPair.snd(RotData, RotData, p))),
      ZZ.mat_kron(RotData.W(Vec.DPair.fst(RotData, RotData, p)), Mat.mat_id(RotData.n(Vec.DPair.snd(RotData, RotData, p)))),
      ZZ.zz_B_tilde(RotData.n(Vec.DPair.fst(RotData, RotData, p)), RotData.W(Vec.DPair.snd(RotData, RotData, p))))),
    ~(+p => +u => +v => hu => hv =>
      +hu0 = hu; +hv0 = hv
      +a0 = Vec.DPair.fst(RotData, RotData, p); +b0 = Vec.DPair.snd(RotData, RotData, p); +a = RotData.n(a0); +b = RotData.n(b0); +ab = N.nat_mul(a, b)
      +A = RotData.W(a0); +Bm = RotData.W(b0); +hA = RotData.hW(a0); +hB = RotData.hW(b0); +P1 = ZZ.mat_kron(A, Mat.mat_id(b)); +P2 = ZZ.zz_B_tilde(a, Bm); +uv = ZZ.vec_kron(u, v)
      +hP1 = ZZ.mat_kron_shape(a, a, b, b, A, Mat.mat_id(b), hA, Mat.mat_shape_id(b)); +hP2 = ZZ.mat_kron_shape(a, a, b, b, Mat.mat_id(a), Bm, Mat.mat_shape_id(a), hB)
      +hR = Vec.qvec_eq_t3(RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv), RM.mat_vec(P1, RM.mat_vec(P2, uv)), RM.mat_vec(P1, ZZ.vec_kron(u, RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)),
        RM.mat_vec_mul_assoc(ab, ab, ab, P1, P2, uv, hP1, hP2, ZZ.vec_kron_len_of(a, b, u, v, hu0, hv0)),
        RM.mat_vec_congr(P1, P1, RM.mat_vec(P2, uv), ZZ.vec_kron(u, RM.mat_vec(Bm, v)), Mat.mat_eq_refl(P1),
          Vec.qvec_eq_trans(RM.mat_vec(P2, uv), ZZ.vec_kron(RM.mat_vec(Mat.mat_id(a), u), RM.mat_vec(Bm, v)), ZZ.vec_kron(u, RM.mat_vec(Bm, v)),
            ZZ.mat_vec_kron(a, b, Mat.mat_id(a), Bm, u, v, ZZ.shape_all(a, a, Mat.mat_id(a), Mat.mat_shape_id(a)), ZZ.shape_all(b, b, Bm, hB), hu0, hv0),
            ZZ.vec_kron_congr(RM.mat_vec(Mat.mat_id(a), u), u, RM.mat_vec(Bm, v), RM.mat_vec(Bm, v), RM.mat_vec_id(a, u, hu0), Vec.qvec_eq_refl(RM.mat_vec(Bm, v))))),
        Vec.qvec_eq_trans(RM.mat_vec(P1, ZZ.vec_kron(u, RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(b), RM.mat_vec(Bm, v))), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)),
          ZZ.mat_vec_kron(a, b, A, Mat.mat_id(b), u, RM.mat_vec(Bm, v), ZZ.shape_all(a, a, A, hA), ZZ.shape_all(b, b, Mat.mat_id(b), Mat.mat_shape_id(b)), hu0, RM.mat_vec_len(b, b, Bm, v, hB)),
          ZZ.vec_kron_congr(RM.mat_vec(A, u), RM.mat_vec(A, u), RM.mat_vec(Mat.mat_id(b), RM.mat_vec(Bm, v)), RM.mat_vec(Bm, v), Vec.qvec_eq_refl(RM.mat_vec(A, u)), RM.mat_vec_id(b, RM.mat_vec(Bm, v), RM.mat_vec_len(b, b, Bm, v, hB)))))
      Vec.qvec_eq_trans(RM.mat_vec(ZZ.mat_kron(A, Bm), uv), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)), RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv),
        ZZ.mat_vec_kron(a, b, A, Bm, u, v, ZZ.shape_all(a, a, A, hA), ZZ.shape_all(b, b, Bm, hB), hu0, hv0), Vec.qvec_eq_sym(RM.mat_vec(Mat.mat_mul(ab, P1, P2), uv), ZZ.vec_kron(RM.mat_vec(A, u), RM.mat_vec(Bm, v)), hR))),
    Vec.MkDPair{D1, D2}, ZZ.mat_kron_shape(n1, n1, n2, n2, W1, W2, hW1, hW2), Mat.mat_shape_mul(n12, n12, n12, M1, M2, hM1, hM2))
  Vec.qvec_eq_trans(RM.mat_vec(ZZ.mat_kron(W1, W2), x), RM.mat_vec(Mat.mat_mul(n12, M1, M2), x), RM.mat_vec(M1, RM.mat_vec(M2, x)),
    RM.mat_vec_congr(ZZ.mat_kron(W1, W2), Mat.mat_mul(n12, M1, M2), x, x, hfac, Vec.qvec_eq_refl(x)), RM.mat_vec_mul_assoc(n12, n12, n12, M1, M2, x, hM1, hM2, hx))

def rt_tensor_spectral_bound(~Env: Data, ~mkD: @+e: Env -> RotData, ~mkS: @+e: Env -> B.Q,
  ~mkH: @+e: Env -> RM.HasSpectralBound(RotData.n(mkD(e)), RotData.W(mkD(e)), mkS(e)), +e: Env) ->
  RM.HasSpectralBound(RotData.n(rt_tensor_data(mkD(e), mkD(e))), RotData.W(rt_tensor_data(mkD(e), mkD(e))), mkS(e)):
  +f => +hf => horth =>
    +D = mkD(e); +s = mkS(e); +n = RotData.n(D); +hn = RotData.hn(D); +nn = N.nat_mul(n, n); +qn = N.q_of_nat(n)
    +W = RotData.W(D); +hW = RotData.hW(D); +Wt = ZZ.mat_kron(W, W)
    +M1 = ZZ.mat_kron(W, Mat.mat_id(n)); +M2 = ZZ.zz_B_tilde(n, W)
    +hM1 = ZZ.mat_kron_shape(n, n, n, n, W, Mat.mat_id(n), hW, Mat.mat_shape_id(n)); +hM2 = ZZ.mat_kron_shape(n, n, n, n, Mat.mat_id(n), W, Mat.mat_shape_id(n), hW)
    +hM1s = ZZ.mat_kron_sym(n, n, W, Mat.mat_id(n), hW, Mat.mat_shape_id(n), RotData.W_sym(D), ZZ.mat_transpose_id(n))
    +hM2s = ZZ.mat_kron_sym(n, n, Mat.mat_id(n), W, Mat.mat_shape_id(n), hW, ZZ.mat_transpose_id(n), RotData.W_sym(D))
    +fb = RM.vec_avg(n, n, f); +hfb = RM.vec_avg_len(n, n, f); +fp = RM.cloud_par(n, n, f); +fq = RM.cloud_perp(n, n, f); +hfp = RM.cloud_par_len(n, n, f)
    +hfq = Equal.trans(Nat, RM.vec_len(fq), RM.vec_len(f), nn, Vec.qvec_sub_len(f, fp, Equal.trans(Nat, RM.vec_len(f), nn, RM.vec_len(fp), hf, Equal.sym(Nat, RM.vec_len(fp), nn, hfp))), hf)
    +Wfb = RM.mat_vec(W, fb); +hWfb = RM.mat_vec_len(n, n, W, fb, hW); +u = RM.vec_lift(n, Wfb); +v = RM.mat_vec(M1, RM.mat_vec(M2, fq))
    +hu = RM.vec_lift_len_of(n, n, Wfb, hWfb); +hv = RM.mat_vec_len(nn, nn, M1, RM.mat_vec(M2, fq), hM1)
    +hWt_fp = Vec.qvec_eq_t3(RM.mat_vec(Wt, fp), RM.mat_vec(M1, RM.mat_vec(M2, fp)), RM.mat_vec(M1, fp), u, rt_ten_W_factor(D, D, fp, hfp),
      RM.mat_vec_congr(M1, M1, RM.mat_vec(M2, fp), fp, Mat.mat_eq_refl(M1), ZZ.diag_blocks_lift_fix(n, n, W, hW, RotData.W_ones(D), fb, hfb)), ZZ.mat_vec_kron_id_r_lift(n, n, W, hW, fb, hfb))
    +hWuv = Vec.qvec_eq_t3(RM.mat_vec(Wt, f), RM.mat_vec(Wt, Vec.qvec_add(fp, fq)), Vec.qvec_add(RM.mat_vec(Wt, fp), RM.mat_vec(Wt, fq)), Vec.qvec_add(u, v),
      RM.mat_vec_congr(Wt, Wt, f, Vec.qvec_add(fp, fq), Mat.mat_eq_refl(Wt), RM.cloud_decomp(n, n, f, hf)), RM.mat_vec_add(Wt, fp, fq, Equal.trans(Nat, RM.vec_len(fp), nn, RM.vec_len(fq), hfp, Equal.sym(Nat, RM.vec_len(fq), nn, hfq))),
      Vec.qvec_add_congr(RM.mat_vec(Wt, fp), u, RM.mat_vec(Wt, fq), v, hWt_fp, rt_ten_W_factor(D, D, fq, hfq)))
    +hu_le = B.Q.le_rw(B.Q.mul(RM.norm_sq(Wfb), qn), RM.norm_sq(u), B.Q.mul(B.Q.mul(s, RM.norm_sq(fb)), qn), B.Q.mul(s, RM.norm_sq(fp)),
      B.Q.eq_trans(B.Q.mul(RM.norm_sq(Wfb), qn), B.Q.mul(qn, RM.norm_sq(Wfb)), RM.norm_sq(u), B.Q.mul_comm(RM.norm_sq(Wfb), qn), B.Q.eq_sym(RM.norm_sq(u), B.Q.mul(qn, RM.norm_sq(Wfb)), RM.norm_sq_lift(n, n, Wfb, hn, hWfb))),
      B.Q.eq_trans(B.Q.mul(B.Q.mul(s, RM.norm_sq(fb)), qn), B.Q.mul(s, B.Q.mul(qn, RM.norm_sq(fb))), B.Q.mul(s, RM.norm_sq(fp)),
        R.Ring.q_eq({Con{s, Con{RM.norm_sq(fb), Con{qn, Nil{}}}} : R.QEnv()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{1}}}, {==}),
        B.Q.mul_congr_r(s, B.Q.mul(qn, RM.norm_sq(fb)), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(fp), B.Q.mul(qn, RM.norm_sq(fb)), RM.cloud_par_norm_sq(n, n, f, hn)))),
      B.Q.le_mul_nonneg(RM.norm_sq(Wfb), B.Q.mul(s, RM.norm_sq(fb)), qn, mkH(e)(fb, hfb, RM.cloud_avg_orth_const(n, n, f, hn, hf, horth)), B.Q.le_of_lt(B.Q.zero(), qn, N.q_of_nat_pos(n, hn))))
    +hv_le = B.Q.le_trans(RM.norm_sq(v), RM.norm_sq(RM.mat_vec(M2, fq)), B.Q.mul(s, RM.norm_sq(fq)), rt_kron_W_id_contraction(D, n, RM.mat_vec(M2, fq), RM.mat_vec_len(nn, nn, M2, fq, hM2)), rt_B_tilde_perp_bound(~Env, ~mkD, ~mkS, ~mkH, e, n, f, hf))
    +W2fb = RM.mat_vec(W, Wfb); +lW2 = RM.vec_lift(n, W2fb); +hlW2 = RM.vec_lift_len_of(n, n, W2fb, RM.mat_vec_len(n, n, W, Wfb, hW))
    +horth_uv = B.Q.eq_t3(Vec.qdot(u, v), Vec.qdot(lW2, RM.mat_vec(M2, fq)), Vec.qdot(lW2, fq), B.Q.zero(),
      B.Q.eq_trans(Vec.qdot(u, v), Vec.qdot(RM.mat_vec(M1, u), RM.mat_vec(M2, fq)), Vec.qdot(lW2, RM.mat_vec(M2, fq)), ZZ.mat_self_adjoint_of_sym(nn, M1, hM1, hM1s, u, RM.mat_vec(M2, fq), hu, RM.mat_vec_len(nn, nn, M2, fq, hM2)),
        Vec.qdot_congr(RM.mat_vec(M1, u), lW2, RM.mat_vec(M2, fq), RM.mat_vec(M2, fq), ZZ.mat_vec_kron_id_r_lift(n, n, W, hW, Wfb, hWfb), Vec.qvec_eq_refl(RM.mat_vec(M2, fq)))),
      B.Q.eq_trans(Vec.qdot(lW2, RM.mat_vec(M2, fq)), Vec.qdot(RM.mat_vec(M2, lW2), fq), Vec.qdot(lW2, fq), ZZ.mat_self_adjoint_of_sym(nn, M2, hM2, hM2s, lW2, fq, hlW2, hfq),
        Vec.qdot_congr(RM.mat_vec(M2, lW2), lW2, fq, fq, ZZ.diag_blocks_lift_fix(n, n, W, hW, RotData.W_ones(D), W2fb, RM.mat_vec_len(n, n, W, Wfb, hW)), Vec.qvec_eq_refl(fq))),
      GTen.qdot_lift_cloud_perp_zero(n, n, W2fb, f, hn, RM.mat_vec_len(n, n, W, Wfb, hW), hf))
    B.Q.le_rw(B.Q.add(RM.norm_sq(u), RM.norm_sq(v)), RM.norm_sq(RM.mat_vec(RotData.W(rt_tensor_data(D, D)), f)), B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul(s, RM.norm_sq(f)),
      B.Q.eq_sym(RM.norm_sq(RM.mat_vec(RotData.W(rt_tensor_data(D, D)), f)), B.Q.add(RM.norm_sq(u), RM.norm_sq(v)),
        B.Q.eq_t3(RM.norm_sq(RM.mat_vec(RotData.W(rt_tensor_data(D, D)), f)), RM.norm_sq(RM.mat_vec(Wt, f)), RM.norm_sq(Vec.qvec_add(u, v)), B.Q.add(RM.norm_sq(u), RM.norm_sq(v)),
          RM.norm_sq_congr(RM.mat_vec(RotData.W(rt_tensor_data(D, D)), f), RM.mat_vec(Wt, f), rt_ten_walk_vec(D, D, f, hf)), RM.norm_sq_congr(RM.mat_vec(Wt, f), Vec.qvec_add(u, v), hWuv), RM.norm_sq_add_orth(nn, u, v, hu, hv, horth_uv))),
      B.Q.eq_trans(B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq))), B.Q.mul(s, RM.norm_sq(f)),
        B.Q.eq_sym(B.Q.mul(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq))), B.Q.add(B.Q.mul(s, RM.norm_sq(fp)), B.Q.mul(s, RM.norm_sq(fq))), B.Q.mul_add(s, RM.norm_sq(fp), RM.norm_sq(fq))),
        B.Q.mul_congr_r(s, B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq)), RM.norm_sq(f), B.Q.eq_sym(RM.norm_sq(f), B.Q.add(RM.norm_sq(fp), RM.norm_sq(fq)), RM.cloud_pythagoras(n, n, f, hn, hf)))),
      B.Q.le_add_le(RM.norm_sq(u), B.Q.mul(s, RM.norm_sq(fp)), RM.norm_sq(v), B.Q.mul(s, RM.norm_sq(fq)), hu_le, hv_le))

# ----------------------------------------------------------------------------
# 4. Runtime Zig-Zag Product (`rt_zigzag_data` + `rt_zigzag_spectral_bound`)
# ----------------------------------------------------------------------------

def rt_block_apply_PH_lift(+DH: RotData, +n: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == N.nat_mul(n, RotData.n(DH)) : Nat}) ->
  Vec.qvec_eq(ZZ.vec_block_apply(n, N.nat_mul(N.nat_mul(RotData.n(DH), RotData.d(DH)), RotData.d(DH)), ZZ.mat_kron(RotData.A(DH), Mat.mat_id(RotData.d(DH))), RM.vec_lift(N.nat_mul(RotData.d(DH), RotData.d(DH)), f)),
              RM.vec_lift(RotData.d(DH), ZZ.vec_block_apply(n, N.nat_mul(RotData.n(DH), RotData.d(DH)), RotData.A(DH), RM.vec_lift(RotData.d(DH), f)))):
  match n hf:
    case 0n _: Unit{}
    case 1n+n1 +hf1:
      +m = RotData.n(DH); +d = RotData.d(DH); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +AH = RotData.A(DH); +K = ZZ.mat_kron(AH, Mat.mat_id(d))
      +lf = RM.vec_lift(d, f); +hlf = N.nat_eq_t3(RM.vec_len(lf), N.nat_mul(Nat.add(m, N.nat_mul(n1, m)), d), Nat.add(md, N.nat_mul(N.nat_mul(n1, m), d)), Nat.add(md, N.nat_mul(n1, md)),
        RM.vec_lift_len_of(Nat.add(m, N.nat_mul(n1, m)), d, f, hf1), N.nat_mul_add_r(m, N.nat_mul(n1, m), d), Equal.cong(Nat, Nat, s => Nat.add(md, s), N.nat_mul(N.nat_mul(n1, m), d), N.nat_mul(n1, md), N.nat_mul_assoc(n1, m, d)))
      +fr = RM.vec_drop(m, f); +hfr = RM.vec_drop_len(m, N.nat_mul(n1, m), f, hf1); +hdr_l = ZZ.vec_drop_lift(m, N.nat_mul(n1, m), d, f, hf1)
      +htk_ll = Equal.trans(Vec.QVec(), RM.vec_take(mdd, RM.vec_lift(dd, f)), RM.vec_take(mdd, RM.vec_lift(d, lf)), RM.vec_lift(d, RM.vec_take(md, lf)), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_take(mdd, s), RM.vec_lift(dd, f), RM.vec_lift(d, lf), ZZ.vec_lift_mul(d, d, f)), ZZ.vec_take_lift(md, N.nat_mul(n1, md), d, lf, hlf))
      +hdr_ll = Equal.trans(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(dd, f)), RM.vec_drop(mdd, RM.vec_lift(d, lf)), RM.vec_lift(dd, fr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_drop(mdd, s), RM.vec_lift(dd, f), RM.vec_lift(d, lf), ZZ.vec_lift_mul(d, d, f)),
        Equal.trans(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(d, lf)), RM.vec_lift(d, RM.vec_drop(md, lf)), RM.vec_lift(dd, fr), ZZ.vec_drop_lift(md, N.nat_mul(n1, md), d, lf, hlf),
          Equal.trans(Vec.QVec(), RM.vec_lift(d, RM.vec_drop(md, lf)), RM.vec_lift(d, RM.vec_lift(d, fr)), RM.vec_lift(dd, fr), Equal.cong(Vec.QVec(), Vec.QVec(), s => RM.vec_lift(d, s), RM.vec_drop(md, lf), RM.vec_lift(d, fr), hdr_l), Equal.sym(Vec.QVec(), RM.vec_lift(dd, fr), RM.vec_lift(d, RM.vec_lift(d, fr)), ZZ.vec_lift_mul(d, d, fr)))))
      +hh = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.mat_vec(K, t), RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf)))), RM.vec_lift(d, RM.vec_take(md, lf)), RM.vec_take(mdd, RM.vec_lift(dd, f)), Equal.sym(Vec.QVec(), RM.vec_take(mdd, RM.vec_lift(dd, f)), RM.vec_lift(d, RM.vec_take(md, lf)), htk_ll),
        ZZ.mat_vec_kron_id_r_lift(md, d, AH, RotData.hA(DH), RM.vec_take(md, lf), RM.vec_take_len(md, N.nat_mul(n1, md), lf, hlf)))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(ZZ.vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, t))), RM.vec_lift(d, fr), RM.vec_drop(md, lf), Equal.sym(Vec.QVec(), RM.vec_drop(md, lf), RM.vec_lift(d, fr), hdr_l),
        B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(ZZ.vec_block_apply(n1, mdd, K, t), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, RM.vec_lift(d, fr)))), RM.vec_lift(dd, fr), RM.vec_drop(mdd, RM.vec_lift(dd, f)), Equal.sym(Vec.QVec(), RM.vec_drop(mdd, RM.vec_lift(dd, f)), RM.vec_lift(dd, fr), hdr_ll), rt_block_apply_PH_lift(DH, n1, fr, hfr)))
      Vec.qvec_eq_trans(Vec.list_append(B.Q, RM.mat_vec(K, RM.vec_take(mdd, RM.vec_lift(dd, f))), ZZ.vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f)))),
        Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))),
        ZZ.qvec_eq_append(RM.mat_vec(K, RM.vec_take(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), ZZ.vec_block_apply(n1, mdd, K, RM.vec_drop(mdd, RM.vec_lift(dd, f))), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))), hh, ht),
        Vec.qvec_eq_of_eq(Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))),
          Equal.sym(Vec.QVec(), RM.vec_lift(d, Vec.list_append(B.Q, RM.mat_vec(AH, RM.vec_take(md, lf)), ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), Vec.list_append(B.Q, RM.vec_lift(d, RM.mat_vec(AH, RM.vec_take(md, lf))), RM.vec_lift(d, ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf)))), ZZ.vec_lift_append(d, RM.mat_vec(AH, RM.vec_take(md, lf)), ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))))))

def rt_avg_block_apply_H(+DH: RotData, +n: Nat, +f: Vec.QVec(), hf: {RM.vec_len(f) == N.nat_mul(n, RotData.n(DH)) : Nat}) ->
  Vec.qvec_eq(RM.vec_avg(N.nat_mul(n, RotData.n(DH)), RotData.d(DH), ZZ.vec_block_apply(n, N.nat_mul(RotData.n(DH), RotData.d(DH)), RotData.A(DH), RM.vec_lift(RotData.d(DH), f))), ZZ.vec_block_apply(n, RotData.n(DH), RotData.W(DH), f)):
  match n hf:
    case 0n _: Unit{}
    case 1n+n1 +hf1:
      +m = RotData.n(DH); +d = RotData.d(DH); +md = N.nat_mul(m, d); +AH = RotData.A(DH); +WH = RotData.W(DH); +f0 = RM.vec_take(m, f); +fr = RM.vec_drop(m, f); +lf = RM.vec_lift(d, f)
      +v0 = RM.mat_vec(AH, RM.vec_take(md, lf)); +vr = ZZ.vec_block_apply(n1, md, AH, RM.vec_drop(md, lf))
      +hh = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.vec_avg(m, d, RM.mat_vec(AH, t)), RM.mat_vec(WH, f0)), RM.vec_lift(d, f0), RM.vec_take(md, lf), Equal.sym(Vec.QVec(), RM.vec_take(md, lf), RM.vec_lift(d, f0), ZZ.vec_take_lift(m, N.nat_mul(n1, m), d, f, hf1)),
        Vec.qvec_eq_sym(RM.mat_vec(WH, f0), RM.vec_avg(m, d, RM.mat_vec(AH, RM.vec_lift(d, f0))), RotData.W_def(DH, f0, RM.vec_take_len(m, N.nat_mul(n1, m), f, hf1))))
      +ht = B.Eq.subst(Vec.QVec(), t => Vec.qvec_eq(RM.vec_avg(N.nat_mul(n1, m), d, ZZ.vec_block_apply(n1, md, AH, t)), ZZ.vec_block_apply(n1, m, WH, fr)), RM.vec_lift(d, fr), RM.vec_drop(md, lf), Equal.sym(Vec.QVec(), RM.vec_drop(md, lf), RM.vec_lift(d, fr), ZZ.vec_drop_lift(m, N.nat_mul(n1, m), d, f, hf1)),
        rt_avg_block_apply_H(DH, n1, fr, RM.vec_drop_len(m, N.nat_mul(n1, m), f, hf1)))
      Vec.qvec_eq_trans(RM.vec_avg(Nat.add(m, N.nat_mul(n1, m)), d, Vec.list_append(B.Q, v0, vr)), Vec.list_append(B.Q, RM.vec_avg(m, d, v0), RM.vec_avg(N.nat_mul(n1, m), d, vr)), Vec.list_append(B.Q, RM.mat_vec(WH, f0), ZZ.vec_block_apply(n1, m, WH, fr)),
        Vec.qvec_eq_of_eq(RM.vec_avg(Nat.add(m, N.nat_mul(n1, m)), d, Vec.list_append(B.Q, v0, vr)), Vec.list_append(B.Q, RM.vec_avg(m, d, v0), RM.vec_avg(N.nat_mul(n1, m), d, vr)), ZZ.vec_avg_append(m, N.nat_mul(n1, m), d, v0, vr, RM.mat_vec_len(md, md, AH, RM.vec_take(md, lf), RotData.hA(DH)))),
        ZZ.qvec_eq_append(RM.vec_avg(m, d, v0), RM.mat_vec(WH, f0), RM.vec_avg(N.nat_mul(n1, m), d, vr), ZZ.vec_block_apply(n1, m, WH, fr), hh, ht))

def rt_zigzag_data(+DH: RotData, +DG: RotData, +hdim: {RotData.d(DG) == RotData.n(DH) : Nat}) -> RotData:
  +n = RotData.n(DG); +dG = RotData.d(DG); +m = RotData.n(DH); +d = RotData.d(DH); +nm = N.nat_mul(n, m); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +Ntot = N.nat_mul(nm, dd)
  +eG = Equal.cong(Nat, Nat, t => N.nat_mul(n, t), dG, m, hdim); +eass = ZZ.zz_dim_assoc(n, m, d); +AG = RotData.A(DG); +AH = RotData.A(DH); +hAH = RotData.hA(DH)
  +hAG = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, AG), N.nat_mul(n, dG), nm, eG, RotData.hA(DG))
  +hAGs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, AG), AG), N.nat_mul(n, dG), nm, eG, RotData.hAs(DG))
  +hAGi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, AG, AG), Mat.mat_id(t)), N.nat_mul(n, dG), nm, eG, RotData.hAi(DG))
  +hAG1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(AG, RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(n, dG), nm, eG, RotData.hA1(DG))
  +K = ZZ.mat_kron(AH, Mat.mat_id(d)); +hK = ZZ.mat_kron_shape(md, md, d, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d))
  +hKs = ZZ.mat_kron_sym(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RotData.hAs(DH), ZZ.mat_transpose_id(d))
  +hKi = ZZ.mat_kron_inv(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RotData.hAi(DH), RM.mat_mul_id_l(d, d, Mat.mat_id(d), Mat.mat_shape_id(d)))
  +hK1 = ZZ.mat_kron_ones(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RotData.hA1(DH), RM.mat_vec_id(d, RM.vec_ones(d), RM.vec_ones_len(d)))
  +PH = ZZ.zz_P_H(n, d, AH); +QG = ZZ.zz_Q_G(d, AG); +Azz = ZZ.zz_A_hat(n, m, d, AG, AH)
  +hPH = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, PH), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_shape(n, n, mdd, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK))
  +hPHs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, PH), PH), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_sym(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, ZZ.mat_transpose_id(n), hKs))
  +hPHi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, PH, PH), Mat.mat_id(t)), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_inv(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, RM.mat_mul_id_l(n, n, Mat.mat_id(n), Mat.mat_shape_id(n)), hKi))
  +hPH1 = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(PH, RM.vec_ones(t)), RM.vec_ones(t)), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_ones(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, RM.mat_vec_id(n, RM.vec_ones(n), RM.vec_ones_len(n)), hK1))
  +hQG = ZZ.mat_kron_shape(nm, nm, dd, dd, AG, ZZ.mat_swap(d), hAG, ZZ.mat_swap_shape(d))
  +hQGs = ZZ.mat_kron_sym(nm, dd, AG, ZZ.mat_swap(d), hAG, ZZ.mat_swap_shape(d), hAGs, ZZ.mat_swap_sym(d))
  +hQGi = ZZ.mat_kron_inv(nm, dd, AG, ZZ.mat_swap(d), hAG, ZZ.mat_swap_shape(d), hAGi, ZZ.mat_swap_inv(d))
  +hQG1 = ZZ.mat_kron_ones(nm, dd, AG, ZZ.mat_swap(d), hAG, ZZ.mat_swap_shape(d), hAG1, ZZ.mat_swap_ones(d))
  +o = RM.vec_ones(Ntot)
  +hAzz1 = Vec.qvec_eq_t3(RM.mat_vec(Azz, o), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, o))), RM.mat_vec(PH, o), o, ZZ.sandwich_act(Ntot, PH, QG, hPH, hQG, o, RM.vec_ones_len(Ntot)),
    RM.mat_vec_congr(PH, PH, RM.mat_vec(QG, RM.mat_vec(PH, o)), o, Mat.mat_eq_refl(PH), Vec.qvec_eq_trans(RM.mat_vec(QG, RM.mat_vec(PH, o)), RM.mat_vec(QG, o), o, RM.mat_vec_congr(QG, QG, RM.mat_vec(PH, o), o, Mat.mat_eq_refl(QG), hPH1), hQG1)), hPH1)
  MkRotData{nm, dd, N.nat_mul_ge1(n, m, RotData.hn(DG), RotData.hn(DH)), N.nat_mul_ge1(d, d, RotData.hd(DH), RotData.hd(DH)), Azz,
    Mat.mat_shape_mul(Ntot, Ntot, Ntot, PH, Mat.mat_mul(Ntot, QG, PH), hPH, Mat.mat_shape_mul(Ntot, Ntot, Ntot, QG, PH, hQG, hPH)),
    ZZ.sandwich_sym(Ntot, PH, QG, hPH, hQG, hPHs, hQGs), ZZ.sandwich_inv(Ntot, PH, QG, hPH, hQG, hPHi, hQGi), hAzz1}

def rt_zz_walk_vec(+DH: RotData, +DG: RotData, +hdim: {RotData.d(DG) == RotData.n(DH) : Nat}, +f: Vec.QVec(), +hf: {RM.vec_len(f) == N.nat_mul(RotData.n(DG), RotData.n(DH)) : Nat}) ->
  Vec.qvec_eq(RM.mat_vec(RotData.W(rt_zigzag_data(DH, DG, hdim)), f), RM.mat_vec(ZZ.zz_W(RotData.n(DG), RotData.n(DH), RotData.A(DG), RotData.W(DH)), f)):
  +n = RotData.n(DG); +dG = RotData.d(DG); +m = RotData.n(DH); +d = RotData.d(DH); +hd = RotData.hd(DH); +nm = N.nat_mul(n, m); +md = N.nat_mul(m, d); +dd = N.nat_mul(d, d); +mdd = N.nat_mul(md, d); +Ntot = N.nat_mul(nm, dd)
  +eG = Equal.cong(Nat, Nat, t => N.nat_mul(n, t), dG, m, hdim); +eass = ZZ.zz_dim_assoc(n, m, d); +AG = RotData.A(DG); +AH = RotData.A(DH); +hAH = RotData.hA(DH); +WH = RotData.W(DH); +hWH = RotData.hW(DH)
  +hAG = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, AG), N.nat_mul(n, dG), nm, eG, RotData.hA(DG))
  +K = ZZ.mat_kron(AH, Mat.mat_id(d)); +hK = ZZ.mat_kron_shape(md, md, d, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d))
  +hKs = ZZ.mat_kron_sym(md, d, AH, Mat.mat_id(d), hAH, Mat.mat_shape_id(d), RotData.hAs(DH), ZZ.mat_transpose_id(d))
  +PH = ZZ.zz_P_H(n, d, AH); +QG = ZZ.zz_Q_G(d, AG); +Azz = ZZ.zz_A_hat(n, m, d, AG, AH); +Bt = ZZ.zz_B_tilde(n, WH); +Wzz = ZZ.zz_W(n, m, AG, WH)
  +hPH = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, PH), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_shape(n, n, mdd, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK))
  +hPHs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, PH), PH), N.nat_mul(n, mdd), Ntot, eass, ZZ.mat_kron_sym(n, mdd, Mat.mat_id(n), K, Mat.mat_shape_id(n), hK, ZZ.mat_transpose_id(n), hKs))
  +hQG = ZZ.mat_kron_shape(nm, nm, dd, dd, AG, ZZ.mat_swap(d), hAG, ZZ.mat_swap_shape(d))
  +hBt = ZZ.mat_kron_shape(n, n, m, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH)
  +hWzz = Mat.mat_shape_mul(nm, nm, nm, Bt, Mat.mat_mul(nm, AG, Bt), hBt, Mat.mat_shape_mul(nm, nm, nm, AG, Bt, hAG, hBt))
  +hAzz = Mat.mat_shape_mul(Ntot, Ntot, Ntot, PH, Mat.mat_mul(Ntot, QG, PH), hPH, Mat.mat_shape_mul(Ntot, Ntot, Ntot, QG, PH, hQG, hPH))
  +u = RM.mat_vec(Wzz, f); +v = RM.vec_avg(nm, dd, RM.mat_vec(Azz, RM.vec_lift(dd, f))); +hu = RM.mat_vec_len(nm, nm, Wzz, f, hWzz)
  +hl = Equal.trans(Nat, RM.vec_len(u), nm, RM.vec_len(v), hu, Equal.sym(Nat, RM.vec_len(v), nm, RM.vec_avg_len(nm, dd, RM.mat_vec(Azz, RM.vec_lift(dd, f)))))
  +g = Vec.qvec_sub(u, v); +hg = Equal.trans(Nat, RM.vec_len(g), RM.vec_len(u), nm, Vec.qvec_sub_len(u, v, hl), hu)
  +yf = ZZ.vec_block_apply(n, md, AH, RM.vec_lift(d, f)); +yg = ZZ.vec_block_apply(n, md, AH, RM.vec_lift(d, g))
  +hyf = Equal.trans(Nat, RM.vec_len(yf), N.nat_mul(n, md), N.nat_mul(nm, d), ZZ.vec_block_apply_len(n, md, md, AH, hAH, RM.vec_lift(d, f)), Equal.sym(Nat, N.nat_mul(nm, d), N.nat_mul(n, md), N.nat_mul_assoc(n, m, d)))
  +hyg = Equal.trans(Nat, RM.vec_len(yg), N.nat_mul(n, md), N.nat_mul(nm, d), ZZ.vec_block_apply_len(n, md, md, AH, hAH, RM.vec_lift(d, g)), Equal.sym(Nat, N.nat_mul(nm, d), N.nat_mul(n, md), N.nat_mul_assoc(n, m, d)))
  +hPHf = Vec.qvec_eq_trans(RM.mat_vec(PH, RM.vec_lift(dd, f)), ZZ.vec_block_apply(n, mdd, K, RM.vec_lift(dd, f)), RM.vec_lift(d, yf),
    ZZ.mat_vec_diag_blocks(n, mdd, mdd, K, hK, RM.vec_lift(dd, f), Equal.trans(Nat, RM.vec_len(RM.vec_lift(dd, f)), Ntot, N.nat_mul(n, mdd), RM.vec_lift_len_of(nm, dd, f, hf), Equal.sym(Nat, N.nat_mul(n, mdd), Ntot, eass))), rt_block_apply_PH_lift(DH, n, f, hf))
  +hPHg = Vec.qvec_eq_trans(RM.mat_vec(PH, RM.vec_lift(dd, g)), ZZ.vec_block_apply(n, mdd, K, RM.vec_lift(dd, g)), RM.vec_lift(d, yg),
    ZZ.mat_vec_diag_blocks(n, mdd, mdd, K, hK, RM.vec_lift(dd, g), Equal.trans(Nat, RM.vec_len(RM.vec_lift(dd, g)), Ntot, N.nat_mul(n, mdd), RM.vec_lift_len_of(nm, dd, g, hg), Equal.sym(Nat, N.nat_mul(n, mdd), Ntot, eass))), rt_block_apply_PH_lift(DH, n, g, hg))
  +havg_f = Vec.qvec_eq_trans(RM.vec_avg(nm, d, yf), ZZ.vec_block_apply(n, m, WH, f), RM.mat_vec(Bt, f), rt_avg_block_apply_H(DH, n, f, hf), Vec.qvec_eq_sym(RM.mat_vec(Bt, f), ZZ.vec_block_apply(n, m, WH, f), ZZ.mat_vec_diag_blocks(n, m, m, WH, hWH, f, hf)))
  +havg_g = Vec.qvec_eq_trans(RM.vec_avg(nm, d, yg), ZZ.vec_block_apply(n, m, WH, g), RM.mat_vec(Bt, g), rt_avg_block_apply_H(DH, n, g, hg), Vec.qvec_eq_sym(RM.mat_vec(Bt, g), ZZ.vec_block_apply(n, m, WH, g), ZZ.mat_vec_diag_blocks(n, m, m, WH, hWH, g, hg)))
  +hL = B.Q.mul_congr_r(N.q_of_nat(dd), Vec.qdot(g, u), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))),
    B.Q.eq_trans(Vec.qdot(g, u), Vec.qdot(g, RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f)))), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))),
      Vec.qdot_congr(g, g, u, RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f))), Vec.qvec_eq_refl(g), ZZ.sandwich_act(nm, Bt, AG, hBt, hAG, f, hf)),
      ZZ.mat_self_adjoint_of_sym(nm, Bt, hBt, ZZ.mat_kron_sym(n, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH, ZZ.mat_transpose_id(n), RotData.W_sym(DH)), g, RM.mat_vec(AG, RM.mat_vec(Bt, f)), hg, RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, f), hAG))))
  +hM = B.Q.eq_trans(B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f)))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))),
    B.Q.mul_congr_r(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f))), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf))),
      Vec.qdot_congr(RM.mat_vec(Bt, g), RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.mat_vec(Bt, f)), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)), Vec.qvec_eq_sym(RM.vec_avg(nm, d, yg), RM.mat_vec(Bt, g), havg_g),
        RM.mat_vec_congr(AG, AG, RM.mat_vec(Bt, f), RM.vec_avg(nm, d, yf), Mat.mat_eq_refl(AG), Vec.qvec_eq_sym(RM.vec_avg(nm, d, yf), RM.mat_vec(Bt, f), havg_f)))),
    B.Q.eq_sym(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.vec_avg(nm, d, yg), RM.mat_vec(AG, RM.vec_avg(nm, d, yf)))), ZZ.qdot_lift_kron_swap(nm, d, hd, AG, hAG, yg, yf, hyg, hyf)))
  +hR = B.Q.eq_t3(Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))),
    Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(Azz, RM.vec_lift(dd, f))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, v)),
    Vec.qdot_congr(RM.vec_lift(d, yg), RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.vec_lift(d, yf)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))),
      Vec.qvec_eq_sym(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.vec_lift(d, yg), hPHg), RM.mat_vec_congr(QG, QG, RM.vec_lift(d, yf), RM.mat_vec(PH, RM.vec_lift(dd, f)), Mat.mat_eq_refl(QG), Vec.qvec_eq_sym(RM.mat_vec(PH, RM.vec_lift(dd, f)), RM.vec_lift(d, yf), hPHf))),
    B.Q.eq_trans(Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))))), Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(Azz, RM.vec_lift(dd, f))),
      B.Q.eq_sym(Vec.qdot(RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))))), Vec.qdot(RM.mat_vec(PH, RM.vec_lift(dd, g)), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))),
        ZZ.mat_self_adjoint_of_sym(Ntot, PH, hPH, hPHs, RM.vec_lift(dd, g), RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f))), RM.vec_lift_len_of(nm, dd, g, hg), RM.mat_vec_len(Ntot, Ntot, QG, RM.mat_vec(PH, RM.vec_lift(dd, f)), hQG))),
      Vec.qdot_congr(RM.vec_lift(dd, g), RM.vec_lift(dd, g), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), RM.mat_vec(Azz, RM.vec_lift(dd, f)), Vec.qvec_eq_refl(RM.vec_lift(dd, g)),
        Vec.qvec_eq_sym(RM.mat_vec(Azz, RM.vec_lift(dd, f)), RM.mat_vec(PH, RM.mat_vec(QG, RM.mat_vec(PH, RM.vec_lift(dd, f)))), ZZ.sandwich_act(Ntot, PH, QG, hPH, hQG, RM.vec_lift(dd, f), RM.vec_lift_len_of(nm, dd, f, hf))))),
    RM.qdot_lift_eq_d_qdot_avg(nm, dd, g, RM.mat_vec(Azz, RM.vec_lift(dd, f)), N.nat_mul_ge1(d, d, hd, hd), hg, RM.mat_vec_len(Ntot, Ntot, Azz, RM.vec_lift(dd, f), hAzz)))
  +huv = ZZ.qvec_eq_of_qdot(u, v, hl, RM.q_mul_pos_cancel_eq(N.q_of_nat(dd), Vec.qdot(g, u), Vec.qdot(g, v), N.q_of_nat_pos(dd, N.nat_mul_ge1(d, d, hd, hd)),
    B.Q.eq_t3(B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, u)), B.Q.mul(N.q_of_nat(dd), Vec.qdot(RM.mat_vec(Bt, g), RM.mat_vec(AG, RM.mat_vec(Bt, f)))), Vec.qdot(RM.vec_lift(d, yg), RM.mat_vec(QG, RM.vec_lift(d, yf))), B.Q.mul(N.q_of_nat(dd), Vec.qdot(g, v)), hL, hM, hR)))
  Vec.qvec_eq_trans(RM.mat_vec(GSq.walk_mat(nm, dd, Azz), f), v, u, GSq.mat_vec_walk_mat(nm, dd, Azz, f, hAzz, hf), Vec.qvec_eq_sym(u, v, huv))

def rt_zigzag_spectral_bound(~Env: Data, ~mkDH: @+e: Env -> RotData, ~mkSH: @+e: Env -> B.Q,
  ~mkHH: @+e: Env -> RM.HasSpectralBound(RotData.n(mkDH(e)), RotData.W(mkDH(e)), mkSH(e)),
  +e: Env, +DG: RotData, +hdim: {RotData.d(DG) == RotData.n(mkDH(e)) : Nat},
  +sG: B.Q, +hsG: B.Q.nonneg(sG), +hsH: B.Q.nonneg(mkSH(e)), hG: RM.HasSpectralBound(RotData.n(DG), RotData.W(DG), sG)) ->
  RM.HasSpectralBound(RotData.n(rt_zigzag_data(mkDH(e), DG, hdim)), RotData.W(rt_zigzag_data(mkDH(e), DG, hdim)), B.Q.mul(B.Q.two(), B.Q.add(sG, mkSH(e)))):
  +f => +hf => horth =>
    +DH = mkDH(e); +sH = mkSH(e); +n = RotData.n(DG); +dG = RotData.d(DG); +m = RotData.n(DH); +hm = RotData.hn(DH); +nm = N.nat_mul(n, m)
    +AG = RotData.A(DG); +WG = RotData.W(DG); +WH = RotData.W(DH); +hWH = RotData.hW(DH); +eG = Equal.cong(Nat, Nat, t => N.nat_mul(n, t), dG, m, hdim)
    +hAG = B.Eq.subst(Nat, t => Mat.mat_shape(t, t, AG), N.nat_mul(n, dG), nm, eG, RotData.hA(DG))
    +hAGs = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_transpose(t, AG), AG), N.nat_mul(n, dG), nm, eG, RotData.hAs(DG))
    +hAGi = B.Eq.subst(Nat, t => Mat.mat_eq(Mat.mat_mul(t, AG, AG), Mat.mat_id(t)), N.nat_mul(n, dG), nm, eG, RotData.hAi(DG))
    +Bt = ZZ.zz_B_tilde(n, WH); +hBt = ZZ.mat_kron_shape(n, n, m, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH)
    +hBts = ZZ.mat_kron_sym(n, m, Mat.mat_id(n), WH, Mat.mat_shape_id(n), hWH, ZZ.mat_transpose_id(n), RotData.W_sym(DH))
    +Wzz = ZZ.zz_W(n, m, AG, WH); +f_bar = RM.vec_avg(n, m, f); +hf_bar = RM.vec_avg_len(n, m, f)
    +fp = RM.cloud_par(n, m, f); +fq = RM.cloud_perp(n, m, f); +hfp = RM.cloud_par_len(n, m, f)
    +hfq = Equal.trans(Nat, RM.vec_len(fq), RM.vec_len(f), nm, Vec.qvec_sub_len(f, fp, Equal.trans(Nat, RM.vec_len(f), nm, RM.vec_len(fp), hf, Equal.sym(Nat, RM.vec_len(fp), nm, hfp))), hf)
    +y = RM.mat_vec(AG, fp); +hy = RM.mat_vec_len(nm, nm, AG, fp, hAG); +yp = RM.cloud_par(n, m, y); +yq = RM.cloud_perp(n, m, y); +hyp = RM.cloud_par_len(n, m, y)
    +hyq = Equal.trans(Nat, RM.vec_len(yq), RM.vec_len(y), nm, Vec.qvec_sub_len(y, yp, Equal.trans(Nat, RM.vec_len(y), nm, RM.vec_len(yp), hy, Equal.sym(Nat, RM.vec_len(yp), nm, hyp))), hy)
    +u = RM.mat_vec(Bt, y); +hu = RM.mat_vec_len(nm, nm, Bt, y, hBt); +v = RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, fq))); +hv = RM.mat_vec_len(nm, nm, Bt, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), hBt)
    +hBtf = Vec.qvec_eq_t3(RM.mat_vec(Bt, f), RM.mat_vec(Bt, Vec.qvec_add(fp, fq)), Vec.qvec_add(RM.mat_vec(Bt, fp), RM.mat_vec(Bt, fq)), Vec.qvec_add(fp, RM.mat_vec(Bt, fq)),
      RM.mat_vec_congr(Bt, Bt, f, Vec.qvec_add(fp, fq), Mat.mat_eq_refl(Bt), RM.cloud_decomp(n, m, f, hf)), RM.mat_vec_add(Bt, fp, fq, Equal.trans(Nat, RM.vec_len(fp), nm, RM.vec_len(fq), hfp, Equal.sym(Nat, RM.vec_len(fq), nm, hfq))),
      Vec.qvec_add_congr(RM.mat_vec(Bt, fp), fp, RM.mat_vec(Bt, fq), RM.mat_vec(Bt, fq), ZZ.diag_blocks_lift_fix(n, m, WH, hWH, RotData.W_ones(DH), f_bar, hf_bar), Vec.qvec_eq_refl(RM.mat_vec(Bt, fq))))
    +hABf = Vec.qvec_eq_trans(RM.mat_vec(AG, RM.mat_vec(Bt, f)), RM.mat_vec(AG, Vec.qvec_add(fp, RM.mat_vec(Bt, fq))), Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq))),
      RM.mat_vec_congr(AG, AG, RM.mat_vec(Bt, f), Vec.qvec_add(fp, RM.mat_vec(Bt, fq)), Mat.mat_eq_refl(AG), hBtf),
      RM.mat_vec_add(AG, fp, RM.mat_vec(Bt, fq), Equal.trans(Nat, RM.vec_len(fp), nm, RM.vec_len(RM.mat_vec(Bt, fq)), hfp, Equal.sym(Nat, RM.vec_len(RM.mat_vec(Bt, fq)), nm, RM.mat_vec_len(nm, nm, Bt, fq, hBt)))))
    +hWuv = Vec.qvec_eq_t3(RM.mat_vec(Wzz, f), RM.mat_vec(Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f))), RM.mat_vec(Bt, Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq)))), Vec.qvec_add(u, v),
      ZZ.sandwich_act(nm, Bt, AG, hBt, hAG, f, hf), RM.mat_vec_congr(Bt, Bt, RM.mat_vec(AG, RM.mat_vec(Bt, f)), Vec.qvec_add(y, RM.mat_vec(AG, RM.mat_vec(Bt, fq))), Mat.mat_eq_refl(Bt), hABf),
      RM.mat_vec_add(Bt, y, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), Equal.trans(Nat, RM.vec_len(y), nm, RM.vec_len(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), hy, Equal.sym(Nat, RM.vec_len(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), nm, RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, fq), hAG)))))
    +hBtyp = ZZ.diag_blocks_lift_fix(n, m, WH, hWH, RotData.W_ones(DH), RM.vec_avg(n, m, y), RM.vec_avg_len(n, m, y))
    +hu_sp = Vec.qvec_eq_t3(u, RM.mat_vec(Bt, Vec.qvec_add(yp, yq)), Vec.qvec_add(RM.mat_vec(Bt, yp), RM.mat_vec(Bt, yq)), Vec.qvec_add(yp, RM.mat_vec(Bt, yq)),
      RM.mat_vec_congr(Bt, Bt, y, Vec.qvec_add(yp, yq), Mat.mat_eq_refl(Bt), RM.cloud_decomp(n, m, y, hy)), RM.mat_vec_add(Bt, yp, yq, Equal.trans(Nat, RM.vec_len(yp), nm, RM.vec_len(yq), hyp, Equal.sym(Nat, RM.vec_len(yq), nm, hyq))),
      Vec.qvec_add_congr(RM.mat_vec(Bt, yp), yp, RM.mat_vec(Bt, yq), RM.mat_vec(Bt, yq), hBtyp, Vec.qvec_eq_refl(RM.mat_vec(Bt, yq))))
    +horth_u = B.Q.eq_t3(Vec.qdot(yp, RM.mat_vec(Bt, yq)), Vec.qdot(RM.mat_vec(Bt, yp), yq), Vec.qdot(yp, yq), B.Q.zero(),
      ZZ.mat_self_adjoint_of_sym(nm, Bt, hBt, hBts, yp, yq, hyp, hyq), Vec.qdot_congr(RM.mat_vec(Bt, yp), yp, yq, yq, hBtyp, Vec.qvec_eq_refl(yq)), RM.cloud_par_orth_perp(n, m, y, hm, hy))
    +hu_pyth = B.Q.eq_trans(RM.norm_sq(u), RM.norm_sq(Vec.qvec_add(yp, RM.mat_vec(Bt, yq))), B.Q.add(RM.norm_sq(yp), RM.norm_sq(RM.mat_vec(Bt, yq))),
      RM.norm_sq_congr(u, Vec.qvec_add(yp, RM.mat_vec(Bt, yq)), hu_sp), RM.norm_sq_add_orth(nm, yp, RM.mat_vec(Bt, yq), hyp, RM.mat_vec_len(nm, nm, Bt, yq, hBt), horth_u))
    +hWG_f = B.Eq.subst(Nat, t => Vec.qvec_eq(RM.mat_vec(WG, f_bar), RM.vec_avg(n, t, RM.mat_vec(AG, RM.vec_lift(t, f_bar)))), dG, m, hdim, RotData.W_def(DG, f_bar, hf_bar))
    +qm = N.q_of_nat(m); +hqm_nn = B.Q.le_of_lt(B.Q.zero(), qm, N.q_of_nat_pos(m, hm))
    +hyp_le = B.Q.le_rw(B.Q.mul(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), RM.norm_sq(yp), B.Q.mul(B.Q.mul(sG, RM.norm_sq(f_bar)), qm), B.Q.mul(sG, RM.norm_sq(fp)),
      B.Q.eq_t3(B.Q.mul(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), B.Q.mul(qm, RM.norm_sq(RM.mat_vec(WG, f_bar))), B.Q.mul(qm, RM.norm_sq(RM.vec_avg(n, m, y))), RM.norm_sq(yp),
        B.Q.mul_comm(RM.norm_sq(RM.mat_vec(WG, f_bar)), qm), B.Q.mul_congr_r(qm, RM.norm_sq(RM.mat_vec(WG, f_bar)), RM.norm_sq(RM.vec_avg(n, m, y)), RM.norm_sq_congr(RM.mat_vec(WG, f_bar), RM.vec_avg(n, m, y), hWG_f)), B.Q.eq_sym(RM.norm_sq(yp), B.Q.mul(qm, RM.norm_sq(RM.vec_avg(n, m, y))), RM.cloud_par_norm_sq(n, m, y, hm))),
      B.Q.eq_trans(B.Q.mul(B.Q.mul(sG, RM.norm_sq(f_bar)), qm), B.Q.mul(sG, B.Q.mul(qm, RM.norm_sq(f_bar))), B.Q.mul(sG, RM.norm_sq(fp)),
        R.Ring.q_eq({Con{sG, Con{RM.norm_sq(f_bar), Con{qm, Nil{}}}} : R.QEnv()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{1}}}, {==}),
        B.Q.mul_congr_r(sG, B.Q.mul(qm, RM.norm_sq(f_bar)), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(fp), B.Q.mul(qm, RM.norm_sq(f_bar)), RM.cloud_par_norm_sq(n, m, f, hm)))),
      B.Q.le_mul_nonneg(RM.norm_sq(RM.mat_vec(WG, f_bar)), B.Q.mul(sG, RM.norm_sq(f_bar)), qm, hG(f_bar, hf_bar, RM.cloud_avg_orth_const(n, m, f, hm, hf, horth)), hqm_nn))
    +hyq_le_fp = B.Q.le_rw(B.Q.add(B.Q.zero(), RM.norm_sq(yq)), RM.norm_sq(yq), B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.norm_sq(fp), B.Q.add_zero_l(RM.norm_sq(yq)),
      B.Q.eq_trans(B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.norm_sq(y), RM.norm_sq(fp), B.Q.eq_sym(RM.norm_sq(y), B.Q.add(RM.norm_sq(yp), RM.norm_sq(yq)), RM.cloud_pythagoras(n, m, y, hm, hy)), ZZ.mat_preserves_norm_sq(nm, AG, hAG, hAGs, hAGi, fp, hfp)),
      B.Q.le_add_le(B.Q.zero(), RM.norm_sq(yp), RM.norm_sq(yq), RM.norm_sq(yq), RM.norm_sq_nonneg(yp), B.Q.le_refl(RM.norm_sq(yq))))
    +hBtyq_le = B.Q.le_trans(RM.norm_sq(RM.mat_vec(Bt, yq)), B.Q.mul(sH, RM.norm_sq(yq)), B.Q.mul(sH, RM.norm_sq(fp)), rt_B_tilde_perp_bound(~Env, ~mkDH, ~mkSH, ~mkHH, e, n, y, hy),
      B.Q.le_rw(B.Q.mul(RM.norm_sq(yq), sH), B.Q.mul(sH, RM.norm_sq(yq)), B.Q.mul(RM.norm_sq(fp), sH), B.Q.mul(sH, RM.norm_sq(fp)), B.Q.mul_comm(RM.norm_sq(yq), sH), B.Q.mul_comm(RM.norm_sq(fp), sH), B.Q.le_mul_nonneg(RM.norm_sq(yq), RM.norm_sq(fp), sH, hyq_le_fp, hsH)))
    +hv_le = B.Q.le_trans(RM.norm_sq(v), RM.norm_sq(RM.mat_vec(Bt, fq)), B.Q.mul(sH, RM.norm_sq(fq)),
      B.Q.le_rw(RM.norm_sq(v), RM.norm_sq(v), RM.norm_sq(RM.mat_vec(AG, RM.mat_vec(Bt, fq))), RM.norm_sq(RM.mat_vec(Bt, fq)), B.Q.eq_refl(RM.norm_sq(v)), ZZ.mat_preserves_norm_sq(nm, AG, hAG, hAGs, hAGi, RM.mat_vec(Bt, fq), RM.mat_vec_len(nm, nm, Bt, fq, hBt)),
        rt_B_tilde_contraction(DH, n, RM.mat_vec(AG, RM.mat_vec(Bt, fq)), RM.mat_vec_len(nm, nm, AG, RM.mat_vec(Bt, fq), hAG))), rt_B_tilde_perp_bound(~Env, ~mkDH, ~mkSH, ~mkHH, e, n, f, hf))
    +Wcan_f = RM.mat_vec(RotData.W(rt_zigzag_data(DH, DG, hdim)), f)
    +hWcan = Vec.qvec_eq_trans(Wcan_f, RM.mat_vec(Wzz, f), Vec.qvec_add(u, v), rt_zz_walk_vec(DH, DG, hdim, f, hf), hWuv)
    +env = {Con{sG, Con{sH, Con{RM.norm_sq(Wcan_f), Con{RM.norm_sq(Vec.qvec_add(u, v)), Con{RM.norm_sq(u), Con{RM.norm_sq(v), Con{RM.norm_sq(yp), Con{RM.norm_sq(RM.mat_vec(Bt, yq)), Con{RM.norm_sq(fp), Con{RM.norm_sq(fq), Con{RM.norm_sq(f), Nil{}}}}}}}}}}}} : R.QEnv()}
    R.Ring.q_le_farkas(env, R.QV{2}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{10}}, B.Q.zero(), B.Q.nonneg_zero(),
      Con{R.LeHyp.const(env, B.Q.one(), B.Q.nonneg_one(), R.QV{3}, R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{4}}, R.QMul{R.QC{B.Q.two()}, R.QV{5}}}, RM.parallelogram_upper(nm, u, v, hu, hv)),
      Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{6}, R.QMul{R.QV{0}, R.QV{8}}, hyp_le),
      Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{7}, R.QMul{R.QV{1}, R.QV{8}}, hBtyq_le),
      Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QV{5}, R.QMul{R.QV{1}, R.QV{9}}, hv_le),
      Con{R.LeHyp.const(env, B.Q.two(), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), R.QC{B.Q.zero()}, R.QMul{R.QV{0}, R.QV{9}}, B.Q.mul_nonneg(sG, RM.norm_sq(fq), hsG, RM.norm_sq_nonneg(fq))), Nil{}}}}}},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QV{3}, RM.norm_sq_congr(Wcan_f, Vec.qvec_add(u, v), hWcan)},
      Con{R.EqHyp{R.QC{B.Q.neg(B.Q.two())}, R.QV{4}, R.QAdd{R.QV{6}, R.QV{7}}, hu_pyth},
      Con{R.EqHyp{R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{10}, R.QAdd{R.QV{8}, R.QV{9}}, RM.cloud_pythagoras(n, m, f, hm, hf)}, Nil{}}}}, Nil{}, {==})

# ----------------------------------------------------------------------------
# 5. Cloud-Size Lift (`H0 -> H_sq -> H_star -> H_ss`) & Recursive Tower `G_k`
# ----------------------------------------------------------------------------

type PE160 is Data:
  MkPE160{E: AE.PrimeEnv, h160: N.NatLe(160n, AE.pe_q(E))}
def PE160.E(p: PE160) -> AE.PrimeEnv: MkPE160{E, _} = p; E
def PE160.h160(p: PE160) -> N.NatLe(160n, AE.pe_q(PE160.E(p))): MkPE160{_, h} = p; h

def deg_q2(+E: AE.PrimeEnv) -> Nat: N.nat_mul(AE.pe_q(E), AE.pe_q(E))
def deg_q4(+E: AE.PrimeEnv) -> Nat: N.nat_mul(deg_q2(E), deg_q2(E))
def size_q8(+E: AE.PrimeEnv) -> Nat: N.nat_mul(deg_q4(E), deg_q4(E))

def H0_data(+E: AE.PrimeEnv) -> RotData: rot_to_data(AE.affine_rot_graph(E))
def H0_s(+E: AE.PrimeEnv) -> B.Q: N.q_inv_nat(AE.pe_q(E))
def H0_s_nn(+E: AE.PrimeEnv) -> B.Q.nonneg(H0_s(E)): B.Q.le_of_lt(B.Q.zero(), H0_s(E), N.q_inv_nat_pos(AE.pe_q(E), AE.pe_q_ge1(E)))
def H0_spec(+E: AE.PrimeEnv) -> RM.HasSpectralBound(RotData.n(H0_data(E)), RotData.W(H0_data(E)), H0_s(E)):
  spectral_bound_to_data(AE.affine_rot_graph(E), H0_s(E), AE.affine_spectral_bound(E))

def H_sq_data(+E: AE.PrimeEnv) -> RotData: rt_tensor_data(H0_data(E), H0_data(E))
def H_sq_spec(+E: AE.PrimeEnv) -> RM.HasSpectralBound(RotData.n(H_sq_data(E)), RotData.W(H_sq_data(E)), H0_s(E)):
  rt_tensor_spectral_bound(~AE.PrimeEnv, ~H0_data, ~H0_s, ~H0_spec, E)

def H_star_data(+E: AE.PrimeEnv) -> RotData: rt_zigzag_data(H0_data(E), H_sq_data(E), {==})
def H_star_s(+E: AE.PrimeEnv) -> B.Q: B.Q.mul(B.Q.two(), B.Q.add(H0_s(E), H0_s(E)))
def H_star_s_nn(+E: AE.PrimeEnv) -> B.Q.nonneg(H_star_s(E)):
  B.Q.mul_nonneg(B.Q.two(), B.Q.add(H0_s(E), H0_s(E)), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), B.Q.add_nonneg(H0_s(E), H0_s(E), H0_s_nn(E), H0_s_nn(E)))
def H_star_spec(+E: AE.PrimeEnv) -> RM.HasSpectralBound(RotData.n(H_star_data(E)), RotData.W(H_star_data(E)), H_star_s(E)):
  rt_zigzag_spectral_bound(~AE.PrimeEnv, ~H0_data, ~H0_s, ~H0_spec, E, H_sq_data(E), {==}, H0_s(E), H0_s_nn(E), H0_s_nn(E), H_sq_spec(E))

def H_ss_data(+E: AE.PrimeEnv) -> RotData: rt_zigzag_data(H0_data(E), H_star_data(E), {==})
def H_ss_n(+E: AE.PrimeEnv) -> {RotData.n(H_ss_data(E)) == size_q8(E) : Nat}: N.nat_mul_assoc(deg_q4(E), deg_q2(E), deg_q2(E))
def H_ss_n_ge2(+E: AE.PrimeEnv) -> N.NatLe(2n, RotData.n(H_ss_data(E))):
  +h2 = N.nat_mul_ge2(AE.pe_q(E), AE.pe_q(E), AE.pe_q_ge2(E), AE.pe_q_ge2(E))
  +h4 = N.nat_mul_ge2(deg_q2(E), deg_q2(E), h2, h2)
  B.Eq.subst(Nat, t => N.NatLe(2n, t), size_q8(E), RotData.n(H_ss_data(E)), Equal.sym(Nat, RotData.n(H_ss_data(E)), size_q8(E), H_ss_n(E)), N.nat_mul_ge2(deg_q4(E), deg_q4(E), h4, h4))

def H_ss_data_p(+p: PE160) -> RotData: H_ss_data(PE160.E(p))
def H_ss_spec_16(+p: PE160) -> RM.HasSpectralBound(RotData.n(H_ss_data_p(p)), RotData.W(H_ss_data_p(p)), B.Q.sixteenth()):
  +E = PE160.E(p); +s_ss = B.Q.mul(B.Q.two(), B.Q.add(H_star_s(E), H0_s(E)))
  hraw = rt_zigzag_spectral_bound(~AE.PrimeEnv, ~H0_data, ~H0_s, ~H0_spec, E, H_star_data(E), {==}, H_star_s(E), H_star_s_nn(E), H0_s_nn(E), H_star_spec(E))
  spectral_bound_weaken(RotData.n(H_ss_data(E)), RotData.W(H_ss_data(E)), s_ss, B.Q.sixteenth(), ten_inv_le_sixteenth(AE.pe_q(E), AE.pe_q_ge1(E), PE160.h160(p)), hraw)

# Recursive Constant-Degree Growing Tower `tower_graph(E, k)` (100% Runtime in `+E, +k`)
type TowerStepData<+d_const: Nat, +k: Nat> is Data:
  MkTSD{D: RotData, hd_eq: {RotData.d(D) == d_const : Nat}, hn_gt: N.NatLt(k, RotData.n(D))}
def TSD.D(-d_const: Nat, -k: Nat, st: TowerStepData<d_const, k>) -> RotData: MkTSD{D, _, _} = st; D
def TSD.hd_eq(-d_const: Nat, -k: Nat, st: TowerStepData<d_const, k>) -> {RotData.d(TSD.D(d_const, k, st)) == d_const : Nat}: MkTSD{_, h, _} = st; h
def TSD.hn_gt(-d_const: Nat, -k: Nat, st: TowerStepData<d_const, k>) -> N.NatLt(k, RotData.n(TSD.D(d_const, k, st))): MkTSD{_, _, h} = st; h

def tower_sq_data(+D1: RotData) -> RotData: rot_to_data(GSq.rot_square(rot_of_data(D1)))
def tower_sq_n(+D1: RotData) -> {RotData.n(tower_sq_data(D1)) == RotData.n(D1) : Nat}:
  N.nat_eq_t3(RotData.n(tower_sq_data(D1)), RM.RotGraph.n(GSq.rot_square(rot_of_data(D1))), RM.RotGraph.n(rot_of_data(D1)), RotData.n(D1),
    rot_to_data_n(GSq.rot_square(rot_of_data(D1))), GSq.rot_square_n(rot_of_data(D1)), rot_of_data_n(D1))
def tower_sq_d(+D1: RotData) -> {RotData.d(tower_sq_data(D1)) == N.nat_mul(RotData.d(D1), RotData.d(D1)) : Nat}:
  N.nat_eq_t3(RotData.d(tower_sq_data(D1)), RM.RotGraph.d(GSq.rot_square(rot_of_data(D1))),
    N.nat_mul(RM.RotGraph.d(rot_of_data(D1)), RM.RotGraph.d(rot_of_data(D1))), N.nat_mul(RotData.d(D1), RotData.d(D1)),
    rot_to_data_d(GSq.rot_square(rot_of_data(D1))), GSq.rot_square_d(rot_of_data(D1)),
    N.nat_mul_cong(RM.RotGraph.d(rot_of_data(D1)), RotData.d(D1), RM.RotGraph.d(rot_of_data(D1)), RotData.d(D1), rot_of_data_d(D1), rot_of_data_d(D1)))

def tower_step_hdim(+E: AE.PrimeEnv, +D1: RotData, +hd1: {RotData.d(D1) == deg_q4(E) : Nat}) ->
  {RotData.d(tower_sq_data(D1)) == RotData.n(H_ss_data(E)) : Nat}:
  N.nat_eq_t3(RotData.d(tower_sq_data(D1)), N.nat_mul(RotData.d(D1), RotData.d(D1)), size_q8(E), RotData.n(H_ss_data(E)),
    tower_sq_d(D1), N.nat_mul_cong(RotData.d(D1), deg_q4(E), RotData.d(D1), deg_q4(E), hd1, hd1), Equal.sym(Nat, RotData.n(H_ss_data(E)), size_q8(E), H_ss_n(E)))

def tower_step_base(+E: AE.PrimeEnv) -> TowerStepData<deg_q4(E), 0n>:
  +D0 = tower_sq_data(H_ss_data(E))
  MkTSD{D0, tower_sq_d(H_ss_data(E)), RotData.hn(D0)}

def tower_step_next(+E: AE.PrimeEnv, +k1: Nat, +prev: TowerStepData<deg_q4(E), k1>) -> TowerStepData<deg_q4(E), 1n+k1>:
  match prev:
    case MkTSD{+D1, +hd1, +hn1}:
      +hdim = tower_step_hdim(E, D1, hd1); +D_next = rt_zigzag_data(H_ss_data(E), tower_sq_data(D1), hdim)
      +hn_eq = Equal.cong(Nat, Nat, t => N.nat_mul(t, RotData.n(H_ss_data(E))), RotData.n(tower_sq_data(D1)), RotData.n(D1), tower_sq_n(D1))
      +hn_next = B.Eq.subst(Nat, t => N.NatLt(1n+k1, t), N.nat_mul(RotData.n(D1), RotData.n(H_ss_data(E))), RotData.n(D_next),
        Equal.sym(Nat, RotData.n(D_next), N.nat_mul(RotData.n(D1), RotData.n(H_ss_data(E))), hn_eq),
        N.nat_lt_succ_mul_ge2(k1, RotData.n(D1), RotData.n(H_ss_data(E)), hn1, H_ss_n_ge2(E)))
      MkTSD{D_next, {==}, hn_next}

def tower_step_data(+E: AE.PrimeEnv, +k: Nat) -> TowerStepData<deg_q4(E), k>:
  match k:
    case 0n: tower_step_base(E)
    case 1n+k1: tower_step_next(E, k1, tower_step_data(E, k1))

def tower_data(+E: AE.PrimeEnv, +k: Nat) -> RotData: TSD.D(deg_q4(E), k, tower_step_data(E, k))
def tower_graph(+E: AE.PrimeEnv, +k: Nat) -> RM.RotGraph: rot_of_data(tower_data(E, k))

def tower_const_deg(+E: AE.PrimeEnv, +k: Nat) -> {RM.RotGraph.d(tower_graph(E, k)) == deg_q4(E) : Nat}:
  Equal.trans(Nat, RM.RotGraph.d(rot_of_data(tower_data(E, k))), RotData.d(tower_data(E, k)), deg_q4(E),
    rot_of_data_d(tower_data(E, k)), TSD.hd_eq(deg_q4(E), k, tower_step_data(E, k)))

def tower_size_unbounded(+E: AE.PrimeEnv, +k: Nat) -> N.NatLt(k, RM.RotGraph.n(tower_graph(E, k))):
  B.Eq.subst(Nat, t => N.NatLt(k, t), RotData.n(tower_data(E, k)), RM.RotGraph.n(rot_of_data(tower_data(E, k))),
    Equal.sym(Nat, RM.RotGraph.n(rot_of_data(tower_data(E, k))), RotData.n(tower_data(E, k)), rot_of_data_n(tower_data(E, k))),
    TSD.hn_gt(deg_q4(E), k, tower_step_data(E, k)))

def tower_spectral_quarter.step(+p: PE160, +k1: Nat, +prev: TowerStepData<deg_q4(PE160.E(p)), k1>,
  ih: RM.HasSpectralBound(RotData.n(TSD.D(deg_q4(PE160.E(p)), k1, prev)), RotData.W(TSD.D(deg_q4(PE160.E(p)), k1, prev)), B.Q.quarter())) ->
  RM.HasSpectralBound(RotData.n(TSD.D(deg_q4(PE160.E(p)), 1n+k1, tower_step_next(PE160.E(p), k1, prev))),
                      RotData.W(TSD.D(deg_q4(PE160.E(p)), 1n+k1, tower_step_next(PE160.E(p), k1, prev))), B.Q.quarter()):
  match prev ih:
    case MkTSD{+D1, +hd1, _} ih0:
      +E = PE160.E(p); +hdim = tower_step_hdim(E, D1, hd1)
      hsq_g = GSq.square_spectral_bound(rot_of_data(D1), B.Q.quarter(), B.Q.nonneg_quarter(), spectral_bound_of_data(D1, B.Q.quarter(), ih0))
      hsq = spectral_bound_to_data(GSq.rot_square(rot_of_data(D1)), B.Q.sixteenth(), hsq_g)
      hzz = rt_zigzag_spectral_bound(~PE160, ~H_ss_data_p, ~(_ => B.Q.sixteenth()), ~H_ss_spec_16, p, tower_sq_data(D1), hdim, B.Q.sixteenth(), q_sixteenth_nonneg(), q_sixteenth_nonneg(), hsq)
      spectral_bound_weaken(RotData.n(rt_zigzag_data(H_ss_data(E), tower_sq_data(D1), hdim)), RotData.W(rt_zigzag_data(H_ss_data(E), tower_sq_data(D1), hdim)),
        B.Q.mul(B.Q.two(), B.Q.add(B.Q.sixteenth(), B.Q.sixteenth())), B.Q.quarter(), q_zz_step_le_quarter(), hzz)

def tower_spectral_quarter_data(+p: PE160, +k: Nat) ->
  RM.HasSpectralBound(RotData.n(tower_data(PE160.E(p), k)), RotData.W(tower_data(PE160.E(p), k)), B.Q.quarter()):
  match k:
    case 0n:
      +E = PE160.E(p)
      h0_g = GSq.square_spectral_bound(rot_of_data(H_ss_data(E)), B.Q.sixteenth(), q_sixteenth_nonneg(), spectral_bound_of_data(H_ss_data(E), B.Q.sixteenth(), H_ss_spec_16(p)))
      h0 = spectral_bound_to_data(GSq.rot_square(rot_of_data(H_ss_data(E))), B.Q.mul(B.Q.sixteenth(), B.Q.sixteenth()), h0_g)
      spectral_bound_weaken(RotData.n(tower_sq_data(H_ss_data(E))), RotData.W(tower_sq_data(H_ss_data(E))), B.Q.mul(B.Q.sixteenth(), B.Q.sixteenth()), B.Q.quarter(), q_sq_sixteenth_le_quarter(), h0)
    case 1n+k1:
      tower_spectral_quarter.step(p, k1, tower_step_data(PE160.E(p), k1), tower_spectral_quarter_data(p, k1))

def tower_spectral_quarter(+p: PE160, +k: Nat) ->
  RM.HasSpectralBound(RM.RotGraph.n(tower_graph(PE160.E(p), k)), RM.RotGraph.W(tower_graph(PE160.E(p), k)), B.Q.quarter()):
  spectral_bound_of_data(tower_data(PE160.E(p), k), B.Q.quarter(), tower_spectral_quarter_data(p, k))

def tower_laplacian_half(+p: PE160, +k: Nat, +f: Vec.QVec(), +hf: {RM.vec_len(f) == RM.RotGraph.n(tower_graph(PE160.E(p), k)) : Nat}, horth: RM.orth_const(f)) ->
  B.Q.le(B.Q.mul(B.Q.half(), RM.norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(RM.RotGraph.W(tower_graph(PE160.E(p), k)), f)))):
  +E = PE160.E(p); +n = RM.RotGraph.n(tower_graph(E, k)); +W = RM.RotGraph.W(tower_graph(E, k))
  +hgap = RM.spectral_bound_implies_laplacian_gap(n, W, B.Q.quarter(), B.Q.half(), RM.RotGraph.hW_shape(tower_graph(E, k)), B.Q.nonneg_half(), q_quarter_le_half_sq(), tower_spectral_quarter(p, k), f, hf, horth)
  B.Q.le_rw(B.Q.mul(B.Q.sub(B.Q.one(), B.Q.half()), RM.norm_sq(f)), B.Q.mul(B.Q.half(), RM.norm_sq(f)),
    Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(W, f))), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(W, f))),
    B.Q.mul_congr(B.Q.sub(B.Q.one(), B.Q.half()), B.Q.half(), RM.norm_sq(f), RM.norm_sq(f), B.Q.eq_sym(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.half()), q_half_eq_one_sub_half()), B.Q.eq_refl(RM.norm_sq(f))),
    B.Q.eq_refl(Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(W, f)))), hgap)

# ----------------------------------------------------------------------------
# 6. Mitosis Bridge (`beta >= 6`), `ConstDegreeTowerCert` & `q = 163` Witness
# ----------------------------------------------------------------------------

def beta_ge_6_half_ge_3(+beta: B.Q, hbeta6: B.Q.le(B.Q.six(), beta)) -> B.Q.le(B.Q.three(), B.Q.mul(beta, B.Q.half())):
  B.Q.le_trans(B.Q.three(), B.Q.mul(B.Q.six(), B.Q.half()), B.Q.mul(beta, B.Q.half()),
    B.Q.le_of_dec(B.Q.three(), B.Q.mul(B.Q.six(), B.Q.half()), {==}), B.Q.le_mul_nonneg(B.Q.six(), beta, B.Q.half(), hbeta6, B.Q.nonneg_half()))

def tower_mitosis_prime_at_beta_ge_6(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), +hbeta6: B.Q.le(B.Q.six(), beta),
  hgap: B.Q.le(B.Q.mul(B.Q.half(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))) ->
  B.Q.le(M.spatial_unified_cost(vA, vB), M.spatial_mitosis_cost(vA, vB, wCut, beta)):
  +hbeta_nn = B.Q.le_trans(B.Q.zero(), B.Q.six(), beta, B.Q.le_of_dec(B.Q.zero(), B.Q.six(), {==}), hbeta6)
  M.spectral_gap_forces_prime(vA, vB, wCut, beta, B.Q.half(), hns_nn, hbeta_nn, hgap, beta_ge_6_half_ge_3(beta, hbeta6))

type ConstDegreeTowerCert is Type:
  MkConstDegreeTowerCert{
    tower_graph: Nat -> RM.RotGraph,
    const_deg: Nat,
    const_deg_ge1: N.NatLe(1n, const_deg),
    all_const_deg: @+k: Nat -> {RM.RotGraph.d(tower_graph(k)) == const_deg : Nat},
    size_unbounded: @+k: Nat -> N.NatLt(k, RM.RotGraph.n(tower_graph(k))),
    all_spectral_quarter: @+k: Nat -> RM.HasSpectralBound(RM.RotGraph.n(tower_graph(k)), RM.RotGraph.W(tower_graph(k)), B.Q.quarter()),
    all_laplacian_half: @+k: Nat -> @+f: Vec.QVec() -> {RM.vec_len(f) == RM.RotGraph.n(tower_graph(k)) : Nat} -> RM.orth_const(f) ->
      B.Q.le(B.Q.mul(B.Q.half(), RM.norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(RM.RotGraph.W(tower_graph(k)), f)))),
    scale_tower: Sc.ScaleTower,
    all_scale_gap_eq_half: @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(scale_tower, k), B.Q.half()),
    uniform_continuum_gap: Sc.HasUniformContinuumGap(scale_tower)
  }

def ConstDegreeTowerCert.tower_graph(c: ConstDegreeTowerCert, +k: Nat) -> RM.RotGraph: MkConstDegreeTowerCert{g, _, _, _, _, _, _, _, _, _} = c; g(k)
def ConstDegreeTowerCert.const_deg(c: ConstDegreeTowerCert) -> Nat: MkConstDegreeTowerCert{_, d, _, _, _, _, _, _, _, _} = c; d
def ConstDegreeTowerCert.const_deg_ge1(c: ConstDegreeTowerCert) -> N.NatLe(1n, ConstDegreeTowerCert.const_deg(c)): MkConstDegreeTowerCert{_, _, h, _, _, _, _, _, _, _} = c; h
def ConstDegreeTowerCert.all_const_deg(c: ConstDegreeTowerCert) -> @+k: Nat -> {RM.RotGraph.d(ConstDegreeTowerCert.tower_graph(c, k)) == ConstDegreeTowerCert.const_deg(c) : Nat}: MkConstDegreeTowerCert{_, _, _, h, _, _, _, _, _, _} = c; h
def ConstDegreeTowerCert.size_unbounded(c: ConstDegreeTowerCert) -> @+k: Nat -> N.NatLt(k, RM.RotGraph.n(ConstDegreeTowerCert.tower_graph(c, k))): MkConstDegreeTowerCert{_, _, _, _, h, _, _, _, _, _} = c; h
def ConstDegreeTowerCert.all_spectral_quarter(c: ConstDegreeTowerCert) -> @+k: Nat -> RM.HasSpectralBound(RM.RotGraph.n(ConstDegreeTowerCert.tower_graph(c, k)), RM.RotGraph.W(ConstDegreeTowerCert.tower_graph(c, k)), B.Q.quarter()): MkConstDegreeTowerCert{_, _, _, _, _, h, _, _, _, _} = c; h
def ConstDegreeTowerCert.all_laplacian_half(c: ConstDegreeTowerCert) -> @+k: Nat -> @+f: Vec.QVec() -> {RM.vec_len(f) == RM.RotGraph.n(ConstDegreeTowerCert.tower_graph(c, k)) : Nat} -> RM.orth_const(f) -> B.Q.le(B.Q.mul(B.Q.half(), RM.norm_sq(f)), Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(RM.RotGraph.W(ConstDegreeTowerCert.tower_graph(c, k)), f)))): MkConstDegreeTowerCert{_, _, _, _, _, _, h, _, _, _} = c; h
def ConstDegreeTowerCert.scale_tower(c: ConstDegreeTowerCert) -> Sc.ScaleTower: MkConstDegreeTowerCert{_, _, _, _, _, _, _, T, _, _} = c; T
def ConstDegreeTowerCert.all_scale_gap_eq_half(c: ConstDegreeTowerCert) -> @+k: Nat -> B.Q.eq(Sc.ScaleTower.gap(ConstDegreeTowerCert.scale_tower(c), k), B.Q.half()): MkConstDegreeTowerCert{_, _, _, _, _, _, _, _, h, _} = c; h
def ConstDegreeTowerCert.uniform_continuum_gap(c: ConstDegreeTowerCert) -> Sc.HasUniformContinuumGap(ConstDegreeTowerCert.scale_tower(c)): MkConstDegreeTowerCert{_, _, _, _, _, _, _, _, _, h} = c; h

def ConstDegreeTowerCert.scale_gap_bounds_laplacian.go(+gapk: B.Q, +f: Vec.QVec(), +rhs: B.Q,
  hgeq: B.Q.eq(gapk, B.Q.half()), hlap: B.Q.le(B.Q.mul(B.Q.half(), RM.norm_sq(f)), rhs)) ->
  B.Q.le(B.Q.mul(gapk, RM.norm_sq(f)), rhs):
  B.Q.le_rw(B.Q.mul(B.Q.half(), RM.norm_sq(f)), B.Q.mul(gapk, RM.norm_sq(f)), rhs, rhs,
    B.Q.mul_congr(B.Q.half(), gapk, RM.norm_sq(f), RM.norm_sq(f), B.Q.eq_sym(gapk, B.Q.half(), hgeq), B.Q.eq_refl(RM.norm_sq(f))),
    B.Q.eq_refl(rhs), hlap)

def ConstDegreeTowerCert.scale_gap_bounds_laplacian(c: ConstDegreeTowerCert, +k: Nat, +f: Vec.QVec(),
  hf: {RM.vec_len(f) == RM.RotGraph.n(ConstDegreeTowerCert.tower_graph(c, k)) : Nat}, horth: RM.orth_const(f)) ->
  B.Q.le(B.Q.mul(Sc.ScaleTower.gap(ConstDegreeTowerCert.scale_tower(c), k), RM.norm_sq(f)),
         Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(RM.RotGraph.W(ConstDegreeTowerCert.tower_graph(c, k)), f)))):
  match c hf horth:
    case MkConstDegreeTowerCert{g, _, _, _, _, _, hlap, T, hgeq, _} hf0 horth0:
      ConstDegreeTowerCert.scale_gap_bounds_laplacian.go(Sc.ScaleTower.gap(T, k), f,
        Vec.qdot(f, Vec.qvec_sub(f, RM.mat_vec(RM.RotGraph.W(g(k)), f))), hgeq(k), hlap(k, f, hf0, horth0))

def const_degree_tower_of_prime(+E: AE.PrimeEnv, +h160: N.NatLe(160n, AE.pe_q(E))) -> ConstDegreeTowerCert:
  +p = {MkPE160{E, h160} : PE160}
  MkConstDegreeTowerCert{
    +k => tower_graph(E, k),
    deg_q4(E),
    N.nat_mul_ge1(deg_q2(E), deg_q2(E), N.nat_mul_ge1(AE.pe_q(E), AE.pe_q(E), AE.pe_q_ge1(E), AE.pe_q_ge1(E)), N.nat_mul_ge1(AE.pe_q(E), AE.pe_q(E), AE.pe_q_ge1(E), AE.pe_q_ge1(E))),
    +k => tower_const_deg(E, k),
    +k => tower_size_unbounded(E, k),
    +k => tower_spectral_quarter(p, k),
    +k => +f => +hf => horth => tower_laplacian_half(p, k, f, hf, horth),
    Sc.constantGapTower(B.PosQ.half()),
    +_ => B.Q.eq_refl(B.Q.half()),
    Sc.constantGapTower_has_continuum_gap(B.PosQ.half())
  }

def pe_163_ge_160() -> N.NatLe(160n, AE.pe_q(AE.pe_163())):
  FF.q_163_ge_160()

def ton_const_degree_continuum_tower() -> ConstDegreeTowerCert:
  const_degree_tower_of_prime(AE.pe_163(), pe_163_ge_160())

def ton_const_degree_continuum_gap() ->
  Sc.HasUniformContinuumGap(ConstDegreeTowerCert.scale_tower(ton_const_degree_continuum_tower())):
  ConstDegreeTowerCert.uniform_continuum_gap(ton_const_degree_continuum_tower())
