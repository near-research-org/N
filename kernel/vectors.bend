import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N

# ============================================================================
# Theory of N (`ToN`) — Wall 1: Hurwitz's 1898 Dimension Exclusion Theorem
# (`categories/hurwitz.bend`)
#
# Built directly on `rationals.bend`, `polynomials.bend`, and `naturals.bend`
# in 100% pure Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination.
#
# Proves constructively over Q that any dimension `n >= 1` admitting a
# concrete Hurwitz-Clifford system of `n - 1` skew-symmetric anticommuting
# `n x n` rational matrices `B_1, ..., B_{n-1}` with `B_i^2 = -I_n` MUST
# satisfy `n == 1 \/ n == 2 \/ n == 4 \/ n == 8`:
#   1. Constructive Linear Algebra over Q (`QVec`, `qdot`, `qdot_self_nonneg`,
#      `qdot_self_zero_imp_all_zero`, division-free Gaussian pivot elimination
#      `lin_dep_gt_dim`, and Orthogonal Dimension Bound `ortho_vectors_le_dim`).
#   2. Constructive Matrix Algebra over Q (`QMat`, `mat_transpose`, `mat_mul`,
#      `mat_id`, `mat_trace`, Frobenius inner product `mat_inner(A, B) = tr(A^T B)`,
#      `mat_is_skew`, `mat_flatten`, and skew upper-triangle `mat_upper_tri`).
#   3. Odd-Dimension Exclusion (`hurwitz_odd_impossible`): constructive
#      symplectic-orthogonal Gram-Schmidt pairing builds `2m + 2` pairwise
#      orthogonal nonzero vectors in Q^{2m+1}, contradicting `ortho_vectors_le_dim`
#      (plus direct determinant-square obstruction `det_sq_neg_one_impossible`).
#   4. Even-Clifford & Skew-Clifford Dimension Bounds:
#      - All `n >= 9`: `2^{n-2}` pairwise orthogonal nonzero even Clifford
#        products in Q^{n^2}, contradicting `n^2 < 2^{n-2}` (`hurwitz_large_dim_impossible`).
#      - `n = 6`: 16 pairwise orthogonal nonzero skew-symmetric Clifford
#        products in Q^{15}, contradicting `15 < 16 = 2^4` (`hurwitz_dim6_skew_impossible`).
#   5. Master Theorem `hurwitz_dimension_theorem` + concrete inhabitation
#      witnesses for `n = 1, 2, 4`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Rational Helpers, List Utilities, Finite Sums (`qsum`) & Hurwitz Bounds
# ----------------------------------------------------------------------------

# Copyable (`Data`) non-zero witness for `B.Q`: `x^2 > 0`.
def QNonZero(x: B.Q) -> Data:
  B.Q.pos(B.Q.sq(x))

def q_sq_pos_of_neg(+x: B.Q, +h: B.Q.lt(x, B.Q.zero())) -> QNonZero(x):
  +hpos = B.Q.pos_of_neg_lt(x, h)
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(B.Q.neg(x)), B.Q.sq(x),
    B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(x, x), B.Q.pos_sq(B.Q.neg(x), hpos))

def q_eq_zero_or_nonzero.go(+x: B.Q,
  t: B.POr<&2, &2, B.Q.lt(x, B.Q.zero()), B.POr<&2, &2, B.Q.eq(x, B.Q.zero()), B.Q.lt(B.Q.zero(), x)>>) ->
  B.POr<&2, &2, B.Q.eq(x, B.Q.zero()), QNonZero(x)>:
  match t:
    case B.OrL{hlt}: B.OrR{q_sq_pos_of_neg(x, hlt)}
    case B.OrR{B.OrL{heq}}: B.OrL{heq}
    case B.OrR{B.OrR{hgt}}: B.OrR{B.Q.pos_sq(x, hgt)}

def q_eq_zero_or_nonzero(+x: B.Q) -> B.POr<&2, &2, B.Q.eq(x, B.Q.zero()), QNonZero(x)>:
  q_eq_zero_or_nonzero.go(x, B.Q.tri(x, B.Q.zero()))

def q_sq_zero_imp_zero.go(+x: B.Q, +hsq: B.Q.eq(B.Q.sq(x), B.Q.zero()),
  d: B.POr<&2, &2, B.Q.eq(x, B.Q.zero()), QNonZero(x)>) -> B.Q.eq(x, B.Q.zero()):
  match d:
    case B.OrL{hz}: hz
    case B.OrR{hnz}:
      B.Empty.elim(B.Q.eq(x, B.Q.zero()),
        B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), hnz, B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hsq)))

def q_sq_zero_imp_zero(+x: B.Q, +hsq: B.Q.eq(B.Q.sq(x), B.Q.zero())) -> B.Q.eq(x, B.Q.zero()):
  q_sq_zero_imp_zero.go(x, hsq, q_eq_zero_or_nonzero(x))

def q_nonzero_not_zero(+x: B.Q, hnz: QNonZero(x), +hz: B.Q.eq(x, B.Q.zero())) -> Empty:
  +hsq0 = B.Q.eq_trans(B.Q.sq(x), B.Q.sq(B.Q.zero()), B.Q.zero(),
    B.Q.mul_congr(x, B.Q.zero(), x, B.Q.zero(), hz, hz),
    B.Q.mul_zero_r(B.Q.zero()))
  B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), hnz, B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hsq0))

def q_nonzero_congr(+a: B.Q, +b: B.Q, +heq: B.Q.eq(a, b), ha: QNonZero(a)) -> QNonZero(b):
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(a), B.Q.sq(b),
    B.Q.eq_refl(B.Q.zero()), B.Q.mul_congr(a, b, a, b, heq, heq), ha)

def q_nonzero_mul(+a: B.Q, +b: B.Q, +ha: QNonZero(a), +hb: QNonZero(b)) -> QNonZero(B.Q.mul(a, b)):
  +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
  +hsq = R.Ring.q_eq(env,
    R.QMul{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})},
    R.QExpr.sq(R.QMul{R.QV{0}, R.QV{1}}),
    {==})
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sq(a), B.Q.sq(b)), B.Q.sq(B.Q.mul(a, b)),
    B.Q.eq_refl(B.Q.zero()), hsq, B.Q.pos_mul_pos(B.Q.sq(a), B.Q.sq(b), ha, hb))

def q_nonzero_mul_zero_r(+a: B.Q, +b: B.Q, +ha: QNonZero(a), +hab: B.Q.eq(B.Q.mul(a, b), B.Q.zero())) ->
  B.Q.eq(b, B.Q.zero()):
  +h1 = B.Q.eq_trans(B.Q.mul(B.Q.sq(a), b), B.Q.mul(a, B.Q.mul(a, b)), B.Q.zero(),
    B.Q.mul_assoc(a, a, b),
    B.Q.eq_trans(B.Q.mul(a, B.Q.mul(a, b)), B.Q.mul(a, B.Q.zero()), B.Q.zero(),
      B.Q.mul_congr_r(a, B.Q.mul(a, b), B.Q.zero(), hab),
      B.Q.mul_zero_r(a)))
  B.Q.mul_pos_eq_zero(B.Q.sq(a), b, ha, h1)

def q_add_self_zero_imp_zero(+x: B.Q, +h: B.Q.eq(B.Q.add(x, x), B.Q.zero())) -> B.Q.eq(x, B.Q.zero()):
  +env = {Con{x, Nil{}} : R.QEnv()}
  +h2x = R.Ring.q_eq(env, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QAdd{R.QV{0}, R.QV{0}}, {==})
  B.Q.mul_pos_eq_zero(B.Q.two(), x, B.Q.pos_two(),
    B.Q.eq_trans(B.Q.mul(B.Q.two(), x), B.Q.add(x, x), B.Q.zero(), h2x, h))

def q_eq_neg_imp_zero(+x: B.Q, +h: B.Q.eq(x, B.Q.neg(x))) -> B.Q.eq(x, B.Q.zero()):
  +hadd = B.Q.eq_trans(B.Q.add(x, x), B.Q.add(x, B.Q.neg(x)), B.Q.zero(),
    B.Q.add_congr(x, x, x, B.Q.neg(x), B.Q.eq_refl(x), h),
    B.Q.add_neg_self(x))
  q_add_self_zero_imp_zero(x, hadd)

# Direct determinant obstruction over Q: no rational `d` satisfies `d^2 == -1`!
def det_sq_neg_one_impossible(+d: B.Q, h: B.Q.eq(B.Q.sq(d), B.Q.neg_one())) -> Empty:
  +hneg = B.Q.lt_of_dec(B.Q.neg_one(), B.Q.zero(), {==})
  +hle = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(d), B.Q.neg_one(),
    B.Q.eq_refl(B.Q.zero()), h, B.Q.sq_nonneg(d))
  B.Q.lt_not_le(B.Q.neg_one(), B.Q.zero(), hneg, hle)

# --- Generic List Utilities ---

def list_len(A: Data, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, rest}: 1n+list_len(A, rest)

def list_append(A: Data, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, list_append(A, rest, ys)}

def list_len_append(A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
  {list_len(A, list_append(A, xs, ys)) == Nat.add(list_len(A, xs), list_len(A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t,
        list_len(A, list_append(A, rest, ys)),
        Nat.add(list_len(A, rest), list_len(A, ys)),
        list_len_append(A, rest, ys))

# --- Indexed Finite Rational Sums `qsum_from` & Fubini `qsum_swap` ---

type DPair<-A: Data, -B: Data> is Data:
  MkDPair{fst: A, snd: B}

def DPair.fst(-A: Data, -B: Data, p: DPair<A, B>) -> A:
  match p:
    case MkDPair{x, _}: x

def DPair.snd(-A: Data, -B: Data, p: DPair<A, B>) -> B:
  match p:
    case MkDPair{_, y}: y

def qsum_from(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, +env: E, +len: Nat, +start: Nat) -> B.Q:
  match len:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.add(f(env, start), qsum_from(~E, ~f, env, m, 1n+start))

def qsum(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, +env: E, +n: Nat) -> B.Q:
  qsum_from(~E, ~f, env, n, 0n)

def qsum_from_congr(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> B.Q,
  ~heq: @+e1: E1 -> @+e2: E2 -> @+i: Nat -> B.Q.eq(f(e1, i), g(e2, i)),
  +e1: E1, +e2: E2, +len: Nat, +start: Nat) ->
  B.Q.eq(qsum_from(~E1, ~f, e1, len, start), qsum_from(~E2, ~g, e2, len, start)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.add_congr(f(e1, start), g(e2, start),
        qsum_from(~E1, ~f, e1, m, 1n+start), qsum_from(~E2, ~g, e2, m, 1n+start),
        heq(e1, e2, start), qsum_from_congr(~E1, ~E2, ~f, ~g, ~heq, e1, e2, m, 1n+start))

def qsum_from_congr_same(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, ~g: @+e: E -> @+i: Nat -> B.Q,
  ~heq: @+e: E -> @+i: Nat -> B.Q.eq(f(e, i), g(e, i)),
  +e: E, +len: Nat, +start: Nat) ->
  B.Q.eq(qsum_from(~E, ~f, e, len, start), qsum_from(~E, ~g, e, len, start)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.add_congr(f(e, start), g(e, start),
        qsum_from(~E, ~f, e, m, 1n+start), qsum_from(~E, ~g, e, m, 1n+start),
        heq(e, start), qsum_from_congr_same(~E, ~f, ~g, ~heq, e, m, 1n+start))

def qsum_from_zero(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q,
  ~hz: @+e: E -> @+i: Nat -> B.Q.eq(f(e, i), B.Q.zero()),
  +e: E, +len: Nat, +start: Nat) ->
  B.Q.eq(qsum_from(~E, ~f, e, len, start), B.Q.zero()):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.eq_trans(B.Q.add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start)), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(f(e, start), B.Q.zero(), qsum_from(~E, ~f, e, m, 1n+start), B.Q.zero(),
          hz(e, start), qsum_from_zero(~E, ~f, ~hz, e, m, 1n+start)),
        B.Q.add_zero_r(B.Q.zero()))

def qsum_from_add(~E1: Data, ~E2: Data, ~f: @+e: E1 -> @+i: Nat -> B.Q, ~g: @+e: E2 -> @+i: Nat -> B.Q,
  +e1: E1, +e2: E2, +len: Nat, +start: Nat) ->
  B.Q.eq(
    qsum_from(~DPair<E1, E2>, ~(+p => +i => B.Q.add(f(DPair.fst(E1, E2, p), i), g(DPair.snd(E1, E2, p), i))), MkDPair{e1, e2}, len, start),
    B.Q.add(qsum_from(~E1, ~f, e1, len, start), qsum_from(~E2, ~g, e2, len, start))):
  match len:
    case 0n: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case 1n+m:
      +ih = qsum_from_add(~E1, ~E2, ~f, ~g, e1, e2, m, 1n+start)
      B.Q.eq_trans(
        B.Q.add(B.Q.add(f(e1, start), g(e2, start)),
          qsum_from(~DPair<E1, E2>, ~(+p => +i => B.Q.add(f(DPair.fst(E1, E2, p), i), g(DPair.snd(E1, E2, p), i))), MkDPair{e1, e2}, m, 1n+start)),
        B.Q.add(B.Q.add(f(e1, start), g(e2, start)), B.Q.add(qsum_from(~E1, ~f, e1, m, 1n+start), qsum_from(~E2, ~g, e2, m, 1n+start))),
        B.Q.add(B.Q.add(f(e1, start), qsum_from(~E1, ~f, e1, m, 1n+start)), B.Q.add(g(e2, start), qsum_from(~E2, ~g, e2, m, 1n+start))),
        B.Q.add_congr(B.Q.add(f(e1, start), g(e2, start)), B.Q.add(f(e1, start), g(e2, start)),
          qsum_from(~DPair<E1, E2>, ~(+p => +i => B.Q.add(f(DPair.fst(E1, E2, p), i), g(DPair.snd(E1, E2, p), i))), MkDPair{e1, e2}, m, 1n+start),
          B.Q.add(qsum_from(~E1, ~f, e1, m, 1n+start), qsum_from(~E2, ~g, e2, m, 1n+start)),
          B.Q.eq_refl(B.Q.add(f(e1, start), g(e2, start))), ih),
        B.Q.add4(f(e1, start), g(e2, start), qsum_from(~E1, ~f, e1, m, 1n+start), qsum_from(~E2, ~g, e2, m, 1n+start)))

def qsum_from_neg(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, +e: E, +len: Nat, +start: Nat) ->
  B.Q.eq(qsum_from(~E, ~(+x => +i => B.Q.neg(f(x, i))), e, len, start), B.Q.neg(qsum_from(~E, ~f, e, len, start))):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.eq_trans(
        B.Q.add(B.Q.neg(f(e, start)), qsum_from(~E, ~(+x => +i => B.Q.neg(f(x, i))), e, m, 1n+start)),
        B.Q.add(B.Q.neg(f(e, start)), B.Q.neg(qsum_from(~E, ~f, e, m, 1n+start))),
        B.Q.neg(B.Q.add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start))),
        B.Q.add_congr(B.Q.neg(f(e, start)), B.Q.neg(f(e, start)),
          qsum_from(~E, ~(+x => +i => B.Q.neg(f(x, i))), e, m, 1n+start),
          B.Q.neg(qsum_from(~E, ~f, e, m, 1n+start)),
          B.Q.eq_refl(B.Q.neg(f(e, start))),
          qsum_from_neg(~E, ~f, e, m, 1n+start)),
        B.Q.eq_sym(B.Q.neg(B.Q.add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start))),
          B.Q.add(B.Q.neg(f(e, start)), B.Q.neg(qsum_from(~E, ~f, e, m, 1n+start))),
          B.Q.neg_add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start))))

def qsum_from_mul_l(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, +c: B.Q, +e: E, +len: Nat, +start: Nat) ->
  B.Q.eq(
    qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))), MkDPair{c, e}, len, start),
    B.Q.mul(c, qsum_from(~E, ~f, e, len, start))):
  match len:
    case 0n: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case 1n+m:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(c, f(e, start)),
          qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))), MkDPair{c, e}, m, 1n+start)),
        B.Q.add(B.Q.mul(c, f(e, start)), B.Q.mul(c, qsum_from(~E, ~f, e, m, 1n+start))),
        B.Q.mul(c, B.Q.add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start))),
        B.Q.add_congr(B.Q.mul(c, f(e, start)), B.Q.mul(c, f(e, start)),
          qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))), MkDPair{c, e}, m, 1n+start),
          B.Q.mul(c, qsum_from(~E, ~f, e, m, 1n+start)),
          B.Q.eq_refl(B.Q.mul(c, f(e, start))),
          qsum_from_mul_l(~E, ~f, c, e, m, 1n+start)),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(f(e, start), qsum_from(~E, ~f, e, m, 1n+start))),
          B.Q.add(B.Q.mul(c, f(e, start)), B.Q.mul(c, qsum_from(~E, ~f, e, m, 1n+start))),
          B.Q.mul_add(c, f(e, start), qsum_from(~E, ~f, e, m, 1n+start))))

def qsum_from_mul_r(~E: Data, ~f: @+e: E -> @+i: Nat -> B.Q, +c: B.Q, +e: E, +len: Nat, +start: Nat) ->
  B.Q.eq(
    qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(f(DPair.snd(B.Q, E, p), i), DPair.fst(B.Q, E, p))), MkDPair{c, e}, len, start),
    B.Q.mul(qsum_from(~E, ~f, e, len, start), c)):
  B.Q.eq_trans(
    qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(f(DPair.snd(B.Q, E, p), i), DPair.fst(B.Q, E, p))), MkDPair{c, e}, len, start),
    qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))), MkDPair{c, e}, len, start),
    B.Q.mul(qsum_from(~E, ~f, e, len, start), c),
    qsum_from_congr_same(~DPair<B.Q, E>,
      ~(+p => +i => B.Q.mul(f(DPair.snd(B.Q, E, p), i), DPair.fst(B.Q, E, p))),
      ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))),
      ~(+p => +i => B.Q.mul_comm(f(DPair.snd(B.Q, E, p), i), DPair.fst(B.Q, E, p))),
      MkDPair{c, e}, len, start),
    B.Q.eq_trans(
      qsum_from(~DPair<B.Q, E>, ~(+p => +i => B.Q.mul(DPair.fst(B.Q, E, p), f(DPair.snd(B.Q, E, p), i))), MkDPair{c, e}, len, start),
      B.Q.mul(c, qsum_from(~E, ~f, e, len, start)),
      B.Q.mul(qsum_from(~E, ~f, e, len, start), c),
      qsum_from_mul_l(~E, ~f, c, e, len, start),
      B.Q.mul_comm(c, qsum_from(~E, ~f, e, len, start))))

def qsum_i(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +i: Nat, +len: Nat, +start: Nat) -> B.Q:
  match len:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.add(f(e, i, start), qsum_i(~E, ~f, e, i, m, 1n+start))

def qsum_j(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +j: Nat, +len: Nat, +start: Nat) -> B.Q:
  match len:
    case 0n: B.Q.zero()
    case 1n+m: B.Q.add(f(e, start, j), qsum_j(~E, ~f, e, j, m, 1n+start))

def qsum_ij(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) -> B.Q:
  match n1:
    case 0n: B.Q.zero()
    case 1n+m1: B.Q.add(qsum_i(~E, ~f, e, s1, n2, s2), qsum_ij(~E, ~f, e, m1, 1n+s1, n2, s2))

def qsum_ji(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) -> B.Q:
  match n2:
    case 0n: B.Q.zero()
    case 1n+m2: B.Q.add(qsum_j(~E, ~f, e, s2, n1, s1), qsum_ji(~E, ~f, e, n1, s1, m2, 1n+s2))

def qsum_ji_zero(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(qsum_ji(~E, ~f, e, 0n, s1, n2, s2), B.Q.zero()):
  match n2:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m2:
      B.Q.eq_trans(B.Q.add(B.Q.zero(), qsum_ji(~E, ~f, e, 0n, s1, m2, 1n+s2)),
        B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.zero(), B.Q.zero(), qsum_ji(~E, ~f, e, 0n, s1, m2, 1n+s2), B.Q.zero(),
          B.Q.eq_refl(B.Q.zero()), qsum_ji_zero(~E, ~f, e, s1, m2, 1n+s2)),
        B.Q.add_zero_r(B.Q.zero()))

def qsum_ji_succ(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +m1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(
    B.Q.add(qsum_i(~E, ~f, e, s1, n2, s2), qsum_ji(~E, ~f, e, m1, 1n+s1, n2, s2)),
    qsum_ji(~E, ~f, e, 1n+m1, s1, n2, s2)):
  match n2:
    case 0n: B.Q.add_zero_r(B.Q.zero())
    case 1n+m2:
      B.Q.eq_trans(
        B.Q.add(B.Q.add(f(e, s1, s2), qsum_i(~E, ~f, e, s1, m2, 1n+s2)),
          B.Q.add(qsum_j(~E, ~f, e, s2, m1, 1n+s1), qsum_ji(~E, ~f, e, m1, 1n+s1, m2, 1n+s2))),
        B.Q.add(B.Q.add(f(e, s1, s2), qsum_j(~E, ~f, e, s2, m1, 1n+s1)),
          B.Q.add(qsum_i(~E, ~f, e, s1, m2, 1n+s2), qsum_ji(~E, ~f, e, m1, 1n+s1, m2, 1n+s2))),
        B.Q.add(B.Q.add(f(e, s1, s2), qsum_j(~E, ~f, e, s2, m1, 1n+s1)),
          qsum_ji(~E, ~f, e, 1n+m1, s1, m2, 1n+s2)),
        B.Q.add4(f(e, s1, s2), qsum_i(~E, ~f, e, s1, m2, 1n+s2),
          qsum_j(~E, ~f, e, s2, m1, 1n+s1), qsum_ji(~E, ~f, e, m1, 1n+s1, m2, 1n+s2)),
        B.Q.add_congr(
          B.Q.add(f(e, s1, s2), qsum_j(~E, ~f, e, s2, m1, 1n+s1)),
          B.Q.add(f(e, s1, s2), qsum_j(~E, ~f, e, s2, m1, 1n+s1)),
          B.Q.add(qsum_i(~E, ~f, e, s1, m2, 1n+s2), qsum_ji(~E, ~f, e, m1, 1n+s1, m2, 1n+s2)),
          qsum_ji(~E, ~f, e, 1n+m1, s1, m2, 1n+s2),
          B.Q.eq_refl(B.Q.add(f(e, s1, s2), qsum_j(~E, ~f, e, s2, m1, 1n+s1))),
          qsum_ji_succ(~E, ~f, e, m1, s1, m2, 1n+s2)))

def qsum_ij_swap(~E: Data, ~f: @+e: E -> @+i: Nat -> @+j: Nat -> B.Q, +e: E, +n1: Nat, +s1: Nat, +n2: Nat, +s2: Nat) ->
  B.Q.eq(qsum_ij(~E, ~f, e, n1, s1, n2, s2), qsum_ji(~E, ~f, e, n1, s1, n2, s2)):
  match n1:
    case 0n: B.Q.eq_sym(qsum_ji(~E, ~f, e, 0n, s1, n2, s2), B.Q.zero(), qsum_ji_zero(~E, ~f, e, s1, n2, s2))
    case 1n+m1:
      B.Q.eq_trans(
        B.Q.add(qsum_i(~E, ~f, e, s1, n2, s2), qsum_ij(~E, ~f, e, m1, 1n+s1, n2, s2)),
        B.Q.add(qsum_i(~E, ~f, e, s1, n2, s2), qsum_ji(~E, ~f, e, m1, 1n+s1, n2, s2)),
        qsum_ji(~E, ~f, e, 1n+m1, s1, n2, s2),
        B.Q.add_congr(qsum_i(~E, ~f, e, s1, n2, s2), qsum_i(~E, ~f, e, s1, n2, s2),
          qsum_ij(~E, ~f, e, m1, 1n+s1, n2, s2), qsum_ji(~E, ~f, e, m1, 1n+s1, n2, s2),
          B.Q.eq_refl(qsum_i(~E, ~f, e, s1, n2, s2)),
          qsum_ij_swap(~E, ~f, e, m1, 1n+s1, n2, s2)),
        qsum_ji_succ(~E, ~f, e, m1, s1, n2, s2))

# ----------------------------------------------------------------------------
# 2. Constructive Linear Algebra over Q (`QVec`, `qdot`, Pivot Elimination,
#    and Orthogonal Dimension Bound `ortho_vectors_le_dim`)
# ----------------------------------------------------------------------------

def QVec() -> Data:
  List<&2, B.Q>

def qvec_len(v: QVec()) -> Nat:
  list_len(B.Q, v)

def qvec_head(v: QVec()) -> B.Q:
  match v:
    case Nil{}: B.Q.zero()
    case Con{x, _}: x

def qvec_tail(v: QVec()) -> QVec():
  match v:
    case Nil{}: Nil{}
    case Con{_, xs}: xs

def qvec_at(v: QVec(), i: Nat) -> B.Q:
  match v i:
    case Nil{} _: B.Q.zero()
    case Con{x, _} 0n: x
    case Con{_, xs} 1n+i1: qvec_at(xs, i1)

def qvec_zero(+d: Nat) -> QVec():
  match d:
    case 0n: Nil{}
    case 1n+d1: Con{B.Q.zero(), qvec_zero(d1)}

def qvec_zero_len(+d: Nat) -> {qvec_len(qvec_zero(d)) == d : Nat}:
  match d:
    case 0n: {==}
    case 1n+d1: Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_zero(d1)), d1, qvec_zero_len(d1))

def qvec_add(u: QVec(), v: QVec()) -> QVec():
  match u v:
    case Nil{} _: Nil{}
    case Con{_, _} Nil{}: Nil{}
    case Con{x, xs} Con{y, ys}: Con{B.Q.add(x, y), qvec_add(xs, ys)}

def qvec_neg(v: QVec()) -> QVec():
  match v:
    case Nil{}: Nil{}
    case Con{x, xs}: Con{B.Q.neg(x), qvec_neg(xs)}

def qvec_sub(u: QVec(), v: QVec()) -> QVec():
  match u v:
    case Nil{} _: Nil{}
    case Con{_, _} Nil{}: Nil{}
    case Con{x, xs} Con{y, ys}: Con{B.Q.sub(x, y), qvec_sub(xs, ys)}

def qvec_scale(+c: B.Q, v: QVec()) -> QVec():
  match v:
    case Nil{}: Nil{}
    case Con{x, xs}: Con{B.Q.mul(c, x), qvec_scale(c, xs)}

def qvec_scale_len(+c: B.Q, +v: QVec()) -> {qvec_len(qvec_scale(c, v)) == qvec_len(v) : Nat}:
  match v:
    case Nil{}: {==}
    case Con{_, xs}: Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_scale(c, xs)), qvec_len(xs), qvec_scale_len(c, xs))

def qvec_neg_len(+v: QVec()) -> {qvec_len(qvec_neg(v)) == qvec_len(v) : Nat}:
  match v:
    case Nil{}: {==}
    case Con{_, xs}: Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_neg(xs)), qvec_len(xs), qvec_neg_len(xs))

def qvec_add_len(+u: QVec(), +v: QVec(), h: {qvec_len(u) == qvec_len(v) : Nat}) -> {qvec_len(qvec_add(u, v)) == qvec_len(u) : Nat}:
  match u v h:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, ys} h0: B.Empty.elim({0n == 0n : Nat}, N.nat_zero_ne_succ(qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0: B.Empty.elim({0n == 1n+qvec_len(xs) : Nat}, N.nat_succ_ne_zero(qvec_len(xs), h0))
    case Con{_, xs} Con{_, ys} h1:
      Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_add(xs, ys)), qvec_len(xs),
        qvec_add_len(xs, ys, N.nat_succ_inj(qvec_len(xs), qvec_len(ys), h1)))

def qvec_sub_len(+u: QVec(), +v: QVec(), h: {qvec_len(u) == qvec_len(v) : Nat}) -> {qvec_len(qvec_sub(u, v)) == qvec_len(u) : Nat}:
  match u v h:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, ys} h0: B.Empty.elim({0n == 0n : Nat}, N.nat_zero_ne_succ(qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0: B.Empty.elim({0n == 1n+qvec_len(xs) : Nat}, N.nat_succ_ne_zero(qvec_len(xs), h0))
    case Con{_, xs} Con{_, ys} h1:
      Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_sub(xs, ys)), qvec_len(xs),
        qvec_sub_len(xs, ys, N.nat_succ_inj(qvec_len(xs), qvec_len(ys), h1)))

def qvec_eq(u: QVec(), v: QVec()) -> Data:
  match u v:
    case Nil{} Nil{}: Unit
    case Con{+x, xs} Con{+y, ys}: B.PAnd<&2, &2, B.Q.eq(x, y), qvec_eq(xs, ys)>
    case _ _: Empty

def AllZero(v: QVec()) -> Data:
  match v:
    case Nil{}: Unit
    case Con{+x, xs}: B.PAnd<&2, &2, B.Q.eq(x, B.Q.zero()), AllZero(xs)>

def HasNonZero(v: QVec()) -> Data:
  match v:
    case Nil{}: Empty
    case Con{+x, xs}: B.POr<&2, &2, QNonZero(x), HasNonZero(xs)>

def qvec_eq_refl(+v: QVec()) -> qvec_eq(v, v):
  match v:
    case Nil{}: Unit{}
    case Con{+x, xs}: B.AndIntro{B.Q.eq_refl(x), qvec_eq_refl(xs)}

def qvec_eq_sym(+u: QVec(), +v: QVec(), h: qvec_eq(u, v)) -> qvec_eq(v, u):
  match u v h:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(Empty, e)
    case Con{_, _} Nil{} e: B.Empty.elim(Empty, e)
    case Con{+x, xs} Con{+y, ys} B.AndIntro{hxy, hrest}:
      B.AndIntro{B.Q.eq_sym(x, y, hxy), qvec_eq_sym(xs, ys, hrest)}

def qvec_eq_trans(+u: QVec(), +v: QVec(), +w: QVec(), h1: qvec_eq(u, v), h2: qvec_eq(v, w)) -> qvec_eq(u, w):
  match u v w h1 h2:
    case Nil{} Nil{} Nil{} _ _: Unit{}
    case Nil{} Nil{} Con{_, _} _ e: B.Empty.elim(Empty, e)
    case Nil{} Con{_, _} _ e _: B.Empty.elim(qvec_eq(Nil{}, w), e)
    case Con{_, _} Nil{} _ e _: B.Empty.elim(qvec_eq(u, w), e)
    case Con{_, _} Con{_, _} Nil{} _ e: B.Empty.elim(Empty, e)
    case Con{+x, xs} Con{+y, ys} Con{+z, zs} B.AndIntro{hxy, h1r} B.AndIntro{hyz, h2r}:
      B.AndIntro{B.Q.eq_trans(x, y, z, hxy, hyz), qvec_eq_trans(xs, ys, zs, h1r, h2r)}

def qvec_eq_t3(+a: QVec(), +b: QVec(), +c: QVec(), +d: QVec(),
  h1: qvec_eq(a, b), h2: qvec_eq(b, c), h3: qvec_eq(c, d)) -> qvec_eq(a, d):
  qvec_eq_trans(a, b, d, h1, qvec_eq_trans(b, c, d, h2, h3))

def qvec_eq_len(+u: QVec(), +v: QVec(), h: qvec_eq(u, v)) -> {qvec_len(u) == qvec_len(v) : Nat}:
  match u v h:
    case Nil{} Nil{} _: {==}
    case Nil{} Con{_, ys} e: B.Empty.elim({0n == 1n+qvec_len(ys) : Nat}, e)
    case Con{_, xs} Nil{} e: B.Empty.elim({1n+qvec_len(xs) == 0n : Nat}, e)
    case Con{_, xs} Con{_, ys} B.AndIntro{_, hr}:
      Equal.cong(Nat, Nat, t => 1n+t, qvec_len(xs), qvec_len(ys), qvec_eq_len(xs, ys, hr))

def qvec_all_zero_congr(+u: QVec(), +v: QVec(), heq: qvec_eq(u, v), hz: AllZero(u)) -> AllZero(v):
  match u v heq hz:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} e _: B.Empty.elim(AllZero(v), e)
    case Con{_, _} Nil{} e _: B.Empty.elim(Unit, e)
    case Con{+x, xs} Con{+y, ys} B.AndIntro{hxy, hreq} B.AndIntro{hx0, hrz}:
      B.AndIntro{B.Q.eq_trans(y, x, B.Q.zero(), B.Q.eq_sym(x, y, hxy), hx0), qvec_all_zero_congr(xs, ys, hreq, hrz)}

def all_zero_not_has_nonzero(+v: QVec(), hz: AllZero(v), hnz: HasNonZero(v)) -> Empty:
  match v hz hnz:
    case Nil{} _ e: e
    case Con{+x, _} B.AndIntro{hx0, _} B.OrL{hxnz}: q_nonzero_not_zero(x, hxnz, hx0)
    case Con{_, xs} B.AndIntro{_, hrz} B.OrR{hrnz}: all_zero_not_has_nonzero(xs, hrz, hrnz)

def qvec_zero_all_zero(+d: Nat) -> AllZero(qvec_zero(d)):
  match d:
    case 0n: Unit{}
    case 1n+d1: B.AndIntro{B.Q.eq_refl(B.Q.zero()), qvec_zero_all_zero(d1)}

def qvec_add_congr(+u1: QVec(), +u2: QVec(), +v1: QVec(), +v2: QVec(),
  hu: qvec_eq(u1, u2), hv: qvec_eq(v1, v2)) -> qvec_eq(qvec_add(u1, v1), qvec_add(u2, v2)):
  match u1 u2 v1 v2 hu hv:
    case Nil{} Nil{} Nil{} Nil{} _ _: Unit{}
    case Nil{} Nil{} Con{_, _} Con{_, _} _ _: Unit{}
    case Con{_, _} Con{_, _} Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, _} _ _ e _: B.Empty.elim(qvec_eq(qvec_add(Nil{}, v1), qvec_add(u2, v2)), e)
    case Con{_, _} Nil{} _ _ e _: B.Empty.elim(qvec_eq(qvec_add(u1, v1), qvec_add(Nil{}, v2)), e)
    case _ _ Nil{} Con{_, _} _ e: B.Empty.elim(qvec_eq(qvec_add(u1, Nil{}), qvec_add(u2, v2)), e)
    case _ _ Con{_, _} Nil{} _ e: B.Empty.elim(qvec_eq(qvec_add(u1, v1), qvec_add(u2, Nil{})), e)
    case Con{+x1, xs1} Con{+x2, xs2} Con{+y1, ys1} Con{+y2, ys2} B.AndIntro{hx, hxr} B.AndIntro{hy, hyr}:
      B.AndIntro{B.Q.add_congr(x1, x2, y1, y2, hx, hy), qvec_add_congr(xs1, xs2, ys1, ys2, hxr, hyr)}

def qvec_scale_congr(+c1: B.Q, +c2: B.Q, +u1: QVec(), +u2: QVec(),
  +hc: B.Q.eq(c1, c2), hu: qvec_eq(u1, u2)) -> qvec_eq(qvec_scale(c1, u1), qvec_scale(c2, u2)):
  match u1 u2 hu:
    case Nil{} Nil{} _: Unit{}
    case Nil{} Con{_, _} e: B.Empty.elim(qvec_eq(Nil{}, qvec_scale(c2, u2)), e)
    case Con{_, _} Nil{} e: B.Empty.elim(qvec_eq(qvec_scale(c1, u1), Nil{}), e)
    case Con{+x1, xs1} Con{+x2, xs2} B.AndIntro{hx, hxr}:
      B.AndIntro{B.Q.mul_congr(c1, c2, x1, x2, hc, hx), qvec_scale_congr(c1, c2, xs1, xs2, hc, hxr)}

def qvec_add_comm(+u: QVec(), +v: QVec()) -> qvec_eq(qvec_add(u, v), qvec_add(v, u)):
  match u v:
    case Nil{} Nil{}: Unit{}
    case Nil{} Con{_, _}: Unit{}
    case Con{_, _} Nil{}: Unit{}
    case Con{+x, xs} Con{+y, ys}: B.AndIntro{B.Q.add_comm(x, y), qvec_add_comm(xs, ys)}

def qvec_add_assoc(+u: QVec(), +v: QVec(), +w: QVec()) -> qvec_eq(qvec_add(qvec_add(u, v), w), qvec_add(u, qvec_add(v, w))):
  match u v w:
    case Nil{} _ _: Unit{}
    case Con{_, _} Nil{} _: Unit{}
    case Con{_, _} Con{_, _} Nil{}: Unit{}
    case Con{+x, xs} Con{+y, ys} Con{+z, zs}:
      B.AndIntro{B.Q.add_assoc(x, y, z), qvec_add_assoc(xs, ys, zs)}

def qvec_add_zero_l(+d: Nat, +v: QVec(), hlen: {qvec_len(v) == d : Nat}) -> qvec_eq(qvec_add(qvec_zero(d), v), v):
  match d v hlen:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, xs} h0: B.Empty.elim(qvec_eq(Nil{}, Con{qvec_head(v), xs}), N.nat_succ_ne_zero(qvec_len(xs), h0))
    case 1n+d1 Nil{} h0: B.Empty.elim(qvec_eq(Nil{}, Nil{}), N.nat_zero_ne_succ(d1, h0))
    case 1n+d1 Con{+x, xs} h1:
      B.AndIntro{B.Q.add_zero_l(x), qvec_add_zero_l(d1, xs, N.nat_succ_inj(qvec_len(xs), d1, h1))}

def qvec_add_zero_r(+d: Nat, +v: QVec(), hlen: {qvec_len(v) == d : Nat}) -> qvec_eq(qvec_add(v, qvec_zero(d)), v):
  qvec_eq_trans(qvec_add(v, qvec_zero(d)), qvec_add(qvec_zero(d), v), v,
    qvec_add_comm(v, qvec_zero(d)), qvec_add_zero_l(d, v, hlen))

def qvec_add_all_zero_l(+u: QVec(), +v: QVec(), hlen: {qvec_len(u) == qvec_len(v) : Nat}, hz: AllZero(u)) ->
  qvec_eq(qvec_add(u, v), v):
  match u v hlen hz:
    case Nil{} Nil{} _ _: Unit{}
    case Nil{} Con{_, ys} h0 _: B.Empty.elim(qvec_eq(Nil{}, v), N.nat_zero_ne_succ(qvec_len(ys), h0))
    case Con{_, xs} Nil{} h0 _: B.Empty.elim(qvec_eq(Nil{}, Nil{}), N.nat_succ_ne_zero(qvec_len(xs), h0))
    case Con{+x, xs} Con{+y, ys} h1 B.AndIntro{hx0, hrz}:
      B.AndIntro{
        B.Q.eq_trans(B.Q.add(x, y), B.Q.add(B.Q.zero(), y), y,
          B.Q.add_congr(x, B.Q.zero(), y, y, hx0, B.Q.eq_refl(y)),
          B.Q.add_zero_l(y)),
        qvec_add_all_zero_l(xs, ys, N.nat_succ_inj(qvec_len(xs), qvec_len(ys), h1), hrz)}

def qvec_scale_zero_all_zero(+c: B.Q, +v: QVec(), +hc: B.Q.eq(c, B.Q.zero())) -> AllZero(qvec_scale(c, v)):
  match v:
    case Nil{}: Unit{}
    case Con{+x, xs}:
      B.AndIntro{
        B.Q.eq_trans(B.Q.mul(c, x), B.Q.mul(B.Q.zero(), x), B.Q.zero(),
          B.Q.mul_congr(c, B.Q.zero(), x, x, hc, B.Q.eq_refl(x)),
          B.Q.mul_zero_l(x)),
        qvec_scale_zero_all_zero(c, xs, hc)}

def qvec_scale_add(+c: B.Q, +u: QVec(), +v: QVec()) ->
  qvec_eq(qvec_scale(c, qvec_add(u, v)), qvec_add(qvec_scale(c, u), qvec_scale(c, v))):
  match u v:
    case Nil{} _: Unit{}
    case Con{_, _} Nil{}: Unit{}
    case Con{+x, xs} Con{+y, ys}: B.AndIntro{B.Q.mul_add(c, x, y), qvec_scale_add(c, xs, ys)}

def qvec_scale_sub(+c: B.Q, +u: QVec(), +v: QVec()) ->
  qvec_eq(qvec_scale(c, qvec_sub(u, v)), qvec_sub(qvec_scale(c, u), qvec_scale(c, v))):
  match u v:
    case Nil{} _: Unit{}
    case Con{_, _} Nil{}: Unit{}
    case Con{+x, xs} Con{+y, ys}: B.AndIntro{B.Q.mul_sub(c, x, y), qvec_scale_sub(c, xs, ys)}

def qvec_add_scale(+a: B.Q, +b: B.Q, +v: QVec()) ->
  qvec_eq(qvec_scale(B.Q.add(a, b), v), qvec_add(qvec_scale(a, v), qvec_scale(b, v))):
  match v:
    case Nil{}: Unit{}
    case Con{+x, xs}: B.AndIntro{B.Q.add_mul_r(a, b, x), qvec_add_scale(a, b, xs)}

def qvec_scale_mul(+a: B.Q, +b: B.Q, +v: QVec()) ->
  qvec_eq(qvec_scale(B.Q.mul(a, b), v), qvec_scale(a, qvec_scale(b, v))):
  match v:
    case Nil{}: Unit{}
    case Con{+x, xs}: B.AndIntro{B.Q.mul_assoc(a, b, x), qvec_scale_mul(a, b, xs)}

def qvec_scale_append(+c: B.Q, +xs: QVec(), +ys: QVec()) ->
  {qvec_scale(c, list_append(B.Q, xs, ys)) == list_append(B.Q, qvec_scale(c, xs), qvec_scale(c, ys)) : QVec()}:
  match xs:
    case Nil{}: {==}
    case Con{+x, rest}:
      Equal.cong(QVec(), QVec(), t => Con{B.Q.mul(c, x), t},
        qvec_scale(c, list_append(B.Q, rest, ys)),
        list_append(B.Q, qvec_scale(c, rest), qvec_scale(c, ys)),
        qvec_scale_append(c, rest, ys))

def qvec_has_nonzero_scale(+a: B.Q, +v: QVec(), +ha: QNonZero(a), hnz: HasNonZero(v)) -> HasNonZero(qvec_scale(a, v)):
  match v hnz:
    case Nil{} e: e
    case Con{+x, _} B.OrL{hx}: B.OrL{q_nonzero_mul(a, x, ha, hx)}
    case Con{_, xs} B.OrR{hr}: B.OrR{qvec_has_nonzero_scale(a, xs, ha, hr)}

def has_nonzero_append_split.lift(+x: B.Q, +rest: QVec(), +ys: QVec(),
  r: B.POr<&2, &2, HasNonZero(rest), HasNonZero(ys)>) ->
  B.POr<&2, &2, HasNonZero(Con{x, rest}), HasNonZero(ys)>:
  match r:
    case B.OrL{h1}: B.OrL{B.OrR{h1}}
    case B.OrR{h2}: B.OrR{h2}

def has_nonzero_append_split(+xs: QVec(), +ys: QVec(), hnz: HasNonZero(list_append(B.Q, xs, ys))) ->
  B.POr<&2, &2, HasNonZero(xs), HasNonZero(ys)>:
  match xs hnz:
    case Nil{} hy: B.OrR{hy}
    case Con{_, _} B.OrL{hx}: B.OrL{B.OrL{hx}}
    case Con{+x, rest} B.OrR{hr}: has_nonzero_append_split.lift(x, rest, ys, has_nonzero_append_split(rest, ys, hr))

def has_nonzero_append_l(+xs: QVec(), +ys: QVec(), hx: HasNonZero(xs)) -> HasNonZero(list_append(B.Q, xs, ys)):
  match xs hx:
    case Nil{} e: B.Empty.elim(HasNonZero(ys), e)
    case Con{_, _} B.OrL{h0}: B.OrL{h0}
    case Con{_, rest} B.OrR{hr}: B.OrR{has_nonzero_append_l(rest, ys, hr)}

def has_nonzero_append_r(+xs: QVec(), +ys: QVec(), hy: HasNonZero(ys)) -> HasNonZero(list_append(B.Q, xs, ys)):
  match xs:
    case Nil{}: hy
    case Con{_, rest}: B.OrR{has_nonzero_append_r(rest, ys, hy)}

# --- Inner Product (`qdot`) & Positive-Definiteness over Q ---

def qdot(u: QVec(), v: QVec()) -> B.Q:
  match u v:
    case Nil{} _: B.Q.zero()
    case Con{_, _} Nil{}: B.Q.zero()
    case Con{x, xs} Con{y, ys}: B.Q.add(B.Q.mul(x, y), qdot(xs, ys))

def qdot_comm(+u: QVec(), +v: QVec()) -> B.Q.eq(qdot(u, v), qdot(v, u)):
  match u v:
    case Nil{} Nil{}: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _}: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+x, xs} Con{+y, ys}:
      B.Q.add_congr(B.Q.mul(x, y), B.Q.mul(y, x), qdot(xs, ys), qdot(ys, xs),
        B.Q.mul_comm(x, y), qdot_comm(xs, ys))

def qdot_congr(+u1: QVec(), +u2: QVec(), +v1: QVec(), +v2: QVec(),
  hu: qvec_eq(u1, u2), hv: qvec_eq(v1, v2)) -> B.Q.eq(qdot(u1, v1), qdot(u2, v2)):
  match u1 u2 v1 v2 hu hv:
    case Nil{} Nil{} Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Nil{} Con{_, _} Con{_, _} _ _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Con{_, _} Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Nil{} Con{_, _} _ _ e _: B.Empty.elim(B.Q.eq(B.Q.zero(), qdot(u2, v2)), e)
    case Con{_, _} Nil{} _ _ e _: B.Empty.elim(B.Q.eq(qdot(u1, v1), B.Q.zero()), e)
    case _ _ Nil{} Con{_, _} _ e: B.Empty.elim(B.Q.eq(qdot(u1, Nil{}), qdot(u2, v2)), e)
    case _ _ Con{_, _} Nil{} _ e: B.Empty.elim(B.Q.eq(qdot(u1, v1), qdot(u2, Nil{})), e)
    case Con{+x1, xs1} Con{+x2, xs2} Con{+y1, ys1} Con{+y2, ys2} B.AndIntro{hx, hxr} B.AndIntro{hy, hyr}:
      B.Q.add_congr(B.Q.mul(x1, y1), B.Q.mul(x2, y2), qdot(xs1, ys1), qdot(xs2, ys2),
        B.Q.mul_congr(x1, x2, y1, y2, hx, hy), qdot_congr(xs1, xs2, ys1, ys2, hxr, hyr))

def qdot_all_zero_r(+u: QVec(), +v: QVec(), hv: AllZero(v)) -> B.Q.eq(qdot(u, v), B.Q.zero()):
  match u v hv:
    case Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{+x, xs} Con{+y, ys} B.AndIntro{hy0, hyr}:
      B.Q.eq_trans(B.Q.add(B.Q.mul(x, y), qdot(xs, ys)), B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
        B.Q.add_congr(B.Q.mul(x, y), B.Q.zero(), qdot(xs, ys), B.Q.zero(),
          B.Q.eq_trans(B.Q.mul(x, y), B.Q.mul(x, B.Q.zero()), B.Q.zero(),
            B.Q.mul_congr_r(x, y, B.Q.zero(), hy0), B.Q.mul_zero_r(x)),
          qdot_all_zero_r(xs, ys, hyr)),
        B.Q.add_zero_r(B.Q.zero()))

def qdot_all_zero_l(+u: QVec(), +v: QVec(), hu: AllZero(u)) -> B.Q.eq(qdot(u, v), B.Q.zero()):
  B.Q.eq_trans(qdot(u, v), qdot(v, u), B.Q.zero(), qdot_comm(u, v), qdot_all_zero_r(v, u, hu))

def qdot_add_r(+u: QVec(), +v: QVec(), +w: QVec(), hlen: {qvec_len(v) == qvec_len(w) : Nat}) ->
  B.Q.eq(qdot(u, qvec_add(v, w)), B.Q.add(qdot(u, v), qdot(u, w))):
  match u v w hlen:
    case Nil{} _ _ _: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{_, _} Nil{} Nil{} _: B.Q.eq_sym(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add_zero_r(B.Q.zero()))
    case Con{_, _} Nil{} Con{_, ws} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(B.Q.zero(), qdot(u, w))), N.nat_zero_ne_succ(qvec_len(ws), h0))
    case Con{_, _} Con{_, vs} Nil{} h0: B.Empty.elim(B.Q.eq(B.Q.zero(), B.Q.add(qdot(u, v), B.Q.zero())), N.nat_succ_ne_zero(qvec_len(vs), h0))
    case Con{+x, xs} Con{+y, ys} Con{+z, zs} h1:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(x, B.Q.add(y, z)), qdot(xs, qvec_add(ys, zs))),
        B.Q.add(B.Q.add(B.Q.mul(x, y), B.Q.mul(x, z)), B.Q.add(qdot(xs, ys), qdot(xs, zs))),
        B.Q.add(B.Q.add(B.Q.mul(x, y), qdot(xs, ys)), B.Q.add(B.Q.mul(x, z), qdot(xs, zs))),
        B.Q.add_congr(B.Q.mul(x, B.Q.add(y, z)), B.Q.add(B.Q.mul(x, y), B.Q.mul(x, z)),
          qdot(xs, qvec_add(ys, zs)), B.Q.add(qdot(xs, ys), qdot(xs, zs)),
          B.Q.mul_add(x, y, z), qdot_add_r(xs, ys, zs, N.nat_succ_inj(qvec_len(ys), qvec_len(zs), h1))),
        B.Q.add4(B.Q.mul(x, y), B.Q.mul(x, z), qdot(xs, ys), qdot(xs, zs)))

def qdot_scale_r(+c: B.Q, +u: QVec(), +v: QVec()) -> B.Q.eq(qdot(u, qvec_scale(c, v)), B.Q.mul(c, qdot(u, v))):
  match u v:
    case Nil{} _: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case Con{_, _} Nil{}: B.Q.eq_sym(B.Q.mul(c, B.Q.zero()), B.Q.zero(), B.Q.mul_zero_r(c))
    case Con{+x, xs} Con{+y, ys}:
      +hxy = B.Q.eq_trans(B.Q.mul(x, B.Q.mul(c, y)), B.Q.mul(B.Q.mul(x, c), y), B.Q.mul(c, B.Q.mul(x, y)),
        B.Q.eq_sym(B.Q.mul(B.Q.mul(x, c), y), B.Q.mul(x, B.Q.mul(c, y)), B.Q.mul_assoc(x, c, y)),
        B.Q.eq_trans(B.Q.mul(B.Q.mul(x, c), y), B.Q.mul(B.Q.mul(c, x), y), B.Q.mul(c, B.Q.mul(x, y)),
          B.Q.mul_congr(B.Q.mul(x, c), B.Q.mul(c, x), y, y, B.Q.mul_comm(x, c), B.Q.eq_refl(y)),
          B.Q.mul_assoc(c, x, y)))
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(x, B.Q.mul(c, y)), qdot(xs, qvec_scale(c, ys))),
        B.Q.add(B.Q.mul(c, B.Q.mul(x, y)), B.Q.mul(c, qdot(xs, ys))),
        B.Q.mul(c, B.Q.add(B.Q.mul(x, y), qdot(xs, ys))),
        B.Q.add_congr(B.Q.mul(x, B.Q.mul(c, y)), B.Q.mul(c, B.Q.mul(x, y)),
          qdot(xs, qvec_scale(c, ys)), B.Q.mul(c, qdot(xs, ys)),
          hxy, qdot_scale_r(c, xs, ys)),
        B.Q.eq_sym(B.Q.mul(c, B.Q.add(B.Q.mul(x, y), qdot(xs, ys))),
          B.Q.add(B.Q.mul(c, B.Q.mul(x, y)), B.Q.mul(c, qdot(xs, ys))),
          B.Q.mul_add(c, B.Q.mul(x, y), qdot(xs, ys))))

def qdot_scale_l(+c: B.Q, +u: QVec(), +v: QVec()) -> B.Q.eq(qdot(qvec_scale(c, u), v), B.Q.mul(c, qdot(u, v))):
  B.Q.eq_trans(qdot(qvec_scale(c, u), v), qdot(v, qvec_scale(c, u)), B.Q.mul(c, qdot(u, v)),
    qdot_comm(qvec_scale(c, u), v),
    B.Q.eq_trans(qdot(v, qvec_scale(c, u)), B.Q.mul(c, qdot(v, u)), B.Q.mul(c, qdot(u, v)),
      qdot_scale_r(c, v, u), B.Q.mul_congr_r(c, qdot(v, u), qdot(u, v), qdot_comm(v, u))))

def qdot_neg_r(+u: QVec(), +v: QVec()) -> B.Q.eq(qdot(u, qvec_neg(v)), B.Q.neg(qdot(u, v))):
  match u v:
    case Nil{} _: B.Q.eq_refl(B.Q.zero())
    case Con{_, _} Nil{}: B.Q.eq_refl(B.Q.zero())
    case Con{+x, xs} Con{+y, ys}:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(x, B.Q.neg(y)), qdot(xs, qvec_neg(ys))),
        B.Q.add(B.Q.neg(B.Q.mul(x, y)), B.Q.neg(qdot(xs, ys))),
        B.Q.neg(B.Q.add(B.Q.mul(x, y), qdot(xs, ys))),
        B.Q.add_congr(B.Q.mul(x, B.Q.neg(y)), B.Q.neg(B.Q.mul(x, y)),
          qdot(xs, qvec_neg(ys)), B.Q.neg(qdot(xs, ys)),
          B.Q.mul_neg_r(x, y), qdot_neg_r(xs, ys)),
        B.Q.eq_sym(B.Q.neg(B.Q.add(B.Q.mul(x, y), qdot(xs, ys))),
          B.Q.add(B.Q.neg(B.Q.mul(x, y)), B.Q.neg(qdot(xs, ys))),
          B.Q.neg_add(B.Q.mul(x, y), qdot(xs, ys))))

def qdot_neg_l(+u: QVec(), +v: QVec()) -> B.Q.eq(qdot(qvec_neg(u), v), B.Q.neg(qdot(u, v))):
  B.Q.eq_trans(qdot(qvec_neg(u), v), qdot(v, qvec_neg(u)), B.Q.neg(qdot(u, v)),
    qdot_comm(qvec_neg(u), v),
    B.Q.eq_trans(qdot(v, qvec_neg(u)), B.Q.neg(qdot(v, u)), B.Q.neg(qdot(u, v)),
      qdot_neg_r(v, u), B.Q.neg_congr(qdot(v, u), qdot(u, v), qdot_comm(v, u))))

def qdot_append(+u1: QVec(), +u2: QVec(), +v1: QVec(), +v2: QVec(), hlen: {qvec_len(u1) == qvec_len(v1) : Nat}) ->
  B.Q.eq(qdot(list_append(B.Q, u1, u2), list_append(B.Q, v1, v2)), B.Q.add(qdot(u1, v1), qdot(u2, v2))):
  match u1 v1 hlen:
    case Nil{} Nil{} _: B.Q.eq_sym(B.Q.add(B.Q.zero(), qdot(u2, v2)), qdot(u2, v2), B.Q.add_zero_l(qdot(u2, v2)))
    case Nil{} Con{_, vs1} h0: B.Empty.elim(B.Q.eq(qdot(u2, list_append(B.Q, v1, v2)), B.Q.add(B.Q.zero(), qdot(u2, v2))), N.nat_zero_ne_succ(qvec_len(vs1), h0))
    case Con{_, us1} Nil{} h0: B.Empty.elim(B.Q.eq(qdot(list_append(B.Q, u1, u2), v2), B.Q.add(B.Q.zero(), qdot(u2, v2))), N.nat_succ_ne_zero(qvec_len(us1), h0))
    case Con{+x, xs} Con{+y, ys} h1:
      B.Q.eq_trans(
        B.Q.add(B.Q.mul(x, y), qdot(list_append(B.Q, xs, u2), list_append(B.Q, ys, v2))),
        B.Q.add(B.Q.mul(x, y), B.Q.add(qdot(xs, ys), qdot(u2, v2))),
        B.Q.add(B.Q.add(B.Q.mul(x, y), qdot(xs, ys)), qdot(u2, v2)),
        B.Q.add_congr(B.Q.mul(x, y), B.Q.mul(x, y),
          qdot(list_append(B.Q, xs, u2), list_append(B.Q, ys, v2)),
          B.Q.add(qdot(xs, ys), qdot(u2, v2)),
          B.Q.eq_refl(B.Q.mul(x, y)),
          qdot_append(xs, u2, ys, v2, N.nat_succ_inj(qvec_len(xs), qvec_len(ys), h1))),
        B.Q.eq_sym(B.Q.add(B.Q.add(B.Q.mul(x, y), qdot(xs, ys)), qdot(u2, v2)),
          B.Q.add(B.Q.mul(x, y), B.Q.add(qdot(xs, ys), qdot(u2, v2))),
          B.Q.add_assoc(B.Q.mul(x, y), qdot(xs, ys), qdot(u2, v2))))

# Inner-product nonnegativity: `qdot(v, v) >= 0` for every rational vector `v`.
def qdot_self_nonneg(+v: QVec()) -> B.Q.nonneg(qdot(v, v)):
  match v:
    case Nil{}: B.Q.nonneg_zero()
    case Con{+x, xs}: B.Q.add_nonneg(B.Q.sq(x), qdot(xs, xs), B.Q.sq_nonneg(x), qdot_self_nonneg(xs))

# Positive-definiteness: `qdot(v, v) == 0` implies every entry of `v` is `0`!
def qdot_self_zero_imp_all_zero(+v: QVec(), +h: B.Q.eq(qdot(v, v), B.Q.zero())) -> AllZero(v):
  match v h:
    case Nil{} _: Unit{}
    case Con{+x, xs} +hc:
      +hxsq = B.Q.add_nonneg_eq_zero_left(B.Q.sq(x), qdot(xs, xs), B.Q.sq_nonneg(x), qdot_self_nonneg(xs), hc)
      +hr0 = B.Q.add_nonneg_eq_zero_right(B.Q.sq(x), qdot(xs, xs), B.Q.sq_nonneg(x), qdot_self_nonneg(xs), hc)
      B.AndIntro{q_sq_zero_imp_zero(x, hxsq), qdot_self_zero_imp_all_zero(xs, hr0)}

def qdot_self_pos_of_has_nonzero(+v: QVec(), hnz: HasNonZero(v)) -> B.Q.pos(qdot(v, v)):
  match v hnz:
    case Nil{} e: B.Empty.elim(B.Q.pos(B.Q.zero()), e)
    case Con{+x, xs} B.OrL{hx}: B.Q.pos_add_nonneg(B.Q.sq(x), qdot(xs, xs), hx, qdot_self_nonneg(xs))
    case Con{+x, xs} B.OrR{hr}: B.Q.nonneg_add_pos(B.Q.sq(x), qdot(xs, xs), B.Q.sq_nonneg(x), qdot_self_pos_of_has_nonzero(xs, hr))

def qdot_term(+p: DPair<QVec(), QVec()>, +k: Nat) -> B.Q:
  match p:
    case MkDPair{u, v}: B.Q.mul(qvec_at(u, k), qvec_at(v, k))

def qdot_sum_shift(+x: B.Q, +xs: QVec(), +y: B.Q, +ys: QVec(), +len: Nat, +start: Nat) ->
  B.Q.eq(
    qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Con{x, xs}, Con{y, ys}}, len, 1n+start),
    qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{xs, ys}, len, start)):
  match len:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+m:
      B.Q.add_congr(
        B.Q.mul(qvec_at(xs, start), qvec_at(ys, start)),
        B.Q.mul(qvec_at(xs, start), qvec_at(ys, start)),
        qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Con{x, xs}, Con{y, ys}}, m, 1n+(1n+start)),
        qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{xs, ys}, m, 1n+start),
        B.Q.eq_refl(B.Q.mul(qvec_at(xs, start), qvec_at(ys, start))),
        qdot_sum_shift(x, xs, y, ys, m, 1n+start))

def qdot_eq_qsum(+len: Nat, +u: QVec(), +v: QVec(),
  hu: {qvec_len(u) == len : Nat}, hv: {qvec_len(v) == len : Nat}) ->
  B.Q.eq(qdot(u, v), qsum(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{u, v}, len)):
  match len u v hu hv:
    case 0n Nil{} Nil{} _ _: B.Q.eq_refl(B.Q.zero())
    case 0n Con{_, xs} _ hu0 _: B.Empty.elim(B.Q.eq(qdot(u, v), B.Q.zero()), N.nat_succ_ne_zero(qvec_len(xs), hu0))
    case 0n _ Con{_, ys} _ hv0: B.Empty.elim(B.Q.eq(qdot(u, v), B.Q.zero()), N.nat_succ_ne_zero(qvec_len(ys), hv0))
    case 1n+m Nil{} _ hu0 _: B.Empty.elim(B.Q.eq(B.Q.zero(), qsum(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Nil{}, v}, 1n+m)), N.nat_zero_ne_succ(m, hu0))
    case 1n+m _ Nil{} _ hv0: B.Empty.elim(B.Q.eq(qdot(u, Nil{}), qsum(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{u, Nil{}}, 1n+m)), N.nat_zero_ne_succ(m, hv0))
    case 1n+m Con{+x, +xs} Con{+y, +ys} hu1 hv1:
      +ih = qdot_eq_qsum(m, xs, ys,
        N.nat_succ_inj(qvec_len(xs), m, hu1), N.nat_succ_inj(qvec_len(ys), m, hv1))
      +hsh = B.Q.eq_sym(
        qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Con{x, xs}, Con{y, ys}}, m, 1n),
        qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{xs, ys}, m, 0n),
        qdot_sum_shift(x, xs, y, ys, m, 0n))
      B.Q.add_congr(B.Q.mul(x, y), B.Q.mul(x, y),
        qdot(xs, ys), qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Con{x, xs}, Con{y, ys}}, m, 1n),
        B.Q.eq_refl(B.Q.mul(x, y)),
        B.Q.eq_trans(qdot(xs, ys), qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{xs, ys}, m, 0n),
          qsum_from(~DPair<QVec(), QVec()>, ~qdot_term, MkDPair{Con{x, xs}, Con{y, ys}}, m, 1n), ih, hsh))

# --- Matrix Type (`QMat()`), Column Operations & Linear Combinations ---

def QMat() -> Data:
  List<&2, QVec()>

def mat_col0(M: QMat()) -> QVec():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{qvec_head(row), mat_col0(rest)}

def mat_drop_col0(M: QMat()) -> QMat():
  match M:
    case Nil{}: Nil{}
    case Con{row, rest}: Con{qvec_tail(row), mat_drop_col0(rest)}

def AllLen(d: Nat, vs: QMat()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{+v, rest}: B.PAnd<&2, &2, {qvec_len(v) == d : Nat}, AllLen(d, rest)>

def mat_col0_len(+M: QMat()) -> {qvec_len(mat_col0(M)) == list_len(QVec(), M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, qvec_len(mat_col0(rest)), list_len(QVec(), rest), mat_col0_len(rest))

def mat_drop_col0_len(+M: QMat()) -> {list_len(QVec(), mat_drop_col0(M)) == list_len(QVec(), M) : Nat}:
  match M:
    case Nil{}: {==}
    case Con{_, rest}: Equal.cong(Nat, Nat, t => 1n+t, list_len(QVec(), mat_drop_col0(rest)), list_len(QVec(), rest), mat_drop_col0_len(rest))

def qvec_tail_len(+d1: Nat, +v: QVec(), h: {qvec_len(v) == 1n+d1 : Nat}) -> {qvec_len(qvec_tail(v)) == d1 : Nat}:
  match v h:
    case Nil{} h0: B.Empty.elim({0n == d1 : Nat}, N.nat_zero_ne_succ(d1, h0))
    case Con{_, xs} h1: N.nat_succ_inj(qvec_len(xs), d1, h1)

def mat_drop_col0_all_len(+d1: Nat, +M: QMat(), hall: AllLen(1n+d1, M)) -> AllLen(d1, mat_drop_col0(M)):
  match M hall:
    case Nil{} _: Unit{}
    case Con{+v, rest} B.AndIntro{hv, hr}:
      B.AndIntro{qvec_tail_len(d1, v, hv), mat_drop_col0_all_len(d1, rest, hr)}

def mat_col0_append(+M1: QMat(), +M2: QMat()) ->
  {mat_col0(list_append(QVec(), M1, M2)) == list_append(B.Q, mat_col0(M1), mat_col0(M2)) : QVec()}:
  match M1:
    case Nil{}: {==}
    case Con{+row, rest}:
      Equal.cong(QVec(), QVec(), t => Con{qvec_head(row), t},
        mat_col0(list_append(QVec(), rest, M2)),
        list_append(B.Q, mat_col0(rest), mat_col0(M2)),
        mat_col0_append(rest, M2))

def mat_drop_col0_append(+M1: QMat(), +M2: QMat()) ->
  {mat_drop_col0(list_append(QVec(), M1, M2)) == list_append(QVec(), mat_drop_col0(M1), mat_drop_col0(M2)) : QMat()}:
  match M1:
    case Nil{}: {==}
    case Con{+row, rest}:
      Equal.cong(QMat(), QMat(), t => Con{qvec_tail(row), t},
        mat_drop_col0(list_append(QVec(), rest, M2)),
        list_append(QVec(), mat_drop_col0(rest), mat_drop_col0(M2)),
        mat_drop_col0_append(rest, M2))

def all_len_append(+d: Nat, +M1: QMat(), +M2: QMat(), h1: AllLen(d, M1), h2: AllLen(d, M2)) ->
  AllLen(d, list_append(QVec(), M1, M2)):
  match M1 h1:
    case Nil{} _: h2
    case Con{_, rest} B.AndIntro{hv, hr}: B.AndIntro{hv, all_len_append(d, rest, M2, hr, h2)}

def all_len_split.lift(+d: Nat, +v: QVec(), +rest: QMat(), +M2: QMat(),
  hv: {qvec_len(v) == d : Nat}, r: B.PAnd<&2, &2, AllLen(d, rest), AllLen(d, M2)>) ->
  B.PAnd<&2, &2, AllLen(d, Con{v, rest}), AllLen(d, M2)>:
  match r:
    case B.AndIntro{h1, h2}: B.AndIntro{B.AndIntro{hv, h1}, h2}

def all_len_split(+d: Nat, +M1: QMat(), +M2: QMat(), h: AllLen(d, list_append(QVec(), M1, M2))) ->
  B.PAnd<&2, &2, AllLen(d, M1), AllLen(d, M2)>:
  match M1 h:
    case Nil{} h2: B.AndIntro{Unit{}, h2}
    case Con{+v, rest} B.AndIntro{hv, hr}:
      all_len_split.lift(d, v, rest, M2, hv, all_len_split(d, rest, M2, hr))

def qvec_lincomb(+d: Nat, cs: QVec(), vs: QMat()) -> QVec():
  match cs vs:
    case Nil{} _: qvec_zero(d)
    case Con{_, _} Nil{}: qvec_zero(d)
    case Con{+c, crest} Con{+v, vrest}: qvec_add(qvec_scale(c, v), qvec_lincomb(d, crest, vrest))

def qvec_lincomb_len(+d: Nat, +cs: QVec(), +vs: QMat(), hall: AllLen(d, vs)) ->
  {qvec_len(qvec_lincomb(d, cs, vs)) == d : Nat}:
  match cs vs hall:
    case Nil{} _ _: qvec_zero_len(d)
    case Con{_, _} Nil{} _: qvec_zero_len(d)
    case Con{+c, crest} Con{+v, vrest} B.AndIntro{+hv, hr}:
      +h1 = Equal.trans(Nat, qvec_len(qvec_scale(c, v)), qvec_len(v), d, qvec_scale_len(c, v), hv)
      +h2 = qvec_lincomb_len(d, crest, vrest, hr)
      Equal.trans(Nat,
        qvec_len(qvec_add(qvec_scale(c, v), qvec_lincomb(d, crest, vrest))),
        qvec_len(qvec_scale(c, v)), d,
        qvec_add_len(qvec_scale(c, v), qvec_lincomb(d, crest, vrest),
          Equal.trans(Nat, qvec_len(qvec_scale(c, v)), d, qvec_len(qvec_lincomb(d, crest, vrest)),
            h1, Equal.sym(Nat, qvec_len(qvec_lincomb(d, crest, vrest)), d, h2))),
        h1)

def qvec_lincomb_succ(+d1: Nat, +cs: QVec(), +vs: QMat(),
  hlen: {qvec_len(cs) == list_len(QVec(), vs) : Nat},
  hall: AllLen(1n+d1, vs)) ->
  {qvec_lincomb(1n+d1, cs, vs) == Con{qdot(cs, mat_col0(vs)), qvec_lincomb(d1, cs, mat_drop_col0(vs))} : QVec()}:
  match cs vs hlen hall:
    case Nil{} Nil{} _ _: {==}
    case Nil{} Con{_, vr} h0 _:
      B.Empty.elim({qvec_zero(1n+d1) == Con{B.Q.zero(), qvec_zero(d1)} : QVec()}, N.nat_zero_ne_succ(list_len(QVec(), vr), h0))
    case Con{_, cr} Nil{} h0 _:
      B.Empty.elim({qvec_zero(1n+d1) == Con{B.Q.zero(), qvec_zero(d1)} : QVec()}, N.nat_succ_ne_zero(qvec_len(cr), h0))
    case Con{+c, +cr} Con{Nil{}, +vr} _ B.AndIntro{hv0, _}:
      B.Empty.elim({qvec_lincomb(1n+d1, Con{c, cr}, Con{Nil{}, vr}) == Con{qdot(Con{c, cr}, mat_col0(Con{Nil{}, vr})), qvec_lincomb(d1, Con{c, cr}, mat_drop_col0(Con{Nil{}, vr}))} : QVec()},
        N.nat_zero_ne_succ(d1, hv0))
    case Con{+c, +cr} Con{Con{+a, +w}, +vr} h1 B.AndIntro{_, +hr}:
      +ih = qvec_lincomb_succ(d1, cr, vr, N.nat_succ_inj(qvec_len(cr), list_len(QVec(), vr), h1), hr)
      Equal.cong(QVec(), QVec(), t => qvec_add(Con{B.Q.mul(c, a), qvec_scale(c, w)}, t),
        qvec_lincomb(1n+d1, cr, vr),
        Con{qdot(cr, mat_col0(vr)), qvec_lincomb(d1, cr, mat_drop_col0(vr))},
        ih)

def qvec_lincomb_append(+d: Nat, +cs1: QVec(), +cs2: QVec(), +vs1: QMat(), +vs2: QMat(),
  hlen: {qvec_len(cs1) == list_len(QVec(), vs1) : Nat},
  h1: AllLen(d, vs1), h2: AllLen(d, vs2)) ->
  qvec_eq(
    qvec_lincomb(d, list_append(B.Q, cs1, cs2), list_append(QVec(), vs1, vs2)),
    qvec_add(qvec_lincomb(d, cs1, vs1), qvec_lincomb(d, cs2, vs2))):
  match cs1 vs1 hlen h1:
    case Nil{} Nil{} _ _:
      qvec_eq_sym(
        qvec_add(qvec_zero(d), qvec_lincomb(d, cs2, vs2)),
        qvec_lincomb(d, cs2, vs2),
        qvec_add_zero_l(d, qvec_lincomb(d, cs2, vs2), qvec_lincomb_len(d, cs2, vs2, h2)))
    case Nil{} Con{_, vr} h0 _:
      B.Empty.elim(qvec_eq(qvec_lincomb(d, cs2, list_append(QVec(), vs1, vs2)), qvec_add(qvec_zero(d), qvec_lincomb(d, cs2, vs2))),
        N.nat_zero_ne_succ(list_len(QVec(), vr), h0))
    case Con{_, cr} Nil{} h0 _:
      B.Empty.elim(qvec_eq(qvec_lincomb(d, list_append(B.Q, cs1, cs2), vs2), qvec_add(qvec_zero(d), qvec_lincomb(d, cs2, vs2))),
        N.nat_succ_ne_zero(qvec_len(cr), h0))
    case Con{+c, +cr} Con{+v, +vr} hlen1 B.AndIntro{_, hr}:
      +ih = qvec_lincomb_append(d, cr, cs2, vr, vs2, N.nat_succ_inj(qvec_len(cr), list_len(QVec(), vr), hlen1), hr, h2)
      qvec_eq_trans(
        qvec_add(qvec_scale(c, v), qvec_lincomb(d, list_append(B.Q, cr, cs2), list_append(QVec(), vr, vs2))),
        qvec_add(qvec_scale(c, v), qvec_add(qvec_lincomb(d, cr, vr), qvec_lincomb(d, cs2, vs2))),
        qvec_add(qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr)), qvec_lincomb(d, cs2, vs2)),
        qvec_add_congr(qvec_scale(c, v), qvec_scale(c, v),
          qvec_lincomb(d, list_append(B.Q, cr, cs2), list_append(QVec(), vr, vs2)),
          qvec_add(qvec_lincomb(d, cr, vr), qvec_lincomb(d, cs2, vs2)),
          qvec_eq_refl(qvec_scale(c, v)), ih),
        qvec_eq_sym(
          qvec_add(qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr)), qvec_lincomb(d, cs2, vs2)),
          qvec_add(qvec_scale(c, v), qvec_add(qvec_lincomb(d, cr, vr), qvec_lincomb(d, cs2, vs2))),
          qvec_add_assoc(qvec_scale(c, v), qvec_lincomb(d, cr, vr), qvec_lincomb(d, cs2, vs2))))

# --- Division-Free Column-0 Pivot Elimination (`lin_dep_gt_dim`) ---

def elim_col0(+a: B.Q, +w: QVec(), vs: QMat()) -> QMat():
  match vs:
    case Nil{}: Nil{}
    case Con{+v, rest}: Con{qvec_sub(qvec_scale(a, qvec_tail(v)), qvec_scale(qvec_head(v), w)), elim_col0(a, w, rest)}

def elim_col0_len(+a: B.Q, +w: QVec(), +vs: QMat()) -> {list_len(QVec(), elim_col0(a, w, vs)) == list_len(QVec(), vs) : Nat}:
  match vs:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, t => 1n+t, list_len(QVec(), elim_col0(a, w, rest)), list_len(QVec(), rest), elim_col0_len(a, w, rest))

def elim_col0_all_len(+d1: Nat, +a: B.Q, +w: QVec(), +vs: QMat(),
  +hw: {qvec_len(w) == d1 : Nat}, hall: AllLen(1n+d1, vs)) -> AllLen(d1, elim_col0(a, w, vs)):
  match vs hall:
    case Nil{} _: Unit{}
    case Con{+v, rest} B.AndIntro{hv, hr}:
      +ht = Equal.trans(Nat, qvec_len(qvec_scale(a, qvec_tail(v))), qvec_len(qvec_tail(v)), d1,
        qvec_scale_len(a, qvec_tail(v)), qvec_tail_len(d1, v, hv))
      +hw2 = Equal.trans(Nat, qvec_len(qvec_scale(qvec_head(v), w)), qvec_len(w), d1,
        qvec_scale_len(qvec_head(v), w), hw)
      +hsub = Equal.trans(Nat,
        qvec_len(qvec_sub(qvec_scale(a, qvec_tail(v)), qvec_scale(qvec_head(v), w))),
        qvec_len(qvec_scale(a, qvec_tail(v))), d1,
        qvec_sub_len(qvec_scale(a, qvec_tail(v)), qvec_scale(qvec_head(v), w),
          Equal.trans(Nat, qvec_len(qvec_scale(a, qvec_tail(v))), d1, qvec_len(qvec_scale(qvec_head(v), w)),
            ht, Equal.sym(Nat, qvec_len(qvec_scale(qvec_head(v), w)), d1, hw2))),
        ht)
      B.AndIntro{hsub, elim_col0_all_len(d1, a, w, rest, hw, hr)}

def qvec_elim_step_scalar(+a: B.Q, +b: B.Q, +c: B.Q, +dr: B.Q, +yi: B.Q, +lri: B.Q, +wi: B.Q) ->
  B.Q.eq(
    B.Q.add(B.Q.add(B.Q.mul(B.Q.mul(a, c), yi), lri), B.Q.mul(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), wi)),
    B.Q.add(B.Q.mul(c, B.Q.sub(B.Q.mul(a, yi), B.Q.mul(b, wi))), B.Q.add(lri, B.Q.mul(B.Q.neg(dr), wi)))):
  +env = {Con{a, Con{b, Con{c, Con{dr, Con{yi, Con{lri, Con{wi, Nil{}}}}}}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QAdd{R.QAdd{R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QV{4}}, R.QV{5}},
      R.QMul{R.QNeg{R.QAdd{R.QMul{R.QV{2}, R.QV{1}}, R.QV{3}}}, R.QV{6}}},
    R.QAdd{R.QMul{R.QV{2}, R.QSub{R.QMul{R.QV{0}, R.QV{4}}, R.QMul{R.QV{1}, R.QV{6}}}},
      R.QAdd{R.QV{5}, R.QMul{R.QNeg{R.QV{3}}, R.QV{6}}}},
    {==})

def qvec_elim_step(+d1: Nat, +a: B.Q, +b: B.Q, +c: B.Q, +dr: B.Q, +y: QVec(), +lr: QVec(), +w: QVec(),
  hy: {qvec_len(y) == d1 : Nat}, hlr: {qvec_len(lr) == d1 : Nat}, hw: {qvec_len(w) == d1 : Nat}) ->
  qvec_eq(
    qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)),
    qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w)))):
  match d1 y lr w hy hlr hw:
    case 0n Nil{} Nil{} Nil{} _ _ _: Unit{}
    case 0n Con{_, ys} _ _ hy0 _ _: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w)))), N.nat_succ_ne_zero(qvec_len(ys), hy0))
    case 0n _ Con{_, lrs} _ _ hlr0 _: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w)))), N.nat_succ_ne_zero(qvec_len(lrs), hlr0))
    case 0n _ _ Con{_, ws} _ _ hw0: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w)))), N.nat_succ_ne_zero(qvec_len(ws), hw0))
    case 1n+m Nil{} _ _ hy0 _ _: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), Nil{}), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, Nil{}), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w)))), N.nat_zero_ne_succ(m, hy0))
    case 1n+m _ Nil{} _ _ hlr0 _: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), Nil{}), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(Nil{}, qvec_scale(B.Q.neg(dr), w)))), N.nat_zero_ne_succ(m, hlr0))
    case 1n+m _ _ Nil{} _ _ hw0: B.Empty.elim(qvec_eq(qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), Nil{})), qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, Nil{}))), qvec_add(lr, qvec_scale(B.Q.neg(dr), Nil{})))), N.nat_zero_ne_succ(m, hw0))
    case 1n+m Con{+yi, ys} Con{+lri, lrs} Con{+wi, ws} hy1 hlr1 hw1:
      B.AndIntro{
        qvec_elim_step_scalar(a, b, c, dr, yi, lri, wi),
        qvec_elim_step(m, a, b, c, dr, ys, lrs, ws,
          N.nat_succ_inj(qvec_len(ys), m, hy1),
          N.nat_succ_inj(qvec_len(lrs), m, hlr1),
          N.nat_succ_inj(qvec_len(ws), m, hw1))}

def qvec_add_zero_scale_zero(+d1: Nat, +w: QVec(), hw: {qvec_len(w) == d1 : Nat}) ->
  qvec_eq(qvec_add(qvec_zero(d1), qvec_scale(B.Q.neg(B.Q.zero()), w)), qvec_zero(d1)):
  match d1 w hw:
    case 0n Nil{} _: Unit{}
    case 0n Con{_, ws} hw0: B.Empty.elim(Unit, N.nat_succ_ne_zero(qvec_len(ws), hw0))
    case 1n+m Nil{} hw0: B.Empty.elim(qvec_eq(Nil{}, qvec_zero(1n+m)), N.nat_zero_ne_succ(m, hw0))
    case 1n+m Con{+wi, ws} hw1:
      B.AndIntro{
        B.Q.eq_trans(B.Q.add(B.Q.zero(), B.Q.mul(B.Q.neg(B.Q.zero()), wi)),
          B.Q.mul(B.Q.neg(B.Q.zero()), wi), B.Q.zero(),
          B.Q.add_zero_l(B.Q.mul(B.Q.neg(B.Q.zero()), wi)),
          B.Q.mul_zero_l(wi)),
        qvec_add_zero_scale_zero(m, ws, N.nat_succ_inj(qvec_len(ws), m, hw1))}

def lincomb_elim_eq(+d1: Nat, +a: B.Q, +w: QVec(), +cs: QVec(), +vs: QMat(),
  +hw: {qvec_len(w) == d1 : Nat},
  hlen: {qvec_len(cs) == list_len(QVec(), vs) : Nat},
  hall: AllLen(1n+d1, vs)) ->
  qvec_eq(
    qvec_add(qvec_lincomb(d1, qvec_scale(a, cs), mat_drop_col0(vs)),
             qvec_scale(B.Q.neg(qdot(cs, mat_col0(vs))), w)),
    qvec_lincomb(d1, cs, elim_col0(a, w, vs))):
  match cs vs hlen hall:
    case Nil{} Nil{} _ _: qvec_add_zero_scale_zero(d1, w, hw)
    case Nil{} Con{_, vr} h0 _:
      B.Empty.elim(qvec_eq(qvec_add(qvec_zero(d1), qvec_scale(B.Q.neg(B.Q.zero()), w)), qvec_zero(d1)),
        N.nat_zero_ne_succ(list_len(QVec(), vr), h0))
    case Con{_, cr} Nil{} h0 _:
      B.Empty.elim(qvec_eq(qvec_add(qvec_zero(d1), qvec_scale(B.Q.neg(B.Q.zero()), w)), qvec_zero(d1)),
        N.nat_succ_ne_zero(qvec_len(cr), h0))
    case Con{+c, +cr} Con{+v, +vr} h1 B.AndIntro{+hv, +hr}:
      +b = qvec_head(v)
      +y = qvec_tail(v)
      +hy = qvec_tail_len(d1, v, hv)
      +lr = qvec_lincomb(d1, qvec_scale(a, cr), mat_drop_col0(vr))
      +hlr = qvec_lincomb_len(d1, qvec_scale(a, cr), mat_drop_col0(vr), mat_drop_col0_all_len(d1, vr, hr))
      +dr = qdot(cr, mat_col0(vr))
      +ih = lincomb_elim_eq(d1, a, w, cr, vr, hw, N.nat_succ_inj(qvec_len(cr), list_len(QVec(), vr), h1), hr)
      +hstep = qvec_elim_step(d1, a, b, c, dr, y, lr, w, hy, hlr, hw)
      +hcongr = qvec_add_congr(
        qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))),
        qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))),
        qvec_add(lr, qvec_scale(B.Q.neg(dr), w)),
        qvec_lincomb(d1, cr, elim_col0(a, w, vr)),
        qvec_eq_refl(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w)))), ih)
      qvec_eq_trans(
        qvec_add(qvec_add(qvec_scale(B.Q.mul(a, c), y), lr), qvec_scale(B.Q.neg(B.Q.add(B.Q.mul(c, b), dr)), w)),
        qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_add(lr, qvec_scale(B.Q.neg(dr), w))),
        qvec_add(qvec_scale(c, qvec_sub(qvec_scale(a, y), qvec_scale(b, w))), qvec_lincomb(d1, cr, elim_col0(a, w, vr))),
        hstep, hcongr)

# Splitting a list `xs` of length `len1 + len2` into `(l, r)` with `l ++ r == xs`
type ListSplit<-xs: QVec(), -n1: Nat, -n2: Nat> is Data:
  MkListSplit{
    l: QVec(),
    r: QVec(),
    hl: {qvec_len(l) == n1 : Nat},
    hr: {qvec_len(r) == n2 : Nat},
    heq: {list_append(B.Q, l, r) == xs : QVec()}
  }

def split_qvec.step(+n1: Nat, +n2: Nat, +x: B.Q, +rest: QVec(), sp: ListSplit<rest, n1, n2>) ->
  ListSplit<Con{x, rest}, 1n+n1, n2>:
  match sp:
    case MkListSplit{l, r, hl, hr, heq}:
      MkListSplit{Con{x, l}, r,
        Equal.cong(Nat, Nat, t => 1n+t, qvec_len(l), n1, hl),
        hr,
        Equal.cong(QVec(), QVec(), t => Con{x, t}, list_append(B.Q, l, r), rest, heq)}

def split_qvec(+n1: Nat, +n2: Nat, +xs: QVec(), hlen: {qvec_len(xs) == Nat.add(n1, n2) : Nat}) ->
  ListSplit<xs, n1, n2>:
  match n1 xs hlen:
    case 0n _ h0: MkListSplit{Nil{}, xs, {==}, h0, {==}}
    case 1n+m1 Nil{} h0:
      B.Empty.elim(ListSplit<Nil{}, 1n+m1, n2>, N.nat_zero_ne_succ(Nat.add(m1, n2), h0))
    case 1n+m1 Con{+x, +rest} h1:
      split_qvec.step(m1, n2, x, rest, split_qvec(m1, n2, rest, N.nat_succ_inj(qvec_len(rest), Nat.add(m1, n2), h1)))

# Pivot search on column 0 of `vs`
type PivotSplit<-vs: QMat()> is Data:
  AllHeadZero{hz: AllZero(mat_col0(vs))}
  FoundPivot{
    left: QMat(),
    piv: QVec(),
    right: QMat(),
    hpiv: QNonZero(qvec_head(piv)),
    heq: {list_append(QVec(), left, Con{piv, right}) == vs : QMat()}
  }

def find_pivot.lift(+v: QVec(), +rest: QMat(), hz0: B.Q.eq(qvec_head(v), B.Q.zero()),
  sp: PivotSplit<rest>) -> PivotSplit<Con{v, rest}>:
  match sp:
    case AllHeadZero{hzr}: AllHeadZero{B.AndIntro{hz0, hzr}}
    case FoundPivot{l, p, r, hp, heq}:
      FoundPivot{Con{v, l}, p, r, hp,
        Equal.cong(QMat(), QMat(), t => Con{v, t}, list_append(QVec(), l, Con{p, r}), rest, heq)}

def find_pivot.step(+v: QVec(), +rest: QMat(),
  dec: B.POr<&2, &2, B.Q.eq(qvec_head(v), B.Q.zero()), QNonZero(qvec_head(v))>,
  rec: PivotSplit<rest>) -> PivotSplit<Con{v, rest}>:
  match dec:
    case B.OrL{hz0}: find_pivot.lift(v, rest, hz0, rec)
    case B.OrR{hnz0}: FoundPivot{Nil{}, v, rest, hnz0, {==}}

def find_pivot(+vs: QMat()) -> PivotSplit<vs>:
  match vs:
    case Nil{}: AllHeadZero{Unit{}}
    case Con{+v, +rest}: find_pivot.step(v, rest, q_eq_zero_or_nonzero(qvec_head(v)), find_pivot(rest))

# Linear dependence witness: `cs` of length `len(vs)`, `HasNonZero(cs)`, `AllZero(lincomb(d, cs, vs))`
type LinDep<-d: Nat, -vs: QMat()> is Data:
  MkLinDep{
    cs: QVec(),
    hlen: {qvec_len(cs) == list_len(QVec(), vs) : Nat},
    hnz: HasNonZero(cs),
    hzero: AllZero(qvec_lincomb(d, cs, vs))
  }

def lin_dep_rew_vs(+d: Nat, +vs1: QMat(), +vs2: QMat(), h: {vs1 == vs2 : QMat()}, ld: LinDep<d, vs1>) -> LinDep<d, vs2>:
  %h : LinDep<d, _>
  ld

def all_zero_rew(+u: QVec(), +v: QVec(), h: {u == v : QVec()}, hz: AllZero(u)) -> AllZero(v):
  %h : AllZero(_)
  hz

def all_len_rew(+d: Nat, +M1: QMat(), +M2: QMat(), h: {M1 == M2 : QMat()}, hall: AllLen(d, M1)) -> AllLen(d, M2):
  %h : AllLen(d, _)
  hall

def nat_lt_succ_inj(+a: Nat, +b: Nat, h: N.NatLt(1n+a, 1n+b)) -> N.NatLt(a, b):
  match h:
    case B.ExIntro{+k, hk}: B.ExIntro{k, N.nat_succ_inj(1n+Nat.add(a, k), b, hk)}

def nat_lt_of_succ_lt(+a: Nat, +b: Nat, h: N.NatLt(1n+a, b)) -> N.NatLt(a, b):
  match h:
    case B.ExIntro{+k, hk}:
      B.ExIntro{1n+k, Equal.trans(Nat, 1n+Nat.add(a, 1n+k), 2n+Nat.add(a, k), b,
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, 1n+k), 1n+Nat.add(a, k), N.nat_add_succ_r(a, k)), hk)}

def lin_dep_gt_dim.head_eq(+a: B.Q, +sl: QVec(), +sr: QVec(), +cl: QVec(), +cr: QVec(), +c_piv: B.Q,
  hl: {qvec_len(sl) == qvec_len(cl) : Nat},
  hc: B.Q.eq(c_piv, B.Q.neg(B.Q.add(qdot(sl, cl), qdot(sr, cr))))) ->
  B.Q.eq(qdot(list_append(B.Q, qvec_scale(a, sl), Con{c_piv, qvec_scale(a, sr)}),
              list_append(B.Q, cl, Con{a, cr})), B.Q.zero()):
  +hdot_app = qdot_append(qvec_scale(a, sl), Con{c_piv, qvec_scale(a, sr)}, cl, Con{a, cr},
    Equal.trans(Nat, qvec_len(qvec_scale(a, sl)), qvec_len(sl), qvec_len(cl), qvec_scale_len(a, sl), hl))
  +d1 = qdot(sl, cl)
  +d2 = qdot(sr, cr)
  +h1 = B.Q.add_congr(
    qdot(qvec_scale(a, sl), cl), B.Q.mul(a, d1),
    B.Q.add(B.Q.mul(c_piv, a), qdot(qvec_scale(a, sr), cr)),
    B.Q.add(B.Q.mul(B.Q.neg(B.Q.add(d1, d2)), a), B.Q.mul(a, d2)),
    qdot_scale_l(a, sl, cl),
    B.Q.add_congr(B.Q.mul(c_piv, a), B.Q.mul(B.Q.neg(B.Q.add(d1, d2)), a),
      qdot(qvec_scale(a, sr), cr), B.Q.mul(a, d2),
      B.Q.mul_congr(c_piv, B.Q.neg(B.Q.add(d1, d2)), a, a, hc, B.Q.eq_refl(a)),
      qdot_scale_l(a, sr, cr)))
  +env = {Con{a, Con{d1, Con{d2, Nil{}}}} : R.QEnv()}
  +hpoly = R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QMul{R.QNeg{R.QAdd{R.QV{1}, R.QV{2}}}, R.QV{0}}, R.QMul{R.QV{0}, R.QV{2}}}},
    R.QC{B.Q.zero()}, {==})
  B.Q.eq_trans(
    qdot(list_append(B.Q, qvec_scale(a, sl), Con{c_piv, qvec_scale(a, sr)}), list_append(B.Q, cl, Con{a, cr})),
    B.Q.add(qdot(qvec_scale(a, sl), cl), B.Q.add(B.Q.mul(c_piv, a), qdot(qvec_scale(a, sr), cr))),
    B.Q.zero(),
    hdot_app,
    B.Q.eq_trans(
      B.Q.add(qdot(qvec_scale(a, sl), cl), B.Q.add(B.Q.mul(c_piv, a), qdot(qvec_scale(a, sr), cr))),
      B.Q.add(B.Q.mul(a, d1), B.Q.add(B.Q.mul(B.Q.neg(B.Q.add(d1, d2)), a), B.Q.mul(a, d2))),
      B.Q.zero(), h1, hpoly))

def qvec_eq_of_eq(+u: QVec(), +v: QVec(), h: {u == v : QVec()}) -> qvec_eq(u, v):
  %h : qvec_eq(u, _)
  qvec_eq_refl(u)

def has_nonzero_rew(+u: QVec(), +v: QVec(), h: {u == v : QVec()}, hnz: HasNonZero(u)) -> HasNonZero(v):
  %h : HasNonZero(_)
  hnz

def lin_dep_gt_dim.nz_pick(+a: B.Q, +c_piv: B.Q, +cs_l: QVec(), +cs_r: QVec(),
  +hpiv: QNonZero(a),
  sp: B.POr<&2, &2, HasNonZero(cs_l), HasNonZero(cs_r)>) ->
  HasNonZero(list_append(B.Q, qvec_scale(a, cs_l), Con{c_piv, qvec_scale(a, cs_r)})):
  match sp:
    case B.OrL{h1}: has_nonzero_append_l(qvec_scale(a, cs_l), Con{c_piv, qvec_scale(a, cs_r)}, qvec_has_nonzero_scale(a, cs_l, hpiv, h1))
    case B.OrR{h2}: has_nonzero_append_r(qvec_scale(a, cs_l), Con{c_piv, qvec_scale(a, cs_r)}, B.OrR{qvec_has_nonzero_scale(a, cs_r, hpiv, h2)})

def lin_dep_gt_dim.pivot_step.go(+d1: Nat, +left: QMat(), +piv: QVec(), +right: QMat(),
  +hpiv: QNonZero(qvec_head(piv)),
  +hleft: AllLen(1n+d1, left), +hpiv_len: {qvec_len(piv) == 1n+d1 : Nat}, +hright: AllLen(1n+d1, right),
  +cs_o: QVec(), +hlen_cs_others: {qvec_len(cs_o) == list_len(QVec(), list_append(QVec(), left, right)) : Nat},
  +hnz_o: HasNonZero(cs_o),
  +hzero_o: AllZero(qvec_lincomb(d1, cs_o, elim_col0(qvec_head(piv), qvec_tail(piv), list_append(QVec(), left, right)))),
  sp: ListSplit<cs_o, list_len(QVec(), left), list_len(QVec(), right)>) ->
  LinDep<1n+d1, list_append(QVec(), left, Con{piv, right})>:
  match sp:
    case MkListSplit{+cs_l, +cs_r, +hl, +hr, +hsplit_eq}:
      +a = qvec_head(piv)
      +w = qvec_tail(piv)
      +hw = qvec_tail_len(d1, piv, hpiv_len)
      +others = list_append(QVec(), left, right)
      +hothers_all = all_len_append(1n+d1, left, right, hleft, hright)
      +c_piv = B.Q.neg(qdot(cs_o, mat_col0(others)))
      +cs_l_s = qvec_scale(a, cs_l)
      +cs_r_s = qvec_scale(a, cs_r)
      +cs = list_append(B.Q, cs_l_s, Con{c_piv, cs_r_s})
      +vs_full = list_append(QVec(), left, Con{piv, right})
      +hall_full = all_len_append(1n+d1, left, Con{piv, right}, hleft, B.AndIntro{hpiv_len, hright})
      # 1. Length of `cs` == Length of `vs_full`
      +hl_s = Equal.trans(Nat, qvec_len(cs_l_s), qvec_len(cs_l), list_len(QVec(), left), qvec_scale_len(a, cs_l), hl)
      +hr_s = Equal.trans(Nat, qvec_len(cs_r_s), qvec_len(cs_r), list_len(QVec(), right), qvec_scale_len(a, cs_r), hr)
      +hlen_cs = Equal.trans(Nat,
        qvec_len(cs),
        Nat.add(qvec_len(cs_l_s), 1n+qvec_len(cs_r_s)),
        list_len(QVec(), vs_full),
        list_len_append(B.Q, cs_l_s, Con{c_piv, cs_r_s}),
        Equal.trans(Nat,
          Nat.add(qvec_len(cs_l_s), 1n+qvec_len(cs_r_s)),
          Nat.add(list_len(QVec(), left), 1n+list_len(QVec(), right)),
          list_len(QVec(), vs_full),
          Equal.trans(Nat,
            Nat.add(qvec_len(cs_l_s), 1n+qvec_len(cs_r_s)),
            Nat.add(list_len(QVec(), left), 1n+qvec_len(cs_r_s)),
            Nat.add(list_len(QVec(), left), 1n+list_len(QVec(), right)),
            Equal.cong(Nat, Nat, t => Nat.add(t, 1n+qvec_len(cs_r_s)), qvec_len(cs_l_s), list_len(QVec(), left), hl_s),
            Equal.cong(Nat, Nat, t => Nat.add(list_len(QVec(), left), 1n+t), qvec_len(cs_r_s), list_len(QVec(), right), hr_s)),
          Equal.sym(Nat, list_len(QVec(), vs_full), Nat.add(list_len(QVec(), left), 1n+list_len(QVec(), right)),
            list_len_append(QVec(), left, Con{piv, right}))))
      # 2. HasNonZero(cs)
      +hnz_app = has_nonzero_rew(cs_o, list_append(B.Q, cs_l, cs_r),
        Equal.sym(QVec(), list_append(B.Q, cs_l, cs_r), cs_o, hsplit_eq), hnz_o)
      +hnz_cs = lin_dep_gt_dim.nz_pick(a, c_piv, cs_l, cs_r, hpiv, has_nonzero_append_split(cs_l, cs_r, hnz_app))
      # 3. Head of lincomb == 0
      +hcol_app = mat_col0_append(left, Con{piv, right})
      +hcol_oth = mat_col0_append(left, right)
      +hl_cl = Equal.trans(Nat, qvec_len(cs_l), list_len(QVec(), left), qvec_len(mat_col0(left)),
        hl, Equal.sym(Nat, qvec_len(mat_col0(left)), list_len(QVec(), left), mat_col0_len(left)))
      +hdot_oth_eq = B.Q.eq_trans(
        qdot(cs_o, mat_col0(others)),
        qdot(list_append(B.Q, cs_l, cs_r), list_append(B.Q, mat_col0(left), mat_col0(right))),
        B.Q.add(qdot(cs_l, mat_col0(left)), qdot(cs_r, mat_col0(right))),
        qdot_congr(cs_o, list_append(B.Q, cs_l, cs_r), mat_col0(others), list_append(B.Q, mat_col0(left), mat_col0(right)),
          qvec_eq_of_eq(cs_o, list_append(B.Q, cs_l, cs_r), Equal.sym(QVec(), list_append(B.Q, cs_l, cs_r), cs_o, hsplit_eq)),
          qvec_eq_of_eq(mat_col0(others), list_append(B.Q, mat_col0(left), mat_col0(right)), hcol_oth)),
        qdot_append(cs_l, cs_r, mat_col0(left), mat_col0(right), hl_cl))
      +hhead0 = B.Q.eq_trans(
        qdot(cs, mat_col0(vs_full)),
        qdot(cs, list_append(B.Q, mat_col0(left), Con{a, mat_col0(right)})),
        B.Q.zero(),
        qdot_congr(cs, cs, mat_col0(vs_full), list_append(B.Q, mat_col0(left), Con{a, mat_col0(right)}),
          qvec_eq_refl(cs),
          qvec_eq_of_eq(mat_col0(vs_full), list_append(B.Q, mat_col0(left), Con{a, mat_col0(right)}), hcol_app)),
        lin_dep_gt_dim.head_eq(a, cs_l, cs_r, mat_col0(left), mat_col0(right), c_piv, hl_cl,
          B.Q.neg_congr(qdot(cs_o, mat_col0(others)), B.Q.add(qdot(cs_l, mat_col0(left)), qdot(cs_r, mat_col0(right))), hdot_oth_eq)))
      # 4. Tail of lincomb == lincomb(cs_o, elim_col0(a, w, others)) == 0
      +hdrop_full = mat_drop_col0_append(left, Con{piv, right})
      +hdrop_oth = mat_drop_col0_append(left, right)
      +hdl = mat_drop_col0_all_len(d1, left, hleft)
      +hdr = mat_drop_col0_all_len(d1, right, hright)
      +hl_dl = Equal.trans(Nat, qvec_len(cs_l_s), list_len(QVec(), left), list_len(QVec(), mat_drop_col0(left)),
        hl_s, Equal.sym(Nat, list_len(QVec(), mat_drop_col0(left)), list_len(QVec(), left), mat_drop_col0_len(left)))
      +ht0 = qvec_eq_of_eq(
        qvec_lincomb(d1, cs, mat_drop_col0(vs_full)),
        qvec_lincomb(d1, cs, list_append(QVec(), mat_drop_col0(left), Con{w, mat_drop_col0(right)})),
        Equal.cong(QMat(), QVec(), t => qvec_lincomb(d1, cs, t),
          mat_drop_col0(vs_full), list_append(QVec(), mat_drop_col0(left), Con{w, mat_drop_col0(right)}), hdrop_full))
      +ht1 = qvec_lincomb_append(d1, cs_l_s, Con{c_piv, cs_r_s}, mat_drop_col0(left), Con{w, mat_drop_col0(right)},
        hl_dl, hdl, B.AndIntro{hw, hdr})
      +L1 = qvec_lincomb(d1, cs_l_s, mat_drop_col0(left))
      +L2 = qvec_lincomb(d1, cs_r_s, mat_drop_col0(right))
      +W0 = qvec_scale(c_piv, w)
      +ht2 = qvec_eq_trans(
        qvec_add(L1, qvec_add(W0, L2)),
        qvec_add(L1, qvec_add(L2, W0)),
        qvec_add(qvec_add(L1, L2), W0),
        qvec_add_congr(L1, L1, qvec_add(W0, L2), qvec_add(L2, W0), qvec_eq_refl(L1), qvec_add_comm(W0, L2)),
        qvec_eq_sym(qvec_add(qvec_add(L1, L2), W0), qvec_add(L1, qvec_add(L2, W0)), qvec_add_assoc(L1, L2, W0)))
      +ht3 = qvec_eq_sym(
        qvec_lincomb(d1, list_append(B.Q, cs_l_s, cs_r_s), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
        qvec_add(L1, L2),
        qvec_lincomb_append(d1, cs_l_s, cs_r_s, mat_drop_col0(left), mat_drop_col0(right), hl_dl, hdl, hdr))
      +hscale_eq = Equal.trans(QVec(),
        list_append(B.Q, cs_l_s, cs_r_s),
        qvec_scale(a, list_append(B.Q, cs_l, cs_r)),
        qvec_scale(a, cs_o),
        Equal.sym(QVec(), qvec_scale(a, list_append(B.Q, cs_l, cs_r)), list_append(B.Q, cs_l_s, cs_r_s), qvec_scale_append(a, cs_l, cs_r)),
        Equal.cong(QVec(), QVec(), t => qvec_scale(a, t), list_append(B.Q, cs_l, cs_r), cs_o, hsplit_eq))
      +hlc_rew = Equal.trans(QVec(),
        qvec_lincomb(d1, list_append(B.Q, cs_l_s, cs_r_s), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
        qvec_lincomb(d1, qvec_scale(a, cs_o), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
        qvec_lincomb(d1, qvec_scale(a, cs_o), mat_drop_col0(others)),
        Equal.cong(QVec(), QVec(), t => qvec_lincomb(d1, t, list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
          list_append(B.Q, cs_l_s, cs_r_s), qvec_scale(a, cs_o), hscale_eq),
        Equal.cong(QMat(), QVec(), t => qvec_lincomb(d1, qvec_scale(a, cs_o), t),
          list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right)), mat_drop_col0(others),
          Equal.sym(QMat(), mat_drop_col0(others), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right)), hdrop_oth)))
      +ht4 = qvec_eq_of_eq(
        qvec_lincomb(d1, list_append(B.Q, cs_l_s, cs_r_s), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
        qvec_lincomb(d1, qvec_scale(a, cs_o), mat_drop_col0(others)), hlc_rew)
      +htail_to_elim = qvec_eq_trans(
        qvec_lincomb(d1, cs, mat_drop_col0(vs_full)),
        qvec_add(qvec_add(L1, L2), W0),
        qvec_lincomb(d1, cs_o, elim_col0(a, w, others)),
        qvec_eq_trans(
          qvec_lincomb(d1, cs, mat_drop_col0(vs_full)),
          qvec_lincomb(d1, cs, list_append(QVec(), mat_drop_col0(left), Con{w, mat_drop_col0(right)})),
          qvec_add(qvec_add(L1, L2), W0), ht0,
          qvec_eq_trans(
            qvec_lincomb(d1, cs, list_append(QVec(), mat_drop_col0(left), Con{w, mat_drop_col0(right)})),
            qvec_add(L1, qvec_add(W0, L2)),
            qvec_add(qvec_add(L1, L2), W0), ht1, ht2)),
        qvec_eq_trans(
          qvec_add(qvec_add(L1, L2), W0),
          qvec_add(qvec_lincomb(d1, qvec_scale(a, cs_o), mat_drop_col0(others)), W0),
          qvec_lincomb(d1, cs_o, elim_col0(a, w, others)),
          qvec_add_congr(qvec_add(L1, L2), qvec_lincomb(d1, qvec_scale(a, cs_o), mat_drop_col0(others)),
            W0, W0,
            qvec_eq_trans(qvec_add(L1, L2),
              qvec_lincomb(d1, list_append(B.Q, cs_l_s, cs_r_s), list_append(QVec(), mat_drop_col0(left), mat_drop_col0(right))),
              qvec_lincomb(d1, qvec_scale(a, cs_o), mat_drop_col0(others)), ht3, ht4),
            qvec_eq_refl(W0)),
          lincomb_elim_eq(d1, a, w, cs_o, others, hw, hlen_cs_others, hothers_all)))
      MkLinDep{cs, hlen_cs, hnz_cs,
        all_zero_rew(Con{qdot(cs, mat_col0(vs_full)), qvec_lincomb(d1, cs, mat_drop_col0(vs_full))},
          qvec_lincomb(1n+d1, cs, vs_full),
          Equal.sym(QVec(), qvec_lincomb(1n+d1, cs, vs_full),
            Con{qdot(cs, mat_col0(vs_full)), qvec_lincomb(d1, cs, mat_drop_col0(vs_full))},
            qvec_lincomb_succ(d1, cs, vs_full, hlen_cs, hall_full)),
          B.AndIntro{hhead0,
            qvec_all_zero_congr(qvec_lincomb(d1, cs_o, elim_col0(a, w, others)),
              qvec_lincomb(d1, cs, mat_drop_col0(vs_full)),
              qvec_eq_sym(qvec_lincomb(d1, cs, mat_drop_col0(vs_full)), qvec_lincomb(d1, cs_o, elim_col0(a, w, others)), htail_to_elim),
              hzero_o)})}

def lin_dep_gt_dim.pivot_step(+d1: Nat, +left: QMat(), +piv: QVec(), +right: QMat(),
  +hpiv: QNonZero(qvec_head(piv)),
  +hleft: AllLen(1n+d1, left), +hpiv_len: {qvec_len(piv) == 1n+d1 : Nat}, +hright: AllLen(1n+d1, right),
  ld_o: LinDep<d1, elim_col0(qvec_head(piv), qvec_tail(piv), list_append(QVec(), left, right))>) ->
  LinDep<1n+d1, list_append(QVec(), left, Con{piv, right})>:
  match ld_o:
    case MkLinDep{+cs_o, +hlen_o, +hnz_o, +hzero_o}:
      +a = qvec_head(piv)
      +w = qvec_tail(piv)
      +others = list_append(QVec(), left, right)
      +hlen_cs_others = Equal.trans(Nat, qvec_len(cs_o), list_len(QVec(), elim_col0(a, w, others)), list_len(QVec(), others),
        hlen_o, elim_col0_len(a, w, others))
      +hlen_cs_sum = Equal.trans(Nat, qvec_len(cs_o), list_len(QVec(), others), Nat.add(list_len(QVec(), left), list_len(QVec(), right)),
        hlen_cs_others, list_len_append(QVec(), left, right))
      lin_dep_gt_dim.pivot_step.go(d1, left, piv, right, hpiv, hleft, hpiv_len, hright,
        cs_o, hlen_cs_others, hnz_o, hzero_o,
        split_qvec(list_len(QVec(), left), list_len(QVec(), right), cs_o, hlen_cs_sum))

def lin_dep_gt_dim.zero_step(+d1: Nat, +vs: QMat(), +hall: AllLen(1n+d1, vs), +hz0: AllZero(mat_col0(vs)),
  ld: LinDep<d1, mat_drop_col0(vs)>) -> LinDep<1n+d1, vs>:
  match ld:
    case MkLinDep{+cs, +hlen_d, +hnz, +hzero_d}:
      +hlen = Equal.trans(Nat, qvec_len(cs), list_len(QVec(), mat_drop_col0(vs)), list_len(QVec(), vs),
        hlen_d, mat_drop_col0_len(vs))
      +hhead0 = qdot_all_zero_r(cs, mat_col0(vs), hz0)
      MkLinDep{cs, hlen, hnz,
        all_zero_rew(Con{qdot(cs, mat_col0(vs)), qvec_lincomb(d1, cs, mat_drop_col0(vs))},
          qvec_lincomb(1n+d1, cs, vs),
          Equal.sym(QVec(), qvec_lincomb(1n+d1, cs, vs),
            Con{qdot(cs, mat_col0(vs)), qvec_lincomb(d1, cs, mat_drop_col0(vs))},
            qvec_lincomb_succ(d1, cs, vs, hlen, hall)),
          B.AndIntro{hhead0, hzero_d})}

def lin_dep_gt_dim.step(+d1: Nat, +vs: QMat(), +hall: AllLen(1n+d1, vs), +hlt: N.NatLt(1n+d1, list_len(QVec(), vs)),
  rec: @+us: QMat() -> AllLen(d1, us) -> N.NatLt(d1, list_len(QVec(), us)) -> LinDep<d1, us>,
  sp: PivotSplit<vs>) -> LinDep<1n+d1, vs>:
  match sp:
    case AllHeadZero{+hz0}:
      +hlt_drop = N.nat_lt_rew_r(d1, list_len(QVec(), vs), list_len(QVec(), mat_drop_col0(vs)),
        Equal.sym(Nat, list_len(QVec(), mat_drop_col0(vs)), list_len(QVec(), vs), mat_drop_col0_len(vs)),
        nat_lt_of_succ_lt(d1, list_len(QVec(), vs), hlt))
      lin_dep_gt_dim.zero_step(d1, vs, hall, hz0, rec(mat_drop_col0(vs), mat_drop_col0_all_len(d1, vs, hall), hlt_drop))
    case FoundPivot{+left, +piv, +right, +hpiv, +heq}:
      +hall_app = all_len_rew(1n+d1, vs, list_append(QVec(), left, Con{piv, right}),
        Equal.sym(QMat(), list_append(QVec(), left, Con{piv, right}), vs, heq), hall)
      +hsp = all_len_split(1n+d1, left, Con{piv, right}, hall_app)
      +hleft = B.PAnd.fst(&2, &2, AllLen(1n+d1, left), AllLen(1n+d1, Con{piv, right}), hsp)
      +hpr = B.PAnd.snd(&2, &2, AllLen(1n+d1, left), AllLen(1n+d1, Con{piv, right}), hsp)
      +hpiv_len = B.PAnd.fst(&2, &2, {qvec_len(piv) == 1n+d1 : Nat}, AllLen(1n+d1, right), hpr)
      +hright = B.PAnd.snd(&2, &2, {qvec_len(piv) == 1n+d1 : Nat}, AllLen(1n+d1, right), hpr)
      +others = list_append(QVec(), left, right)
      +a = qvec_head(piv)
      +w = qvec_tail(piv)
      +hw = qvec_tail_len(d1, piv, hpiv_len)
      +hothers_all = all_len_append(1n+d1, left, right, hleft, hright)
      +helim = elim_col0(a, w, others)
      +hlen_vs_eq = Equal.trans(Nat,
        list_len(QVec(), vs),
        list_len(QVec(), list_append(QVec(), left, Con{piv, right})),
        1n+list_len(QVec(), elim_col0(a, w, others)),
        Equal.cong(QMat(), Nat, t => list_len(QVec(), t), vs, list_append(QVec(), left, Con{piv, right}),
          Equal.sym(QMat(), list_append(QVec(), left, Con{piv, right}), vs, heq)),
        Equal.trans(Nat,
          list_len(QVec(), list_append(QVec(), left, Con{piv, right})),
          Nat.add(list_len(QVec(), left), 1n+list_len(QVec(), right)),
          1n+list_len(QVec(), elim_col0(a, w, others)),
          list_len_append(QVec(), left, Con{piv, right}),
          Equal.trans(Nat,
            Nat.add(list_len(QVec(), left), 1n+list_len(QVec(), right)),
            1n+Nat.add(list_len(QVec(), left), list_len(QVec(), right)),
            1n+list_len(QVec(), elim_col0(a, w, others)),
            N.nat_add_succ_r(list_len(QVec(), left), list_len(QVec(), right)),
            Equal.cong(Nat, Nat, t => 1n+t,
              Nat.add(list_len(QVec(), left), list_len(QVec(), right)),
              list_len(QVec(), elim_col0(a, w, others)),
              Equal.trans(Nat,
                Nat.add(list_len(QVec(), left), list_len(QVec(), right)),
                list_len(QVec(), others),
                list_len(QVec(), elim_col0(a, w, others)),
                Equal.sym(Nat, list_len(QVec(), others), Nat.add(list_len(QVec(), left), list_len(QVec(), right)), list_len_append(QVec(), left, right)),
                Equal.sym(Nat, list_len(QVec(), elim_col0(a, w, others)), list_len(QVec(), others), elim_col0_len(a, w, others)))))))
      +hlt_elim = nat_lt_succ_inj(d1, list_len(QVec(), helim),
        N.nat_lt_rew_r(1n+d1, list_len(QVec(), vs), 1n+list_len(QVec(), helim), hlen_vs_eq, hlt))
      +ld_app = lin_dep_gt_dim.pivot_step(d1, left, piv, right, hpiv, hleft, hpiv_len, hright,
        rec(helim, elim_col0_all_len(d1, a, w, others, hw, hothers_all), hlt_elim))
      lin_dep_rew_vs(1n+d1, list_append(QVec(), left, Con{piv, right}), vs, heq, ld_app)

# CONSTRUCTIVE LINEAR DEPENDENCE:
# Any `k > d` vectors in Q^d admit an explicit non-trivial rational linear
# combination summing to `0`!
def lin_dep_gt_dim(+d: Nat, +vs: QMat(), +hall: AllLen(d, vs), +hlt: N.NatLt(d, list_len(QVec(), vs))) -> LinDep<d, vs>:
  match d hall hlt:
    case 0n hall0 hlt0:
      match vs hall0 hlt0:
        case Nil{} _ h0: B.Empty.elim(LinDep<0n, Nil{}>, N.nat_lt_irrefl(0n, h0))
        case Con{Nil{}, +rest} _ _:
          MkLinDep{
            Con{B.Q.one(), qvec_zero(list_len(QVec(), rest))},
            Equal.cong(Nat, Nat, t => 1n+t, qvec_len(qvec_zero(list_len(QVec(), rest))), list_len(QVec(), rest), qvec_zero_len(list_len(QVec(), rest))),
            B.OrL{B.Q.pos_sq(B.Q.one(), B.Q.pos_one())},
            Unit{}}
        case Con{Con{_, xs}, _} B.AndIntro{hx0, _} _:
          B.Empty.elim(LinDep<0n, vs>, N.nat_succ_ne_zero(qvec_len(xs), hx0))
    case 1n+d1 hall1 hlt1:
      lin_dep_gt_dim.step(d1, vs, hall1, hlt1,
        +us => hu => hl => lin_dep_gt_dim(d1, us, hu, hl),
        find_pivot(vs))

# --- Orthogonal Linear Independence & Pigeonhole Dimension Bound ---

def AllPosNorm(vs: QMat()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{+v, rest}: B.PAnd<&2, &2, B.Q.pos(qdot(v, v)), AllPosNorm(rest)>

def AllOrthoTo(+u: QVec(), vs: QMat()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{+v, rest}: B.PAnd<&2, &2, B.Q.eq(qdot(u, v), B.Q.zero()), AllOrthoTo(u, rest)>

def PairwiseOrtho(vs: QMat()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{+v, rest}: B.PAnd<&2, &2, AllOrthoTo(v, rest), PairwiseOrtho(rest)>

def qdot_lincomb_ortho_zero(+d: Nat, +u: QVec(), +cs: QVec(), +vs: QMat(),
  +hall: AllLen(d, vs), +hortho: AllOrthoTo(u, vs)) ->
  B.Q.eq(qdot(u, qvec_lincomb(d, cs, vs)), B.Q.zero()):
  match cs vs hall hortho:
    case Nil{} _ _ _: qdot_all_zero_r(u, qvec_zero(d), qvec_zero_all_zero(d))
    case Con{_, _} Nil{} _ _: qdot_all_zero_r(u, qvec_zero(d), qvec_zero_all_zero(d))
    case Con{+c, cr} Con{+v, vr} B.AndIntro{+hv, +hvr} B.AndIntro{+huv, +hor}:
      +hlen_eq = Equal.trans(Nat, qvec_len(qvec_scale(c, v)), d, qvec_len(qvec_lincomb(d, cr, vr)),
        Equal.trans(Nat, qvec_len(qvec_scale(c, v)), qvec_len(v), d, qvec_scale_len(c, v), hv),
        Equal.sym(Nat, qvec_len(qvec_lincomb(d, cr, vr)), d, qvec_lincomb_len(d, cr, vr, hvr)))
      +h1 = qdot_add_r(u, qvec_scale(c, v), qvec_lincomb(d, cr, vr), hlen_eq)
      +h2 = B.Q.eq_trans(qdot(u, qvec_scale(c, v)), B.Q.mul(c, qdot(u, v)), B.Q.zero(),
        qdot_scale_r(c, u, v),
        B.Q.eq_trans(B.Q.mul(c, qdot(u, v)), B.Q.mul(c, B.Q.zero()), B.Q.zero(),
          B.Q.mul_congr_r(c, qdot(u, v), B.Q.zero(), huv), B.Q.mul_zero_r(c)))
      +h3 = qdot_lincomb_ortho_zero(d, u, cr, vr, hvr, hor)
      B.Q.eq_trans(
        qdot(u, qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr))),
        B.Q.add(qdot(u, qvec_scale(c, v)), qdot(u, qvec_lincomb(d, cr, vr))),
        B.Q.zero(),
        h1,
        B.Q.eq_trans(
          B.Q.add(qdot(u, qvec_scale(c, v)), qdot(u, qvec_lincomb(d, cr, vr))),
          B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
          B.Q.add_congr(qdot(u, qvec_scale(c, v)), B.Q.zero(), qdot(u, qvec_lincomb(d, cr, vr)), B.Q.zero(), h2, h3),
          B.Q.add_zero_r(B.Q.zero())))

def ortho_lincomb_zero_imp_all_zero(+d: Nat, +cs: QVec(), +vs: QMat(),
  +hlen: {qvec_len(cs) == list_len(QVec(), vs) : Nat},
  +hall: AllLen(d, vs), +hpos: AllPosNorm(vs), +hortho: PairwiseOrtho(vs),
  +hz: AllZero(qvec_lincomb(d, cs, vs))) -> AllZero(cs):
  match cs vs hlen hall hpos hortho hz:
    case Nil{} Nil{} _ _ _ _ _: Unit{}
    case Nil{} Con{_, vr} h0 _ _ _ _: B.Empty.elim(Unit, N.nat_zero_ne_succ(list_len(QVec(), vr), h0))
    case Con{_, cr} Nil{} h0 _ _ _ _: B.Empty.elim(AllZero(cs), N.nat_succ_ne_zero(qvec_len(cr), h0))
    case Con{+c, +cr} Con{+v, +vr} h1 B.AndIntro{+hv, +hvr} B.AndIntro{+hpv, +hpvr} B.AndIntro{+hov, +hovr} hzc:
      +hlen_eq = Equal.trans(Nat, qvec_len(qvec_scale(c, v)), d, qvec_len(qvec_lincomb(d, cr, vr)),
        Equal.trans(Nat, qvec_len(qvec_scale(c, v)), qvec_len(v), d, qvec_scale_len(c, v), hv),
        Equal.sym(Nat, qvec_len(qvec_lincomb(d, cr, vr)), d, qvec_lincomb_len(d, cr, vr, hvr)))
      # Take qdot(v, lincomb) == 0
      +hdot0 = qdot_all_zero_r(v, qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr)), hzc)
      +hsplit = qdot_add_r(v, qvec_scale(c, v), qvec_lincomb(d, cr, vr), hlen_eq)
      +hrest0 = qdot_lincomb_ortho_zero(d, v, cr, vr, hvr, hov)
      +hcvv0 = B.Q.eq_trans(
        B.Q.mul(qdot(v, v), c),
        B.Q.add(B.Q.mul(c, qdot(v, v)), B.Q.zero()),
        B.Q.zero(),
        B.Q.eq_trans(B.Q.mul(qdot(v, v), c), B.Q.mul(c, qdot(v, v)), B.Q.add(B.Q.mul(c, qdot(v, v)), B.Q.zero()),
          B.Q.mul_comm(qdot(v, v), c),
          B.Q.eq_sym(B.Q.add(B.Q.mul(c, qdot(v, v)), B.Q.zero()), B.Q.mul(c, qdot(v, v)), B.Q.add_zero_r(B.Q.mul(c, qdot(v, v))))),
        B.Q.eq_trans(
          B.Q.add(B.Q.mul(c, qdot(v, v)), B.Q.zero()),
          B.Q.add(qdot(v, qvec_scale(c, v)), qdot(v, qvec_lincomb(d, cr, vr))),
          B.Q.zero(),
          B.Q.add_congr(B.Q.mul(c, qdot(v, v)), qdot(v, qvec_scale(c, v)), B.Q.zero(), qdot(v, qvec_lincomb(d, cr, vr)),
            B.Q.eq_sym(qdot(v, qvec_scale(c, v)), B.Q.mul(c, qdot(v, v)), qdot_scale_r(c, v, v)),
            B.Q.eq_sym(qdot(v, qvec_lincomb(d, cr, vr)), B.Q.zero(), hrest0)),
          B.Q.eq_trans(
            B.Q.add(qdot(v, qvec_scale(c, v)), qdot(v, qvec_lincomb(d, cr, vr))),
            qdot(v, qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr))),
            B.Q.zero(),
            B.Q.eq_sym(qdot(v, qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr))),
              B.Q.add(qdot(v, qvec_scale(c, v)), qdot(v, qvec_lincomb(d, cr, vr))), hsplit),
            hdot0)))
      +hc0 = B.Q.mul_pos_eq_zero(qdot(v, v), c, hpv, hcvv0)
      +hrem_z = qvec_all_zero_congr(
        qvec_add(qvec_scale(c, v), qvec_lincomb(d, cr, vr)),
        qvec_lincomb(d, cr, vr),
        qvec_add_all_zero_l(qvec_scale(c, v), qvec_lincomb(d, cr, vr), hlen_eq, qvec_scale_zero_all_zero(c, v, hc0)),
        hzc)
      B.AndIntro{hc0,
        ortho_lincomb_zero_imp_all_zero(d, cr, vr, N.nat_succ_inj(qvec_len(cr), list_len(QVec(), vr), h1), hvr, hpvr, hovr, hrem_z)}

def ortho_vectors_not_gt_dim.go(+d: Nat, +vs: QMat(),
  +hall: AllLen(d, vs), +hpos: AllPosNorm(vs), +hortho: PairwiseOrtho(vs),
  ld: LinDep<d, vs>) -> Empty:
  match ld:
    case MkLinDep{+cs, +hlen, +hnz, +hzero}:
      all_zero_not_has_nonzero(cs, ortho_lincomb_zero_imp_all_zero(d, cs, vs, hlen, hall, hpos, hortho, hzero), hnz)

def ortho_vectors_le_dim.go(+d: Nat, +vs: QMat(),
  +hall: AllLen(d, vs), +hpos: AllPosNorm(vs), +hortho: PairwiseOrtho(vs),
  tri: B.POr<&2, &2, {list_len(QVec(), vs) == d : Nat}, B.POr<&2, &2, N.NatLt(list_len(QVec(), vs), d), N.NatLt(d, list_len(QVec(), vs))>>) ->
  N.NatLe(list_len(QVec(), vs), d):
  match tri:
    case B.OrL{heq}:
      B.ExIntro{0n, Equal.trans(Nat, Nat.add(list_len(QVec(), vs), 0n), list_len(QVec(), vs), d,
        N.nat_add_zero_r(list_len(QVec(), vs)), heq)}
    case B.OrR{B.OrL{hlt}}: N.nat_le_of_lt(list_len(QVec(), vs), d, hlt)
    case B.OrR{B.OrR{hgt}}:
      B.Empty.elim(N.NatLe(list_len(QVec(), vs), d),
        ortho_vectors_not_gt_dim.go(d, vs, hall, hpos, hortho, lin_dep_gt_dim(d, vs, hall, hgt)))

# CONSTRUCTIVE ORTHOGONAL DIMENSION BOUND (Pigeonhole over Q^d):
# Any list `vs` of `k` pairwise orthogonal nonzero vectors in Q^d satisfies `k <= d`!
def ortho_vectors_le_dim(+d: Nat, +vs: QMat(),
  +hall: AllLen(d, vs), +hpos: AllPosNorm(vs), +hortho: PairwiseOrtho(vs)) ->
  N.NatLe(list_len(QVec(), vs), d):
  ortho_vectors_le_dim.go(d, vs, hall, hpos, hortho, N.nat_trichotomy(list_len(QVec(), vs), d))


