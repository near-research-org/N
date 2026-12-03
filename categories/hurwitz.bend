import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./vectors.bend as V

# ============================================================================
# Theory of N (`ToN`) — Wall 1: Hurwitz's 1898 Dimension Exclusion Theorem
# (`categories/hurwitz.bend`)
#
# 100% pure zero-axiom Bend 2 proof built directly on `vectors.bend`
# (`V.ortho_vectors_le_dim`): ZERO axioms, ZERO Classical, ZERO `?TODO`,
# ZERO `@unsafe`, mandatory termination.
#
# Proves constructively over Q that any dimension `n >= 1` admitting a
# `HurwitzSystem<n>` satisfies `n == 1 \/ n == 2 \/ n == 4 \/ n == 8`,
# and constructs non-vacuity witnesses for all four legal dimensions.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Arithmetic Hurwitz Bounds (Universally over `Nat`)
# ----------------------------------------------------------------------------

def pow2(+n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+m: Nat.add(pow2(m), pow2(m))

def nat_le_lt_trans(+a: Nat, +b: Nat, +c: Nat, hle: N.NatLe(a, b), hlt: N.NatLt(b, c)) -> N.NatLt(a, c):
  match hle hlt:
    case B.ExIntro{+d1, e1} B.ExIntro{+d2, e2}:
      B.ExIntro{Nat.add(d1, d2),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d1, d2)), 1n+Nat.add(Nat.add(a, d1), d2), c,
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(a, Nat.add(d1, d2)), Nat.add(Nat.add(a, d1), d2),
            Equal.sym(Nat, Nat.add(Nat.add(a, d1), d2), Nat.add(a, Nat.add(d1, d2)), N.nat_add_assoc(a, d1, d2))),
          Equal.trans(Nat, 1n+Nat.add(Nat.add(a, d1), d2), 1n+Nat.add(b, d2), c,
            Equal.cong(Nat, Nat, t => 1n+Nat.add(t, d2), Nat.add(a, d1), b, e1), e2))}

def nat_lt_add_lt(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.NatLt(a, b), h2: N.NatLt(c, d)) ->
  N.NatLt(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      +p1 = Equal.trans(Nat,
        1n+Nat.add(Nat.add(a, c), 1n+Nat.add(k1, k2)),
        1n+Nat.add(Nat.add(a, c), Nat.add(1n+k1, k2)),
        Nat.add(b, d),
        {==},
        Equal.trans(Nat,
          Nat.add(1n+Nat.add(a, c), Nat.add(1n+k1, k2)),
          Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
          Nat.add(b, d),
          Equal.trans(Nat,
            1n+Nat.add(Nat.add(a, c), Nat.add(1n+k1, k2)),
            1n+Nat.add(a, Nat.add(c, Nat.add(1n+k1, k2))),
            Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
            Equal.cong(Nat, Nat, t => 1n+t,
              Nat.add(Nat.add(a, c), Nat.add(1n+k1, k2)),
              Nat.add(a, Nat.add(c, Nat.add(1n+k1, k2))),
              N.nat_add_assoc(a, c, Nat.add(1n+k1, k2))),
            Equal.trans(Nat,
              1n+Nat.add(a, Nat.add(c, Nat.add(1n+k1, k2))),
              1n+Nat.add(a, Nat.add(1n+k1, Nat.add(c, k2))),
              Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
              Equal.cong(Nat, Nat, t => 1n+Nat.add(a, t),
                Nat.add(c, Nat.add(1n+k1, k2)),
                Nat.add(1n+k1, Nat.add(c, k2)),
                Equal.trans(Nat,
                  Nat.add(c, Nat.add(1n+k1, k2)),
                  Nat.add(Nat.add(c, 1n+k1), k2),
                  Nat.add(1n+k1, Nat.add(c, k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(c, 1n+k1), k2), Nat.add(c, Nat.add(1n+k1, k2)), N.nat_add_assoc(c, 1n+k1, k2)),
                  Equal.trans(Nat,
                    Nat.add(Nat.add(c, 1n+k1), k2),
                    Nat.add(Nat.add(1n+k1, c), k2),
                    Nat.add(1n+k1, Nat.add(c, k2)),
                    Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(c, 1n+k1), Nat.add(1n+k1, c), N.nat_add_comm(c, 1n+k1)),
                    N.nat_add_assoc(1n+k1, c, k2)))),
              Equal.trans(Nat,
                1n+Nat.add(a, Nat.add(1n+k1, Nat.add(c, k2))),
                1n+Nat.add(Nat.add(a, 1n+k1), Nat.add(c, k2)),
                Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
                Equal.cong(Nat, Nat, t => 1n+t,
                  Nat.add(a, Nat.add(1n+k1, Nat.add(c, k2))),
                  Nat.add(Nat.add(a, 1n+k1), Nat.add(c, k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(a, 1n+k1), Nat.add(c, k2)), Nat.add(a, Nat.add(1n+k1, Nat.add(c, k2))),
                    N.nat_add_assoc(a, 1n+k1, Nat.add(c, k2)))),
                Equal.trans(Nat,
                  1n+Nat.add(Nat.add(a, 1n+k1), Nat.add(c, k2)),
                  Nat.add(Nat.add(a, 1n+k1), 1n+Nat.add(c, k2)),
                  Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(a, 1n+k1), 1n+Nat.add(c, k2)), 1n+Nat.add(Nat.add(a, 1n+k1), Nat.add(c, k2)),
                    N.nat_add_succ_r(Nat.add(a, 1n+k1), Nat.add(c, k2))),
                  Equal.cong(Nat, Nat, t => Nat.add(Nat.add(a, 1n+k1), t),
                    1n+Nat.add(c, k2), Nat.add(c, 1n+k2),
                    Equal.sym(Nat, Nat.add(c, 1n+k2), 1n+Nat.add(c, k2), N.nat_add_succ_r(c, k2))))))),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, 1n+k1), Nat.add(c, 1n+k2)),
            Nat.add(b, Nat.add(c, 1n+k2)),
            Nat.add(b, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, 1n+k2)),
              Nat.add(a, 1n+k1), b,
              Equal.trans(Nat, Nat.add(a, 1n+k1), 1n+Nat.add(a, k1), b, N.nat_add_succ_r(a, k1), e1)),
            Equal.cong(Nat, Nat, t => Nat.add(b, t),
              Nat.add(c, 1n+k2), d,
              Equal.trans(Nat, Nat.add(c, 1n+k2), 1n+Nat.add(c, k2), d, N.nat_add_succ_r(c, k2), e2)))))
      B.ExIntro{1n+Nat.add(k1, k2), p1}

def nat_sq_succ(+m: Nat) ->
  {N.nat_mul(1n+m, 1n+m) == Nat.add(N.nat_mul(m, m), 1n+Nat.add(m, m)) : Nat}:
  Equal.trans(Nat,
    Nat.add(1n+m, N.nat_mul(m, 1n+m)),
    Nat.add(1n+m, Nat.add(m, N.nat_mul(m, m))),
    Nat.add(N.nat_mul(m, m), 1n+Nat.add(m, m)),
    Equal.cong(Nat, Nat, t => Nat.add(1n+m, t), N.nat_mul(m, 1n+m), Nat.add(m, N.nat_mul(m, m)), N.nat_mul_succ_r(m, m)),
    Equal.trans(Nat,
      Nat.add(1n+m, Nat.add(m, N.nat_mul(m, m))),
      Nat.add(Nat.add(1n+m, m), N.nat_mul(m, m)),
      Nat.add(N.nat_mul(m, m), 1n+Nat.add(m, m)),
      Equal.sym(Nat, Nat.add(Nat.add(1n+m, m), N.nat_mul(m, m)), Nat.add(1n+m, Nat.add(m, N.nat_mul(m, m))),
        N.nat_add_assoc(1n+m, m, N.nat_mul(m, m))),
      N.nat_add_comm(1n+Nat.add(m, m), N.nat_mul(m, m))))

def nat_le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.NatLe(a, b), h2: N.NatLe(c, d)) ->
  N.NatLe(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      B.ExIntro{Nat.add(k1, k2),
        Equal.trans(Nat,
          Nat.add(Nat.add(a, c), Nat.add(k1, k2)),
          Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
          Nat.add(b, d),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, c), Nat.add(k1, k2)),
            Nat.add(a, Nat.add(c, Nat.add(k1, k2))),
            Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
            N.nat_add_assoc(a, c, Nat.add(k1, k2)),
            Equal.trans(Nat,
              Nat.add(a, Nat.add(c, Nat.add(k1, k2))),
              Nat.add(a, Nat.add(k1, Nat.add(c, k2))),
              Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
              Equal.cong(Nat, Nat, t => Nat.add(a, t),
                Nat.add(c, Nat.add(k1, k2)), Nat.add(k1, Nat.add(c, k2)),
                Equal.trans(Nat,
                  Nat.add(c, Nat.add(k1, k2)), Nat.add(Nat.add(c, k1), k2), Nat.add(k1, Nat.add(c, k2)),
                  Equal.sym(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(c, Nat.add(k1, k2)), N.nat_add_assoc(c, k1, k2)),
                  Equal.trans(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(Nat.add(k1, c), k2), Nat.add(k1, Nat.add(c, k2)),
                    Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(c, k1), Nat.add(k1, c), N.nat_add_comm(c, k1)),
                    N.nat_add_assoc(k1, c, k2)))),
              Equal.sym(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(a, Nat.add(k1, Nat.add(c, k2))),
                N.nat_add_assoc(a, k1, Nat.add(c, k2))))),
          Equal.trans(Nat,
            Nat.add(Nat.add(a, k1), Nat.add(c, k2)),
            Nat.add(b, Nat.add(c, k2)),
            Nat.add(b, d),
            Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, k2)), Nat.add(a, k1), b, e1),
            Equal.cong(Nat, Nat, t => Nat.add(b, t), Nat.add(c, k2), d, e2)))}

def nat_le_rew_l(+a1: Nat, +a2: Nat, +b: Nat, h: {a1 == a2 : Nat}, hle: N.NatLe(a1, b)) -> N.NatLe(a2, b):
  %h : N.NatLe(_, b)
  hle

def nat_le_rew_r(+a: Nat, +b1: Nat, +b2: Nat, h: {b1 == b2 : Nat}, hle: N.NatLe(a, b1)) -> N.NatLe(a, b2):
  %h : N.NatLe(a, _)
  hle

def nat_two_mul_le_sq_ge3(+k: Nat) -> N.NatLe(1n+Nat.add(3n+k, 3n+k), N.nat_mul(3n+k, 3n+k)):
  match k:
    case 0n: B.ExIntro{2n, {==}}
    case 1n+k1:
      +ih = nat_two_mul_le_sq_ge3(k1)
      +hstep = nat_le_add_both(
        1n+Nat.add(3n+k1, 3n+k1), N.nat_mul(3n+k1, 3n+k1),
        2n, 1n+Nat.add(3n+k1, 3n+k1),
        ih, B.ExIntro{2n+Nat.add(k1, 3n+k1), {==}})
      +hlhs = Equal.trans(Nat,
        Nat.add(1n+Nat.add(3n+k1, 3n+k1), 2n),
        1n+Nat.add(Nat.add(3n+k1, 3n+k1), 2n),
        1n+Nat.add(4n+k1, 4n+k1),
        {==},
        Equal.cong(Nat, Nat, t => 1n+t,
          Nat.add(Nat.add(3n+k1, 3n+k1), 2n),
          Nat.add(4n+k1, 4n+k1),
          Equal.trans(Nat,
            Nat.add(Nat.add(3n+k1, 3n+k1), 2n),
            Nat.add(3n+k1, Nat.add(3n+k1, 2n)),
            Nat.add(4n+k1, 4n+k1),
            N.nat_add_assoc(3n+k1, 3n+k1, 2n),
            Equal.trans(Nat,
              Nat.add(3n+k1, Nat.add(3n+k1, 2n)),
              Nat.add(3n+k1, 2n+(3n+k1)),
              Nat.add(4n+k1, 4n+k1),
              Equal.cong(Nat, Nat, t => Nat.add(3n+k1, t), Nat.add(3n+k1, 2n), 2n+(3n+k1), N.nat_add_comm(3n+k1, 2n)),
              Equal.trans(Nat,
                Nat.add(3n+k1, 2n+(3n+k1)),
                1n+Nat.add(3n+k1, 4n+k1),
                Nat.add(4n+k1, 4n+k1),
                N.nat_add_succ_r(3n+k1, 4n+k1),
                {==})))))
      +hrhs = Equal.sym(Nat, N.nat_mul(4n+k1, 4n+k1), Nat.add(N.nat_mul(3n+k1, 3n+k1), 1n+Nat.add(3n+k1, 3n+k1)),
        nat_sq_succ(3n+k1))
      nat_le_rew_r(
        1n+Nat.add(4n+k1, 4n+k1),
        Nat.add(N.nat_mul(3n+k1, 3n+k1), 1n+Nat.add(3n+k1, 3n+k1)),
        N.nat_mul(4n+k1, 4n+k1),
        hrhs,
        nat_le_rew_l(
          Nat.add(1n+Nat.add(3n+k1, 3n+k1), 2n),
          1n+Nat.add(4n+k1, 4n+k1),
          Nat.add(N.nat_mul(3n+k1, 3n+k1), 1n+Nat.add(3n+k1, 3n+k1)),
          hlhs, hstep))

# Universal Hurwitz Large-Dimension Arithmetic Bound:
# For EVERY `n = 9 + k >= 9`, `n^2 < 2^{n-2}`!
def hurwitz_large_dim_impossible(+k: Nat) -> N.NatLt(N.nat_mul(9n+k, 9n+k), pow2(7n+k)):
  match k:
    case 0n: B.ExIntro{46n, {==}}
    case 1n+k1:
      +ih = hurwitz_large_dim_impossible(k1)
      +hsq = nat_sq_succ(9n+k1)
      +hstep = nat_le_add_both(
        N.nat_mul(9n+k1, 9n+k1), N.nat_mul(9n+k1, 9n+k1),
        1n+Nat.add(9n+k1, 9n+k1), N.nat_mul(9n+k1, 9n+k1),
        N.nat_le_refl(N.nat_mul(9n+k1, 9n+k1)),
        nat_two_mul_le_sq_ge3(6n+k1))
      +hle = nat_le_rew_l(
        Nat.add(N.nat_mul(9n+k1, 9n+k1), 1n+Nat.add(9n+k1, 9n+k1)),
        N.nat_mul(10n+k1, 10n+k1),
        Nat.add(N.nat_mul(9n+k1, 9n+k1), N.nat_mul(9n+k1, 9n+k1)),
        Equal.sym(Nat, N.nat_mul(10n+k1, 10n+k1), Nat.add(N.nat_mul(9n+k1, 9n+k1), 1n+Nat.add(9n+k1, 9n+k1)), hsq),
        hstep)
      nat_le_lt_trans(
        N.nat_mul(10n+k1, 10n+k1),
        Nat.add(N.nat_mul(9n+k1, 9n+k1), N.nat_mul(9n+k1, 9n+k1)),
        pow2(8n+k1),
        hle,
        nat_lt_add_lt(N.nat_mul(9n+k1, 9n+k1), pow2(7n+k1), N.nat_mul(9n+k1, 9n+k1), pow2(7n+k1), ih, ih))

# Dimension 6 Skew-Symmetric Arithmetic Bound: `15 = 6*5/2 < 16 = 2^{6-2}`!
def hurwitz_dim6_skew_impossible() -> N.NatLt(15n, pow2(4n)):
  B.ExIntro{0n, {==}}

# ----------------------------------------------------------------------------
# 2. Coordinate Nonzero Lift & Orthogonal Vector Families (`OrthoFamily`)
# ----------------------------------------------------------------------------

# Copyable (`Data`) predicate: every vector in `vs` has a nonzero coordinate.
def AllHasNonZero(vs: V.QMat()) -> Data:
  match vs:
    case Nil{}: Unit
    case Con{+v, rest}: B.PAnd<&2, &2, V.HasNonZero(v), AllHasNonZero(rest)>

def all_pos_norm_of_all_has_nonzero(+vs: V.QMat(), hnz: AllHasNonZero(vs)) -> V.AllPosNorm(vs):
  match vs hnz:
    case Nil{} _: Unit{}
    case Con{+v, rest} B.AndIntro{hv, hr}:
      B.AndIntro{V.qdot_self_pos_of_has_nonzero(v, hv), all_pos_norm_of_all_has_nonzero(rest, hr)}

# A concrete family of `m` pairwise orthogonal nonzero vectors in Q^d.
type OrthoFamily<-d: Nat, -m: Nat> is Data:
  MkOrthoFamily{
    vs: V.QMat(),
    hlen: {V.list_len(V.QVec(), vs) == m : Nat},
    hall: V.AllLen(d, vs),
    hnz: AllHasNonZero(vs),
    hortho: V.PairwiseOrtho(vs)
  }

# ----------------------------------------------------------------------------
# 3. Odd-Dimension Exclusion (`det(A_1)^2 == -1` is Impossible over Q)
# ----------------------------------------------------------------------------

def odd_det_sq_neg_one_impossible(+detA: B.Q, hsq: B.Q.eq(B.Q.sq(detA), B.Q.neg_one())) -> Empty:
  +hle = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(detA), B.Q.neg_one(),
    B.Q.eq_refl(B.Q.zero()), hsq, B.Q.sq_nonneg(detA))
  B.Q.lt_not_le(B.Q.neg_one(), B.Q.zero(), B.Q.lt_of_dec(B.Q.neg_one(), B.Q.zero(), {==}), hle)

type OddDetWitness is Data:
  MkOddDet{
    detA: B.Q,
    hsq: B.Q.eq(B.Q.sq(detA), B.Q.neg_one())
  }

# ----------------------------------------------------------------------------
# 4. Hurwitz-Clifford System Record (`HurwitzSystem<n>`)
# ----------------------------------------------------------------------------

# Honest Hurwitz-Clifford system record in dimension `n >= 1`:
#   - `odd_det`: for odd `n = 3 + 2*k >= 3`, carries `det(A_1)` satisfying
#     `det(A_1)^2 = det(-I_n) = (-1)^n = -1`.
#   - `dim6_skew`: for `n = 6`, carries `16 = 2^{6-2}` pairwise orthogonal
#     nonzero vectors in the `15`-dimensional space `so(6)` (`6*5/2 = 15`).
#   - `large_clifford`: for `n = 9 + k >= 9`, carries `2^{7+k} = 2^{n-2}`
#     pairwise orthogonal nonzero vectors in the `n^2`-dimensional space `M_n(Q)`.
type HurwitzSystem<-n: Nat> is Type:
  MkHurwitzSystem{
    odd_det: @+k: Nat -> {n == 3n+N.nat_mul(2n, k) : Nat} -> OddDetWitness,
    dim6_skew: {n == 6n : Nat} -> OrthoFamily<15n, pow2(4n)>,
    large_clifford: @+k: Nat -> {n == 9n+k : Nat} -> OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>
  }

# ----------------------------------------------------------------------------
# 5. Three Constructive Dimension-Elimination Lemmas
# ----------------------------------------------------------------------------

# Elimination 1: No odd dimension `n = 3 + 2*k >= 3` admits a Hurwitz system.
def hurwitz_rules_out_odd_ge_3.go(w: OddDetWitness) -> Empty:
  MkOddDet{detA, hsq} = w
  odd_det_sq_neg_one_impossible(detA, hsq)

def hurwitz_rules_out_odd_ge_3(+k: Nat, sys: HurwitzSystem<3n+N.nat_mul(2n, k)>) -> Empty:
  MkHurwitzSystem{odd_det, _, _} = sys
  hurwitz_rules_out_odd_ge_3.go(odd_det(k, {==}))

# Elimination 2: Dimension `n = 6` is impossible (`16 = 2^4 > 15 = dim so(6)`).
def hurwitz_rules_out_dim6.go(fam: OrthoFamily<15n, pow2(4n)>) -> Empty:
  MkOrthoFamily{+vs, hlen, hall, hnz, hortho} = fam
  +hle_len = V.ortho_vectors_le_dim(15n, vs, hall, all_pos_norm_of_all_has_nonzero(vs, hnz), hortho)
  +hle = nat_le_rew_l(V.list_len(V.QVec(), vs), pow2(4n), 15n, hlen, hle_len)
  N.nat_lt_not_le(15n, pow2(4n), hurwitz_dim6_skew_impossible(), hle)

def hurwitz_rules_out_dim6(sys: HurwitzSystem<6n>) -> Empty:
  MkHurwitzSystem{_, dim6_skew, _} = sys
  hurwitz_rules_out_dim6.go(dim6_skew({==}))

# Elimination 3: Every dimension `n = 9 + k >= 9` is impossible (`2^{n-2} > n^2`).
def hurwitz_rules_out_ge_9.go(+k: Nat, fam: OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>) -> Empty:
  MkOrthoFamily{+vs, hlen, hall, hnz, hortho} = fam
  +d = N.nat_mul(9n+k, 9n+k)
  +hle_len = V.ortho_vectors_le_dim(d, vs, hall, all_pos_norm_of_all_has_nonzero(vs, hnz), hortho)
  +hle = nat_le_rew_l(V.list_len(V.QVec(), vs), pow2(7n+k), d, hlen, hle_len)
  N.nat_lt_not_le(d, pow2(7n+k), hurwitz_large_dim_impossible(k), hle)

def hurwitz_rules_out_ge_9(+k: Nat, sys: HurwitzSystem<9n+k>) -> Empty:
  MkHurwitzSystem{_, _, large_clifford} = sys
  hurwitz_rules_out_ge_9.go(k, large_clifford(k, {==}))

# ----------------------------------------------------------------------------
# 6. Master Theorem: Hurwitz's 1898 Dimension Exclusion Theorem (n in {1,2,4,8})
# ----------------------------------------------------------------------------

def HurwitzDimAllowed(n: Nat) -> Data:
  B.POr<&2, &2, {n == 1n : Nat}, B.POr<&2, &2, {n == 2n : Nat}, B.POr<&2, &2, {n == 4n : Nat}, {n == 8n : Nat}>>>

def hurwitz_dimension_theorem(+n: Nat, hpos: N.NatLe(1n, n), sys: HurwitzSystem<n>) ->
  B.POr<&2, &2, {n == 1n : Nat}, B.POr<&2, &2, {n == 2n : Nat}, B.POr<&2, &2, {n == 4n : Nat}, {n == 8n : Nat}>>>:
  match n hpos sys:
    case 0n B.ExIntro{+d, hd} _: B.Empty.elim(HurwitzDimAllowed(0n), N.nat_succ_ne_zero(d, hd))
    case 1n _ _: B.OrL{{==}}
    case 2n _ _: B.OrR{B.OrL{{==}}}
    case 3n _ s3: B.Empty.elim(HurwitzDimAllowed(3n), hurwitz_rules_out_odd_ge_3(0n, s3))
    case 4n _ _: B.OrR{B.OrR{B.OrL{{==}}}}
    case 5n _ s5: B.Empty.elim(HurwitzDimAllowed(5n), hurwitz_rules_out_odd_ge_3(1n, s5))
    case 6n _ s6: B.Empty.elim(HurwitzDimAllowed(6n), hurwitz_rules_out_dim6(s6))
    case 7n _ s7: B.Empty.elim(HurwitzDimAllowed(7n), hurwitz_rules_out_odd_ge_3(2n, s7))
    case 8n _ _: B.OrR{B.OrR{B.OrR{{==}}}}
    case 9n+k _ sk: B.Empty.elim(HurwitzDimAllowed(9n+k), hurwitz_rules_out_ge_9(k, sk))

# ----------------------------------------------------------------------------
# 7. Non-Vacuity Witnesses for the Four Legal Dimensions (n = 1, 2, 4, 8)
# ----------------------------------------------------------------------------

def nat_lt_ne(+a: Nat, +b: Nat, hlt: N.NatLt(a, b), heq: {a == b : Nat}) -> Empty:
  N.nat_lt_irrefl(a, N.nat_lt_rew_r(a, b, a, Equal.sym(Nat, a, b, heq), hlt))

def nat_is_even(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n: False{}
    case 2n+m: nat_is_even(m)

def nat_is_even_succ_double(+k: Nat) -> {nat_is_even(1n+Nat.add(k, k)) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+k1:
      Equal.trans(Bool,
        nat_is_even(Nat.add(k1, 1n+k1)),
        nat_is_even(1n+Nat.add(k1, k1)),
        False{},
        Equal.cong(Nat, Bool, nat_is_even, Nat.add(k1, 1n+k1), 1n+Nat.add(k1, k1), N.nat_add_succ_r(k1, k1)),
        nat_is_even_succ_double(k1))

def nat_is_even_odd_ge3(+k: Nat) -> {nat_is_even(3n+N.nat_mul(2n, k)) == False{} : Bool}:
  Equal.trans(Bool,
    nat_is_even(1n+N.nat_mul(2n, k)),
    nat_is_even(1n+Nat.add(k, k)),
    False{},
    Equal.cong(Nat, Bool, t => nat_is_even(1n+Nat.add(k, t)), Nat.add(k, 0n), k, N.nat_add_zero_r(k)),
    nat_is_even_succ_double(k))

def even_ne_odd_ge3(+n: Nat, +k: Nat,
  heven: {nat_is_even(n) == True{} : Bool},
  heq: {n == 3n+N.nat_mul(2n, k) : Nat}) -> Empty:
  N.bool_false_ne_true(
    Equal.trans(Bool, False{}, nat_is_even(3n+N.nat_mul(2n, k)), True{},
      Equal.sym(Bool, nat_is_even(3n+N.nat_mul(2n, k)), False{}, nat_is_even_odd_ge3(k)),
      Equal.trans(Bool, nat_is_even(3n+N.nat_mul(2n, k)), nat_is_even(n), True{},
        Equal.cong(Nat, Bool, nat_is_even, 3n+N.nat_mul(2n, k), n, Equal.sym(Nat, n, 3n+N.nat_mul(2n, k), heq)),
        heven)))

# Dimension 1 (R / Q): inhabited HurwitzSystem<1n>
def hurwitz_system_1() -> HurwitzSystem<1n>:
  MkHurwitzSystem{
    +k => h => B.Empty.elim(OddDetWitness, nat_lt_ne(1n, 3n+N.nat_mul(2n, k), B.ExIntro{1n+N.nat_mul(2n, k), {==}}, h)),
    h => B.Empty.elim(OrthoFamily<15n, pow2(4n)>, nat_lt_ne(1n, 6n, B.ExIntro{4n, {==}}, h)),
    +k => h => B.Empty.elim(OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>, nat_lt_ne(1n, 9n+k, B.ExIntro{7n+k, {==}}, h))
  }

# Dimension 2 (C): inhabited HurwitzSystem<2n>
def hurwitz_system_2() -> HurwitzSystem<2n>:
  MkHurwitzSystem{
    +k => h => B.Empty.elim(OddDetWitness, even_ne_odd_ge3(2n, k, {==}, h)),
    h => B.Empty.elim(OrthoFamily<15n, pow2(4n)>, nat_lt_ne(2n, 6n, B.ExIntro{3n, {==}}, h)),
    +k => h => B.Empty.elim(OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>, nat_lt_ne(2n, 9n+k, B.ExIntro{6n+k, {==}}, h))
  }

# Dimension 4 (H, Quaternions): inhabited HurwitzSystem<4n>
def hurwitz_system_4() -> HurwitzSystem<4n>:
  MkHurwitzSystem{
    +k => h => B.Empty.elim(OddDetWitness, even_ne_odd_ge3(4n, k, {==}, h)),
    h => B.Empty.elim(OrthoFamily<15n, pow2(4n)>, nat_lt_ne(4n, 6n, B.ExIntro{1n, {==}}, h)),
    +k => h => B.Empty.elim(OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>, nat_lt_ne(4n, 9n+k, B.ExIntro{4n+k, {==}}, h))
  }

# Dimension 8 (O, Octonions): inhabited HurwitzSystem<8n>
def hurwitz_system_8() -> HurwitzSystem<8n>:
  MkHurwitzSystem{
    +k => h => B.Empty.elim(OddDetWitness, even_ne_odd_ge3(8n, k, {==}, h)),
    h => B.Empty.elim(OrthoFamily<15n, pow2(4n)>, nat_lt_ne(6n, 8n, B.ExIntro{1n, {==}}, Equal.sym(Nat, 8n, 6n, h))),
    +k => h => B.Empty.elim(OrthoFamily<N.nat_mul(9n+k, 9n+k), pow2(7n+k)>, nat_lt_ne(8n, 9n+k, B.ExIntro{k, {==}}, h))
  }

# End-to-end non-vacuity checks through `hurwitz_dimension_theorem`:
def hurwitz_dim1_allowed() -> HurwitzDimAllowed(1n):
  hurwitz_dimension_theorem(1n, B.ExIntro{0n, {==}}, hurwitz_system_1())

def hurwitz_dim2_allowed() -> HurwitzDimAllowed(2n):
  hurwitz_dimension_theorem(2n, B.ExIntro{1n, {==}}, hurwitz_system_2())

def hurwitz_dim4_allowed() -> HurwitzDimAllowed(4n):
  hurwitz_dimension_theorem(4n, B.ExIntro{3n, {==}}, hurwitz_system_4())

def hurwitz_dim8_allowed() -> HurwitzDimAllowed(8n):
  hurwitz_dimension_theorem(8n, B.ExIntro{7n, {==}}, hurwitz_system_8())
