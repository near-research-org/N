import Base
import ../categories/rationals.bend as B
import ../categories/polynomials.bend as R
import ../categories/naturals.bend as N
import ../categories/wallets.bend as W
import ../categories/padic_valuations.bend as PV

# ============================================================================
# Theory of N (`ToN`) — GRH/RH Compressed Proof, Module 2:
# 2D Grid Exchange Tiling, Kummer-Chart Exponent Walk & Tested Clearing Budget
# (`riemann/GridAndKummerWalk.bend`)
#
# 100% pure, terminating, postulate-free constructive Bend 2 built directly
# on `categories/` (total, decidably verified, zero classical postulates).
#
# Proves the discrete/combinatorial core of Theorem C (`New/Exchange`,
# `New/Rows/RowVolume`, `New/Lift/{SafeMoves,CutExponentBounds,FewLowJumps}`,
# and `TestedDenominators` clearing budget):
#   0. Shared list, `Nat`, `PosQ`, and `Q` arithmetic & division bridges.
#   1. 2D `m x n` Commuting-Square Grid Exchange Tiling (`TwoGridPath`,
#      `SquareTurn`, `GridWalk`, `grid_turn_factor`, `grid_exchange_rect`,
#      `grid_exchange_m_squared`, and Alpöge's `chain_volume_factors_into_m_lifts`
#      in `W.WalletSystem` height calculus).
#   2. Kummer-Chart Exponent Walk (`IsSafeMove`, `HasStepGap`, `No3APStep`,
#      `gap_separated_imp_no_3ap`, `KummerJump`, `KummerProfile`,
#      `kummer_walk_zero_loss_pos_weights`, `kummer_walk_defect_bound_sparse`,
#      `kummer_walk_defect_bound`, `kummer_profile_cup_orthogonality_bound`).
#   3. Tested Clearing Denominator & Congruence Budget Bridge
#      (`congruence_clearing_budget`, `ultrametric_twist_extraction`,
#      `ultrametric_twist_extraction_normalized`) built directly on
#      `categories/padic_valuations.bend`.
#   4. Concrete non-vacuity checks: `2 x 2` (4 turns) and `3 x 3` (9 turns)
#      grid exchanges, Kummer-chart walk at `p = 5`, tested clearing budget
#      at `D = 12, a = 2, b = 3` (`M = 2`), and ultrametric twist extraction.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Shared List, `Nat`, `PosQ`, and `Q` Arithmetic Helpers
# ----------------------------------------------------------------------------

def list_append(~A: Data, xs: List<&2, A>, +ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, list_append(~A, rest, ys)}

def list_append_nil_r(~A: Data, +xs: List<&2, A>) -> {list_append(~A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, t => Con{x, t},
        list_append(~A, rest, Nil{}), rest, list_append_nil_r(~A, rest))

def list_append_assoc(~A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {list_append(~A, list_append(~A, xs, ys), zs) == list_append(~A, xs, list_append(~A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, t => Con{x, t},
        list_append(~A, list_append(~A, rest, ys), zs),
        list_append(~A, rest, list_append(~A, ys, zs)),
        list_append_assoc(~A, rest, ys, zs))

def posq_mul_swap_l(+a: B.PosQ, +b: B.PosQ, +c: B.PosQ) ->
  B.PosQ.eq(B.PosQ.mul(a, B.PosQ.mul(b, c)), B.PosQ.mul(b, B.PosQ.mul(a, c))):
  B.PosQ.eq_trans(
    B.PosQ.mul(a, B.PosQ.mul(b, c)),
    B.PosQ.mul(B.PosQ.mul(a, b), c),
    B.PosQ.mul(b, B.PosQ.mul(a, c)),
    B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.mul(a, b), c), B.PosQ.mul(a, B.PosQ.mul(b, c)), B.PosQ.mul_assoc(a, b, c)),
    B.PosQ.eq_trans(
      B.PosQ.mul(B.PosQ.mul(a, b), c),
      B.PosQ.mul(B.PosQ.mul(b, a), c),
      B.PosQ.mul(b, B.PosQ.mul(a, c)),
      W.PosQ.mul_congr(B.PosQ.mul(a, b), B.PosQ.mul(b, a), c, c, B.PosQ.mul_comm(a, b), B.PosQ.eq_refl(c)),
      B.PosQ.mul_assoc(b, a, c)))

def posq_prod_range_at(~Ctx: Data, ~f: Ctx -> Nat -> B.PosQ, count: Nat, +ctx: Ctx, +start: Nat) -> B.PosQ:
  match count:
    case 0n: B.PosQ.one()
    case 1n+k: B.PosQ.mul(f(ctx, start), posq_prod_range_at(~Ctx, ~f, k, ctx, 1n+start))

def posq_prod_range(~f: Nat -> B.PosQ, count: Nat, +start: Nat) -> B.PosQ:
  posq_prod_range_at(~Unit, ~(_ => f), count, Unit{}, start)

def q_of_nat_le(+a: Nat, +b: Nat, h: N.NatLe(a, b)) -> B.Q.le(N.q_of_nat(a), N.q_of_nat(b)):
  match h:
    case B.ExIntro{+d, hd}:
      +heq = B.Q.eq_trans(
        B.Q.add(N.q_of_nat(a), N.q_of_nat(d)),
        N.q_of_nat(Nat.add(a, d)),
        N.q_of_nat(b),
        B.Q.eq_sym(N.q_of_nat(Nat.add(a, d)), B.Q.add(N.q_of_nat(a), N.q_of_nat(d)), N.q_of_nat_add(a, d)),
        N.q_of_nat_congr(Nat.add(a, d), b, hd))
      B.Q.le_rw(
        B.Q.add(N.q_of_nat(a), B.Q.zero()), N.q_of_nat(a),
        B.Q.add(N.q_of_nat(a), N.q_of_nat(d)), N.q_of_nat(b),
        B.Q.add_zero_r(N.q_of_nat(a)), heq,
        B.Q.le_add_le(N.q_of_nat(a), N.q_of_nat(a), B.Q.zero(), N.q_of_nat(d),
          B.Q.le_refl(N.q_of_nat(a)), N.q_of_nat_nonneg(d)))

def q_of_posq_nat_pos(+n: Nat, hpos: N.NatLe(1n, n)) ->
  B.Q.eq(B.Q.of_posq(PV.posq_of_nat_pos(n)), N.q_of_nat(n)):
  match n hpos:
    case 0n B.ExIntro{+d, hd}:
      B.Empty.elim(B.Q.eq(B.Q.of_posq(PV.posq_of_nat_pos(0n)), B.Q.zero()), N.nat_succ_ne_zero(d, hd))
    case 1n+n1 _:
      B.Q.eq_refl(B.Q.of_pos(B.Pos.of_nat_succ(n1)))

def dr_quot(-d: Nat, -m: Nat, dr: N.DivRem<d, m>) -> Nat:
  match dr:
    case N.DR{q, _, _, _}: q

def nat_div(+p: Nat, +w: Nat) -> Nat:
  match p:
    case 0n: 0n
    case 1n+p1: dr_quot(1n+p1, w, N.nat_div_rem(p1, w))

def nat_mul_div_le.go(+p1: Nat, +w: Nat, dr: N.DivRem<1n+p1, w>) ->
  N.NatLe(N.nat_mul(1n+p1, dr_quot(1n+p1, w, dr)), w):
  match dr:
    case N.DR{q, r, _, heq}:
      B.ExIntro{r, heq}

def nat_mul_div_le(+p: Nat, +w: Nat) -> N.NatLe(N.nat_mul(p, nat_div(p, w)), w):
  match p:
    case 0n: B.ExIntro{w, {==}}
    case 1n+p1: nat_mul_div_le.go(p1, w, N.nat_div_rem(p1, w))

def q_nat_div_le_div_posq(+p: Nat, +w: Nat, hp: N.NatLe(1n, p)) ->
  B.Q.le(N.q_of_nat(nat_div(p, w)), B.Q.div_posq(N.q_of_nat(w), PV.posq_of_nat_pos(p))):
  +pp = PV.posq_of_nat_pos(p)
  +qp = B.Q.of_posq(pp)
  +qquot = N.q_of_nat(nat_div(p, w))
  +qw = N.q_of_nat(w)
  +hMulEq = B.Q.eq_trans(
    B.Q.mul(qp, qquot),
    B.Q.mul(N.q_of_nat(p), qquot),
    N.q_of_nat(N.nat_mul(p, nat_div(p, w))),
    B.Q.mul_congr(qp, N.q_of_nat(p), qquot, qquot, q_of_posq_nat_pos(p, hp), B.Q.eq_refl(qquot)),
    B.Q.eq_sym(N.q_of_nat(N.nat_mul(p, nat_div(p, w))), B.Q.mul(N.q_of_nat(p), qquot), N.q_of_nat_mul(p, nat_div(p, w))))
  +hScaled = B.Q.le_rw(
    N.q_of_nat(N.nat_mul(p, nat_div(p, w))), B.Q.mul(qp, qquot),
    qw, B.Q.mul(qp, B.Q.div_posq(qw, pp)),
    B.Q.eq_sym(B.Q.mul(qp, qquot), N.q_of_nat(N.nat_mul(p, nat_div(p, w))), hMulEq),
    B.Q.eq_sym(B.Q.mul(qp, B.Q.div_posq(qw, pp)), qw, B.Q.div_posq_cancel_left(pp, qw)),
    q_of_nat_le(N.nat_mul(p, nat_div(p, w)), w, nat_mul_div_le(p, w)))
  B.Q.le_mul_pos_cancel_left(qp, qquot, B.Q.div_posq(qw, pp), B.PosQ.q_pos(pp), hScaled)

def nat_abs_diff(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n y: y
    case x 0n: x
    case 1n+a1 1n+b1: nat_abs_diff(a1, b1)

# ----------------------------------------------------------------------------
# 1. 2D `m x n` Commuting-Square Grid Exchange Tiling (`TwoGridPath`,
#    `grid_turn_factor`, `grid_exchange_rect`, `grid_exchange_m_squared`,
#    and `chain_volume_factors_into_m_lifts`)
# ----------------------------------------------------------------------------

type GridMove is Data:
  East{}
  North{}

type GridVertex is Data:
  Vtx{row: Nat, col: Nat}

def repeat_move(+mv: GridMove, k: Nat) -> List<&2, GridMove>:
  match k:
    case 0n: Nil{}
    case 1n+k1: Con{mv, repeat_move(mv, k1)}

def repeat_move_snoc(+mv: GridMove, +k: Nat) ->
  {list_append(~GridMove, repeat_move(mv, k), Con{mv, Nil{}}) == repeat_move(mv, 1n+k) : List<&2, GridMove>}:
  match k:
    case 0n: {==}
    case 1n+k1:
      Equal.cong(List<&2, GridMove>, List<&2, GridMove>, t => Con{mv, t},
        list_append(~GridMove, repeat_move(mv, k1), Con{mv, Nil{}}),
        repeat_move(mv, 1n+k1),
        repeat_move_snoc(mv, k1))

def repeat_move_snoc_tail(+mv: GridMove, +k: Nat, +tail: List<&2, GridMove>) ->
  {list_append(~GridMove, repeat_move(mv, 1n+k), tail) ==
   list_append(~GridMove, repeat_move(mv, k), Con{mv, tail}) : List<&2, GridMove>}:
  Equal.trans(List<&2, GridMove>,
    list_append(~GridMove, repeat_move(mv, 1n+k), tail),
    list_append(~GridMove, list_append(~GridMove, repeat_move(mv, k), Con{mv, Nil{}}), tail),
    list_append(~GridMove, repeat_move(mv, k), Con{mv, tail}),
    Equal.cong(List<&2, GridMove>, List<&2, GridMove>, t => list_append(~GridMove, t, tail),
      repeat_move(mv, 1n+k),
      list_append(~GridMove, repeat_move(mv, k), Con{mv, Nil{}}),
      Equal.sym(List<&2, GridMove>,
        list_append(~GridMove, repeat_move(mv, k), Con{mv, Nil{}}),
        repeat_move(mv, 1n+k),
        repeat_move_snoc(mv, k))),
    list_append_assoc(~GridMove, repeat_move(mv, k), Con{mv, Nil{}}, tail))

def count_north(p: List<&2, GridMove>) -> Nat:
  match p:
    case Nil{}: 0n
    case Con{East{}, rest}: count_north(rest)
    case Con{North{}, rest}: 1n+count_north(rest)

def count_east(p: List<&2, GridMove>) -> Nat:
  match p:
    case Nil{}: 0n
    case Con{East{}, rest}: 1n+count_east(rest)
    case Con{North{}, rest}: count_east(rest)

def path_endpoint(+p: List<&2, GridMove>) -> GridVertex:
  Vtx{count_north(p), count_east(p)}

def count_north_append(+xs: List<&2, GridMove>, +ys: List<&2, GridMove>) ->
  {count_north(list_append(~GridMove, xs, ys)) == Nat.add(count_north(xs), count_north(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{East{}, rest}: count_north_append(rest, ys)
    case Con{North{}, rest}:
      Equal.cong(Nat, Nat, t => 1n+t,
        count_north(list_append(~GridMove, rest, ys)),
        Nat.add(count_north(rest), count_north(ys)),
        count_north_append(rest, ys))

def count_east_append(+xs: List<&2, GridMove>, +ys: List<&2, GridMove>) ->
  {count_east(list_append(~GridMove, xs, ys)) == Nat.add(count_east(xs), count_east(ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{East{}, rest}:
      Equal.cong(Nat, Nat, t => 1n+t,
        count_east(list_append(~GridMove, rest, ys)),
        Nat.add(count_east(rest), count_east(ys)),
        count_east_append(rest, ys))
    case Con{North{}, rest}: count_east_append(rest, ys)

def count_north_repeat_north(+k: Nat) -> {count_north(repeat_move(North{}, k)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+k1: Equal.cong(Nat, Nat, t => 1n+t, count_north(repeat_move(North{}, k1)), k1, count_north_repeat_north(k1))

def count_north_repeat_east(+k: Nat) -> {count_north(repeat_move(East{}, k)) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+k1: count_north_repeat_east(k1)

def count_east_repeat_east(+k: Nat) -> {count_east(repeat_move(East{}, k)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+k1: Equal.cong(Nat, Nat, t => 1n+t, count_east(repeat_move(East{}, k1)), k1, count_east_repeat_east(k1))

def count_east_repeat_north(+k: Nat) -> {count_east(repeat_move(North{}, k)) == 0n : Nat}:
  match k:
    case 0n: {==}
    case 1n+k1: count_east_repeat_north(k1)

# Monotone lattice path on the `m x n` grid from `(0, 0)` to `(m, n)`
type TwoGridPath<-m: Nat, -n: Nat> is Data:
  MkTwoGridPath{
    moves: List<&2, GridMove>,
    hNorth: {count_north(moves) == m : Nat},
    hEast: {count_east(moves) == n : Nat}
  }

def bottom_right_moves(m: Nat, n: Nat) -> List<&2, GridMove>:
  list_append(~GridMove, repeat_move(East{}, n), repeat_move(North{}, m))

def top_left_moves(m: Nat, n: Nat) -> List<&2, GridMove>:
  list_append(~GridMove, repeat_move(North{}, m), repeat_move(East{}, n))

def bottom_right_path(+m: Nat, +n: Nat) -> TwoGridPath<m, n>:
  +hN = Equal.trans(Nat,
    count_north(bottom_right_moves(m, n)),
    Nat.add(count_north(repeat_move(East{}, n)), count_north(repeat_move(North{}, m))),
    m,
    count_north_append(repeat_move(East{}, n), repeat_move(North{}, m)),
    Equal.trans(Nat,
      Nat.add(count_north(repeat_move(East{}, n)), count_north(repeat_move(North{}, m))),
      Nat.add(0n, m), m,
      Equal.trans(Nat,
        Nat.add(count_north(repeat_move(East{}, n)), count_north(repeat_move(North{}, m))),
        Nat.add(0n, count_north(repeat_move(North{}, m))), Nat.add(0n, m),
        Equal.cong(Nat, Nat, t => Nat.add(t, count_north(repeat_move(North{}, m))),
          count_north(repeat_move(East{}, n)), 0n, count_north_repeat_east(n)),
        Equal.cong(Nat, Nat, t => Nat.add(0n, t),
          count_north(repeat_move(North{}, m)), m, count_north_repeat_north(m))),
      {==}))
  +hE = Equal.trans(Nat,
    count_east(bottom_right_moves(m, n)),
    Nat.add(count_east(repeat_move(East{}, n)), count_east(repeat_move(North{}, m))),
    n,
    count_east_append(repeat_move(East{}, n), repeat_move(North{}, m)),
    Equal.trans(Nat,
      Nat.add(count_east(repeat_move(East{}, n)), count_east(repeat_move(North{}, m))),
      Nat.add(n, 0n), n,
      Equal.trans(Nat,
        Nat.add(count_east(repeat_move(East{}, n)), count_east(repeat_move(North{}, m))),
        Nat.add(n, count_east(repeat_move(North{}, m))), Nat.add(n, 0n),
        Equal.cong(Nat, Nat, t => Nat.add(t, count_east(repeat_move(North{}, m))),
          count_east(repeat_move(East{}, n)), n, count_east_repeat_east(n)),
        Equal.cong(Nat, Nat, t => Nat.add(n, t),
          count_east(repeat_move(North{}, m)), 0n, count_east_repeat_north(m))),
      N.nat_add_zero_r(n)))
  MkTwoGridPath{bottom_right_moves(m, n), hN, hE}

def top_left_path(+m: Nat, +n: Nat) -> TwoGridPath<m, n>:
  +hN = Equal.trans(Nat,
    count_north(top_left_moves(m, n)),
    Nat.add(count_north(repeat_move(North{}, m)), count_north(repeat_move(East{}, n))),
    m,
    count_north_append(repeat_move(North{}, m), repeat_move(East{}, n)),
    Equal.trans(Nat,
      Nat.add(count_north(repeat_move(North{}, m)), count_north(repeat_move(East{}, n))),
      Nat.add(m, 0n), m,
      Equal.trans(Nat,
        Nat.add(count_north(repeat_move(North{}, m)), count_north(repeat_move(East{}, n))),
        Nat.add(m, count_north(repeat_move(East{}, n))), Nat.add(m, 0n),
        Equal.cong(Nat, Nat, t => Nat.add(t, count_north(repeat_move(East{}, n))),
          count_north(repeat_move(North{}, m)), m, count_north_repeat_north(m)),
        Equal.cong(Nat, Nat, t => Nat.add(m, t),
          count_north(repeat_move(East{}, n)), 0n, count_north_repeat_east(n))),
      N.nat_add_zero_r(m)))
  +hE = Equal.trans(Nat,
    count_east(top_left_moves(m, n)),
    Nat.add(count_east(repeat_move(North{}, m)), count_east(repeat_move(East{}, n))),
    n,
    count_east_append(repeat_move(North{}, m), repeat_move(East{}, n)),
    Equal.trans(Nat,
      Nat.add(count_east(repeat_move(North{}, m)), count_east(repeat_move(East{}, n))),
      Nat.add(0n, n), n,
      Equal.trans(Nat,
        Nat.add(count_east(repeat_move(North{}, m)), count_east(repeat_move(East{}, n))),
        Nat.add(0n, count_east(repeat_move(East{}, n))), Nat.add(0n, n),
        Equal.cong(Nat, Nat, t => Nat.add(t, count_east(repeat_move(East{}, n))),
          count_east(repeat_move(North{}, m)), 0n, count_east_repeat_north(m)),
        Equal.cong(Nat, Nat, t => Nat.add(0n, t),
          count_east(repeat_move(East{}, n)), n, count_east_repeat_east(n))),
      {==}))
  MkTwoGridPath{top_left_moves(m, n), hN, hE}

# Elementary square turn swapping `(East, North)` at `(count_north(pre), count_east(pre))`
# into `(North, East)`
type SquareTurn<-p1: List<&2, GridMove>, -p2: List<&2, GridMove>> is Data:
  MkSquareTurn{
    prefix: List<&2, GridMove>,
    suffix: List<&2, GridMove>,
    hSrc: {p1 == list_append(~GridMove, prefix, Con{East{}, Con{North{}, suffix}}) : List<&2, GridMove>},
    hDst: {p2 == list_append(~GridMove, prefix, Con{North{}, Con{East{}, suffix}}) : List<&2, GridMove>}
  }

def SquareTurn.row(-p1: List<&2, GridMove>, -p2: List<&2, GridMove>, t: SquareTurn<p1, p2>) -> Nat:
  match t:
    case MkSquareTurn{pre, _, _, _}: count_north(pre)

def SquareTurn.col(-p1: List<&2, GridMove>, -p2: List<&2, GridMove>, t: SquareTurn<p1, p2>) -> Nat:
  match t:
    case MkSquareTurn{pre, _, _, _}: count_east(pre)

def grid_turn_factor_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  +t: SquareTurn<p1, p2>
) -> B.PosQ:
  sqFactor(ctx, SquareTurn.row(p1, p2, t), SquareTurn.col(p1, p2, t))

def grid_turn_factor(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  +t: SquareTurn<p1, p2>
) -> B.PosQ:
  grid_turn_factor_at(~Unit, ~(_ => sqFactor), Unit{}, p1, p2, t)

def square_turn_preserves_north(-p1: List<&2, GridMove>, -p2: List<&2, GridMove>, t: SquareTurn<p1, p2>) ->
  {count_north(p1) == count_north(p2) : Nat}:
  match t:
    case MkSquareTurn{+pre, +suf, hSrc, hDst}:
      Equal.trans(Nat,
        count_north(p1),
        Nat.add(count_north(pre), 1n+count_north(suf)),
        count_north(p2),
        Equal.trans(Nat,
          count_north(p1),
          count_north(list_append(~GridMove, pre, Con{East{}, Con{North{}, suf}})),
          Nat.add(count_north(pre), 1n+count_north(suf)),
          Equal.cong(List<&2, GridMove>, Nat, count_north, p1,
            list_append(~GridMove, pre, Con{East{}, Con{North{}, suf}}), hSrc),
          count_north_append(pre, Con{East{}, Con{North{}, suf}})),
        Equal.sym(Nat,
          count_north(p2),
          Nat.add(count_north(pre), 1n+count_north(suf)),
          Equal.trans(Nat,
            count_north(p2),
            count_north(list_append(~GridMove, pre, Con{North{}, Con{East{}, suf}})),
            Nat.add(count_north(pre), 1n+count_north(suf)),
            Equal.cong(List<&2, GridMove>, Nat, count_north, p2,
              list_append(~GridMove, pre, Con{North{}, Con{East{}, suf}}), hDst),
            count_north_append(pre, Con{North{}, Con{East{}, suf}}))))

def square_turn_preserves_east(-p1: List<&2, GridMove>, -p2: List<&2, GridMove>, t: SquareTurn<p1, p2>) ->
  {count_east(p1) == count_east(p2) : Nat}:
  match t:
    case MkSquareTurn{+pre, +suf, hSrc, hDst}:
      Equal.trans(Nat,
        count_east(p1),
        Nat.add(count_east(pre), 1n+count_east(suf)),
        count_east(p2),
        Equal.trans(Nat,
          count_east(p1),
          count_east(list_append(~GridMove, pre, Con{East{}, Con{North{}, suf}})),
          Nat.add(count_east(pre), 1n+count_east(suf)),
          Equal.cong(List<&2, GridMove>, Nat, count_east, p1,
            list_append(~GridMove, pre, Con{East{}, Con{North{}, suf}}), hSrc),
          count_east_append(pre, Con{East{}, Con{North{}, suf}})),
        Equal.sym(Nat,
          count_east(p2),
          Nat.add(count_east(pre), 1n+count_east(suf)),
          Equal.trans(Nat,
            count_east(p2),
            count_east(list_append(~GridMove, pre, Con{North{}, Con{East{}, suf}})),
            Nat.add(count_east(pre), 1n+count_east(suf)),
            Equal.cong(List<&2, GridMove>, Nat, count_east, p2,
              list_append(~GridMove, pre, Con{North{}, Con{East{}, suf}}), hDst),
            count_east_append(pre, Con{North{}, Con{East{}, suf}}))))

# Multi-step sequence of elementary square turns transforming `pStart` into `pEnd`
type GridWalk<-pStart: List<&2, GridMove>, -pEnd: List<&2, GridMove>> is Data:
  GWRefl{hEq: {pStart == pEnd : List<&2, GridMove>}}
  GWStep{
    pMid: List<&2, GridMove>,
    turn: SquareTurn<pStart, pMid>,
    rest: GridWalk<pMid, pEnd>
  }

def GridWalk.turns(-pStart: List<&2, GridMove>, -pEnd: List<&2, GridMove>, w: GridWalk<pStart, pEnd>) -> Nat:
  match w:
    case GWRefl{_}: 0n
    case GWStep{pMid, _, rest}: 1n+GridWalk.turns(pMid, pEnd, rest)

def GridWalk.factor_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  -pStart: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  w: GridWalk<pStart, pEnd>
) -> B.PosQ:
  match w:
    case GWRefl{_}: B.PosQ.one()
    case GWStep{pMid, turn, rest}:
      B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, pStart, pMid, turn),
                 GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd, rest))

def GridWalk.factor(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  -pStart: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  w: GridWalk<pStart, pEnd>
) -> B.PosQ:
  GridWalk.factor_at(~Unit, ~(_ => sqFactor), Unit{}, pStart, pEnd, w)

def square_turn_cast_start(
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -pMid: List<&2, GridMove>,
  hEq: {p1 == p2 : List<&2, GridMove>},
  t: SquareTurn<p2, pMid>
) -> SquareTurn<p1, pMid>:
  match t:
    case MkSquareTurn{pre, suf, hSrc, hDst}:
      MkSquareTurn{pre, suf,
        Equal.trans(List<&2, GridMove>, p1, p2, list_append(~GridMove, pre, Con{East{}, Con{North{}, suf}}), hEq, hSrc),
        hDst}

def grid_walk_cast_start(
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  hEq: {p1 == p2 : List<&2, GridMove>},
  w: GridWalk<p2, pEnd>
) -> GridWalk<p1, pEnd>:
  match w:
    case GWRefl{h2}: GWRefl{Equal.trans(List<&2, GridMove>, p1, p2, pEnd, hEq, h2)}
    case GWStep{pMid, turn, rest}: GWStep{pMid, square_turn_cast_start(p1, p2, pMid, hEq, turn), rest}

def grid_walk_cast_turns(
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  +hEq: {p1 == p2 : List<&2, GridMove>},
  +w: GridWalk<p2, pEnd>
) -> {GridWalk.turns(p1, pEnd, grid_walk_cast_start(p1, p2, pEnd, hEq, w)) == GridWalk.turns(p2, pEnd, w) : Nat}:
  match w:
    case GWRefl{_}: {==}
    case GWStep{_, _, _}: {==}

def grid_walk_cast_factor_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  +hEq: {p1 == p2 : List<&2, GridMove>},
  +w: GridWalk<p2, pEnd>
) -> B.PosQ.eq(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, pEnd, grid_walk_cast_start(p1, p2, pEnd, hEq, w)),
               GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, pEnd, w)):
  match w:
    case GWRefl{_}: B.PosQ.eq_refl(B.PosQ.one())
    case GWStep{pMid, MkSquareTurn{+pre, +suf, _, _}, +rest}:
      B.PosQ.eq_refl(B.PosQ.mul(sqFactor(ctx, count_north(pre), count_east(pre)),
                                GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd, rest)))

def grid_walk_cast_factor(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -pEnd: List<&2, GridMove>,
  +hEq: {p1 == p2 : List<&2, GridMove>},
  +w: GridWalk<p2, pEnd>
) -> B.PosQ.eq(GridWalk.factor(~sqFactor, p1, pEnd, grid_walk_cast_start(p1, p2, pEnd, hEq, w)),
               GridWalk.factor(~sqFactor, p2, pEnd, w)):
  grid_walk_cast_factor_at(~Unit, ~(_ => sqFactor), Unit{}, p1, p2, pEnd, hEq, w)

def grid_walk_concat(
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -p3: List<&2, GridMove>,
  w1: GridWalk<p1, p2>,
  w2: GridWalk<p2, p3>
) -> GridWalk<p1, p3>:
  match w1:
    case GWRefl{hEq}: grid_walk_cast_start(p1, p2, p3, hEq, w2)
    case GWStep{pMid, turn, rest}: GWStep{pMid, turn, grid_walk_concat(pMid, p2, p3, rest, w2)}

def grid_walk_concat_turns(
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -p3: List<&2, GridMove>,
  +w1: GridWalk<p1, p2>,
  +w2: GridWalk<p2, p3>
) -> {GridWalk.turns(p1, p3, grid_walk_concat(p1, p2, p3, w1, w2)) ==
      Nat.add(GridWalk.turns(p1, p2, w1), GridWalk.turns(p2, p3, w2)) : Nat}:
  match w1:
    case GWRefl{+hEq}: grid_walk_cast_turns(p1, p2, p3, hEq, w2)
    case GWStep{pMid, _, rest}:
      Equal.cong(Nat, Nat, t => 1n+t,
        GridWalk.turns(pMid, p3, grid_walk_concat(pMid, p2, p3, rest, w2)),
        Nat.add(GridWalk.turns(pMid, p2, rest), GridWalk.turns(p2, p3, w2)),
        grid_walk_concat_turns(pMid, p2, p3, rest, w2))

def grid_walk_concat_factor_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -p3: List<&2, GridMove>,
  +w1: GridWalk<p1, p2>,
  +w2: GridWalk<p2, p3>
) -> B.PosQ.eq(
  GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p3, grid_walk_concat(p1, p2, p3, w1, w2)),
  B.PosQ.mul(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p2, w1), GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2))
):
  match w1:
    case GWRefl{+hEq}:
      B.PosQ.eq_trans(
        GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p3, grid_walk_cast_start(p1, p2, p3, hEq, w2)),
        GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2),
        B.PosQ.mul(B.PosQ.one(), GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2)),
        grid_walk_cast_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, p3, hEq, w2),
        B.PosQ.eq_sym(
          B.PosQ.mul(B.PosQ.one(), GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2)),
          GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2),
          B.PosQ.mul_one_l(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2))))
    case GWStep{pMid, +turn, +rest}:
      +tf = grid_turn_factor_at(~Ctx, ~sqFactor, ctx, p1, pMid, turn)
      +fRest = GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, p2, rest)
      +f2 = GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2)
      +fCat = GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, p3, grid_walk_concat(pMid, p2, p3, rest, w2))
      B.PosQ.eq_trans(
        B.PosQ.mul(tf, fCat),
        B.PosQ.mul(tf, B.PosQ.mul(fRest, f2)),
        B.PosQ.mul(B.PosQ.mul(tf, fRest), f2),
        W.PosQ.mul_congr(tf, tf, fCat, B.PosQ.mul(fRest, f2),
          B.PosQ.eq_refl(tf), grid_walk_concat_factor_at(~Ctx, ~sqFactor, ctx, pMid, p2, p3, rest, w2)),
        B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.mul(tf, fRest), f2), B.PosQ.mul(tf, B.PosQ.mul(fRest, f2)),
          B.PosQ.mul_assoc(tf, fRest, f2)))

def grid_walk_concat_factor(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -p3: List<&2, GridMove>,
  +w1: GridWalk<p1, p2>,
  +w2: GridWalk<p2, p3>
) -> B.PosQ.eq(
  GridWalk.factor(~sqFactor, p1, p3, grid_walk_concat(p1, p2, p3, w1, w2)),
  B.PosQ.mul(GridWalk.factor(~sqFactor, p1, p2, w1), GridWalk.factor(~sqFactor, p2, p3, w2))
):
  grid_walk_concat_factor_at(~Unit, ~(_ => sqFactor), Unit{}, p1, p2, p3, w1, w2)

# Volume propagation along a grid walk:
# (a) Forward: if `vol(p2) = sqFactor(turn) * vol(p1)` per turn, then `vol(pEnd) = factor(w) * vol(pStart)`
def grid_walk_vol_forward.go(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p2), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p1))),
  +n: Nat,
  +pStart: List<&2, GridMove>,
  +pEnd: List<&2, GridMove>,
  +w: GridWalk<pStart, pEnd>,
  hN: {GridWalk.turns(pStart, pEnd, w) == n : Nat}
) -> B.PosQ.eq(vol(pEnd), B.PosQ.mul(GridWalk.factor(~sqFactor, pStart, pEnd, w), vol(pStart))):
  match n w hN:
    case _ GWRefl{+hEq} _:
      +hv = B.Eq.subst(List<&2, GridMove>, t => B.PosQ.eq(vol(t), vol(pStart)), pStart, pEnd, hEq, B.PosQ.eq_refl(vol(pStart)))
      B.PosQ.eq_trans(vol(pEnd), vol(pStart), B.PosQ.mul(B.PosQ.one(), vol(pStart)), hv,
        B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.one(), vol(pStart)), vol(pStart), B.PosQ.mul_one_l(vol(pStart))))
    case 0n GWStep{+pMid, +turn, +rest} h0:
      B.Empty.elim(
        B.PosQ.eq(vol(pEnd), B.PosQ.mul(B.PosQ.mul(grid_turn_factor(~sqFactor, pStart, pMid, turn), GridWalk.factor(~sqFactor, pMid, pEnd, rest)), vol(pStart))),
        N.nat_succ_ne_zero(GridWalk.turns(pMid, pEnd, rest), h0))
    case 1n+n1 GWStep{+pMid, +turn, +rest} hS:
      +tf = grid_turn_factor(~sqFactor, pStart, pMid, turn)
      +fRest = GridWalk.factor(~sqFactor, pMid, pEnd, rest)
      +ih = grid_walk_vol_forward.go(~sqFactor, ~vol, ~hTurn, n1, pMid, pEnd, rest,
        N.nat_succ_inj(GridWalk.turns(pMid, pEnd, rest), n1, hS))
      +hs = hTurn(pStart, pMid, turn)
      B.PosQ.eq_trans(vol(pEnd), B.PosQ.mul(fRest, vol(pMid)), B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(pStart)), ih,
        B.PosQ.eq_trans(
          B.PosQ.mul(fRest, vol(pMid)),
          B.PosQ.mul(fRest, B.PosQ.mul(tf, vol(pStart))),
          B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(pStart)),
          W.PosQ.mul_congr(fRest, fRest, vol(pMid), B.PosQ.mul(tf, vol(pStart)), B.PosQ.eq_refl(fRest), hs),
          B.PosQ.eq_trans(
            B.PosQ.mul(fRest, B.PosQ.mul(tf, vol(pStart))),
            B.PosQ.mul(tf, B.PosQ.mul(fRest, vol(pStart))),
            B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(pStart)),
            posq_mul_swap_l(fRest, tf, vol(pStart)),
            B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(pStart)), B.PosQ.mul(tf, B.PosQ.mul(fRest, vol(pStart))),
              B.PosQ.mul_assoc(tf, fRest, vol(pStart))))))

def grid_walk_vol_forward(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p2), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p1))),
  +pStart: List<&2, GridMove>,
  +pEnd: List<&2, GridMove>,
  +w: GridWalk<pStart, pEnd>
) -> B.PosQ.eq(vol(pEnd), B.PosQ.mul(GridWalk.factor(~sqFactor, pStart, pEnd, w), vol(pStart))):
  grid_walk_vol_forward.go(~sqFactor, ~vol, ~hTurn, GridWalk.turns(pStart, pEnd, w), pStart, pEnd, w, {==})

# (b) Pullback / Alpöge form (context-indexed): if `vol(ctx, p1) = sqFactor(ctx, turn) * vol(ctx, p2)` per turn,
#     then `vol(ctx, pStart) = factor_at(ctx, w) * vol(ctx, pEnd)`
def grid_walk_vol_backward_at.go(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  ~vol: Ctx -> List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+ctx: Ctx -> @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(ctx, p1), B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, t), vol(ctx, p2))),
  +n: Nat,
  +ctx: Ctx,
  +pStart: List<&2, GridMove>,
  +pEnd: List<&2, GridMove>,
  +w: GridWalk<pStart, pEnd>,
  hN: {GridWalk.turns(pStart, pEnd, w) == n : Nat}
) -> B.PosQ.eq(vol(ctx, pStart), B.PosQ.mul(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pStart, pEnd, w), vol(ctx, pEnd))):
  match n w hN:
    case _ GWRefl{+hEq} _:
      +hv = B.Eq.subst(List<&2, GridMove>, t => B.PosQ.eq(vol(ctx, pStart), vol(ctx, t)), pStart, pEnd, hEq, B.PosQ.eq_refl(vol(ctx, pStart)))
      B.PosQ.eq_trans(vol(ctx, pStart), vol(ctx, pEnd), B.PosQ.mul(B.PosQ.one(), vol(ctx, pEnd)), hv,
        B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.one(), vol(ctx, pEnd)), vol(ctx, pEnd), B.PosQ.mul_one_l(vol(ctx, pEnd))))
    case 0n GWStep{+pMid, +turn, +rest} h0:
      B.Empty.elim(
        B.PosQ.eq(vol(ctx, pStart),
          B.PosQ.mul(B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, pStart, pMid, turn),
                                GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd, rest)), vol(ctx, pEnd))),
        N.nat_succ_ne_zero(GridWalk.turns(pMid, pEnd, rest), h0))
    case 1n+n1 GWStep{+pMid, +turn, +rest} hS:
      +tf = grid_turn_factor_at(~Ctx, ~sqFactor, ctx, pStart, pMid, turn)
      +fRest = GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd, rest)
      +hs = hTurn(ctx, pStart, pMid, turn)
      +ih = grid_walk_vol_backward_at.go(~Ctx, ~sqFactor, ~vol, ~hTurn, n1, ctx, pMid, pEnd, rest,
        N.nat_succ_inj(GridWalk.turns(pMid, pEnd, rest), n1, hS))
      B.PosQ.eq_trans(vol(ctx, pStart), B.PosQ.mul(tf, vol(ctx, pMid)), B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(ctx, pEnd)), hs,
        B.PosQ.eq_trans(
          B.PosQ.mul(tf, vol(ctx, pMid)),
          B.PosQ.mul(tf, B.PosQ.mul(fRest, vol(ctx, pEnd))),
          B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(ctx, pEnd)),
          W.PosQ.mul_congr(tf, tf, vol(ctx, pMid), B.PosQ.mul(fRest, vol(ctx, pEnd)), B.PosQ.eq_refl(tf), ih),
          B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.mul(tf, fRest), vol(ctx, pEnd)), B.PosQ.mul(tf, B.PosQ.mul(fRest, vol(ctx, pEnd))),
            B.PosQ.mul_assoc(tf, fRest, vol(ctx, pEnd)))))

def grid_walk_vol_backward_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  ~vol: Ctx -> List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+ctx: Ctx -> @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(ctx, p1), B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, t), vol(ctx, p2))),
  +ctx: Ctx,
  +pStart: List<&2, GridMove>,
  +pEnd: List<&2, GridMove>,
  +w: GridWalk<pStart, pEnd>
) -> B.PosQ.eq(vol(ctx, pStart), B.PosQ.mul(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pStart, pEnd, w), vol(ctx, pEnd))):
  grid_walk_vol_backward_at.go(~Ctx, ~sqFactor, ~vol, ~hTurn, GridWalk.turns(pStart, pEnd, w), ctx, pStart, pEnd, w, {==})

def grid_walk_vol_backward(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p1), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p2))),
  +pStart: List<&2, GridMove>,
  +pEnd: List<&2, GridMove>,
  +w: GridWalk<pStart, pEnd>
) -> B.PosQ.eq(vol(pStart), B.PosQ.mul(GridWalk.factor(~sqFactor, pStart, pEnd, w), vol(pEnd))):
  grid_walk_vol_backward_at(~Unit, ~(_ => sqFactor), ~(_ => vol), ~(_ => hTurn), Unit{}, pStart, pEnd, w)

# Exact row product `prod_{j = j0}^{j0 + n - 1} sqFactor(ctx, i, j)` and rectangle double product
def row_prod_at(~Ctx: Data, ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ, n: Nat, +ctx: Ctx, +i: Nat, +j0: Nat) -> B.PosQ:
  match n:
    case 0n: B.PosQ.one()
    case 1n+n1: B.PosQ.mul(sqFactor(ctx, i, j0), row_prod_at(~Ctx, ~sqFactor, n1, ctx, i, 1n+j0))

def row_prod(~sqFactor: Nat -> Nat -> B.PosQ, n: Nat, +i: Nat, +j0: Nat) -> B.PosQ:
  row_prod_at(~Unit, ~(_ => sqFactor), n, Unit{}, i, j0)

def rect_prod_at(~Ctx: Data, ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ, m: Nat, +n: Nat, +ctx: Ctx, +i0: Nat, +j0: Nat) -> B.PosQ:
  match m:
    case 0n: B.PosQ.one()
    case 1n+m1: B.PosQ.mul(row_prod_at(~Ctx, ~sqFactor, n, ctx, i0, j0), rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+i0, j0))

def rect_prod(~sqFactor: Nat -> Nat -> B.PosQ, m: Nat, +n: Nat, +i0: Nat, +j0: Nat) -> B.PosQ:
  rect_prod_at(~Unit, ~(_ => sqFactor), m, n, Unit{}, i0, j0)

def row_prod_snoc_at(~Ctx: Data, ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ, +n: Nat, +ctx: Ctx, +i: Nat, +j0: Nat) ->
  B.PosQ.eq(row_prod_at(~Ctx, ~sqFactor, 1n+n, ctx, i, j0),
            B.PosQ.mul(sqFactor(ctx, i, Nat.add(j0, n)), row_prod_at(~Ctx, ~sqFactor, n, ctx, i, j0))):
  match n:
    case 0n:
      +heq = Equal.cong(Nat, B.PosQ, t => sqFactor(ctx, i, t), j0, Nat.add(j0, 0n),
        Equal.sym(Nat, Nat.add(j0, 0n), j0, N.nat_add_zero_r(j0)))
      B.Eq.subst(B.PosQ, t => B.PosQ.eq(B.PosQ.mul(sqFactor(ctx, i, j0), B.PosQ.one()), B.PosQ.mul(t, B.PosQ.one())),
        sqFactor(ctx, i, j0), sqFactor(ctx, i, Nat.add(j0, 0n)), heq, B.PosQ.eq_refl(B.PosQ.mul(sqFactor(ctx, i, j0), B.PosQ.one())))
    case 1n+n1:
      +ih = row_prod_snoc_at(~Ctx, ~sqFactor, n1, ctx, i, 1n+j0)
      +hidx = Equal.cong(Nat, B.PosQ, t => sqFactor(ctx, i, t), Nat.add(1n+j0, n1), Nat.add(j0, 1n+n1),
        Equal.sym(Nat, Nat.add(j0, 1n+n1), 1n+Nat.add(j0, n1), N.nat_add_succ_r(j0, n1)))
      +hlast = B.Eq.subst(B.PosQ, t => B.PosQ.eq(sqFactor(ctx, i, Nat.add(1n+j0, n1)), t),
        sqFactor(ctx, i, Nat.add(1n+j0, n1)), sqFactor(ctx, i, Nat.add(j0, 1n+n1)), hidx,
        B.PosQ.eq_refl(sqFactor(ctx, i, Nat.add(1n+j0, n1))))
      +rp = row_prod_at(~Ctx, ~sqFactor, n1, ctx, i, 1n+j0)
      B.PosQ.eq_trans(
        B.PosQ.mul(sqFactor(ctx, i, j0), row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, i, 1n+j0)),
        B.PosQ.mul(sqFactor(ctx, i, j0), B.PosQ.mul(sqFactor(ctx, i, Nat.add(j0, 1n+n1)), rp)),
        B.PosQ.mul(sqFactor(ctx, i, Nat.add(j0, 1n+n1)), B.PosQ.mul(sqFactor(ctx, i, j0), rp)),
        W.PosQ.mul_congr(sqFactor(ctx, i, j0), sqFactor(ctx, i, j0),
          row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, i, 1n+j0), B.PosQ.mul(sqFactor(ctx, i, Nat.add(j0, 1n+n1)), rp),
          B.PosQ.eq_refl(sqFactor(ctx, i, j0)),
          B.PosQ.eq_trans(
            row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, i, 1n+j0),
            B.PosQ.mul(sqFactor(ctx, i, Nat.add(1n+j0, n1)), rp),
            B.PosQ.mul(sqFactor(ctx, i, Nat.add(j0, 1n+n1)), rp),
            ih,
            W.PosQ.mul_congr(sqFactor(ctx, i, Nat.add(1n+j0, n1)), sqFactor(ctx, i, Nat.add(j0, 1n+n1)), rp, rp,
              hlast, B.PosQ.eq_refl(rp)))),
        posq_mul_swap_l(sqFactor(ctx, i, j0), sqFactor(ctx, i, Nat.add(j0, 1n+n1)), rp))

# Bundled witness for a multi-step grid sweep (context-indexed) with exact turn count & factor
type GridSweepWitnessAt<-Ctx: Data, -ctx: Ctx, -pStart: List<&2, GridMove>, -pEnd: List<&2, GridMove>, -sqFactor: Ctx -> Nat -> Nat -> B.PosQ, -expectedTurns: Nat, -expectedFactor: B.PosQ> is Data:
  MkGridSweepAt{
    walk: GridWalk<pStart, pEnd>,
    hTurns: {GridWalk.turns(pStart, pEnd, walk) == expectedTurns : Nat},
    hFactor: B.PosQ.eq(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pStart, pEnd, walk), expectedFactor)
  }

def grid_sweep_row_at.step(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +n1: Nat,
  +ctx: Ctx,
  +pre: List<&2, GridMove>,
  +suf: List<&2, GridMove>,
  ih: GridSweepWitnessAt<
    Ctx, ctx,
    list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n1), Con{North{}, Con{East{}, suf}})),
    list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, suf})}),
    sqFactor,
    n1,
    row_prod_at(~Ctx, ~sqFactor, n1, ctx, count_north(pre), count_east(pre))>
) -> GridSweepWitnessAt<
  Ctx, ctx,
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, 1n+n1), Con{North{}, suf})),
  list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, 1n+n1), suf)}),
  sqFactor,
  1n+n1,
  row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, count_north(pre), count_east(pre))>:
  match ih:
    case MkGridSweepAt{+wRest, hTurnsRest, hFactorRest}:
      +pStart = list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, 1n+n1), Con{North{}, suf}))
      +pMid = list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n1), Con{North{}, Con{East{}, suf}}))
      +pEnd1 = list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, suf})})
      +pEnd = list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, 1n+n1), suf)})
      +preE = list_append(~GridMove, pre, repeat_move(East{}, n1))
      +hSrc = Equal.trans(List<&2, GridMove>,
        pStart,
        list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, Con{North{}, suf}})),
        list_append(~GridMove, preE, Con{East{}, Con{North{}, suf}}),
        Equal.cong(List<&2, GridMove>, List<&2, GridMove>, t => list_append(~GridMove, pre, t),
          list_append(~GridMove, repeat_move(East{}, 1n+n1), Con{North{}, suf}),
          list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, Con{North{}, suf}}),
          repeat_move_snoc_tail(East{}, n1, Con{North{}, suf})),
        Equal.sym(List<&2, GridMove>,
          list_append(~GridMove, preE, Con{East{}, Con{North{}, suf}}),
          list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, Con{North{}, suf}})),
          list_append_assoc(~GridMove, pre, repeat_move(East{}, n1), Con{East{}, Con{North{}, suf}})))
      +hDst = Equal.sym(List<&2, GridMove>,
        list_append(~GridMove, preE, Con{North{}, Con{East{}, suf}}),
        pMid,
        list_append_assoc(~GridMove, pre, repeat_move(East{}, n1), Con{North{}, Con{East{}, suf}}))
      +turn = {MkSquareTurn{preE, suf, hSrc, hDst} : SquareTurn<pStart, pMid>}
      +hEndEq = Equal.cong(List<&2, GridMove>, List<&2, GridMove>, t => list_append(~GridMove, pre, Con{North{}, t}),
        list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, suf}),
        list_append(~GridMove, repeat_move(East{}, 1n+n1), suf),
        Equal.sym(List<&2, GridMove>,
          list_append(~GridMove, repeat_move(East{}, 1n+n1), suf),
          list_append(~GridMove, repeat_move(East{}, n1), Con{East{}, suf}),
          repeat_move_snoc_tail(East{}, n1, suf)))
      +hRow = Equal.trans(Nat,
        count_north(preE),
        Nat.add(count_north(pre), count_north(repeat_move(East{}, n1))),
        count_north(pre),
        count_north_append(pre, repeat_move(East{}, n1)),
        Equal.trans(Nat,
          Nat.add(count_north(pre), count_north(repeat_move(East{}, n1))),
          Nat.add(count_north(pre), 0n), count_north(pre),
          Equal.cong(Nat, Nat, t => Nat.add(count_north(pre), t),
            count_north(repeat_move(East{}, n1)), 0n, count_north_repeat_east(n1)),
          N.nat_add_zero_r(count_north(pre))))
      +hCol = Equal.trans(Nat,
        count_east(preE),
        Nat.add(count_east(pre), count_east(repeat_move(East{}, n1))),
        Nat.add(count_east(pre), n1),
        count_east_append(pre, repeat_move(East{}, n1)),
        Equal.cong(Nat, Nat, t => Nat.add(count_east(pre), t),
          count_east(repeat_move(East{}, n1)), n1, count_east_repeat_east(n1)))
      +hTf = Equal.trans(B.PosQ,
        sqFactor(ctx, count_north(preE), count_east(preE)),
        sqFactor(ctx, count_north(pre), count_east(preE)),
        sqFactor(ctx, count_north(pre), Nat.add(count_east(pre), n1)),
        Equal.cong(Nat, B.PosQ, r => sqFactor(ctx, r, count_east(preE)), count_north(preE), count_north(pre), hRow),
        Equal.cong(Nat, B.PosQ, c => sqFactor(ctx, count_north(pre), c), count_east(preE), Nat.add(count_east(pre), n1), hCol))
      +hTfEq = B.Eq.subst(B.PosQ, t => B.PosQ.eq(sqFactor(ctx, count_north(preE), count_east(preE)), t),
        sqFactor(ctx, count_north(preE), count_east(preE)), sqFactor(ctx, count_north(pre), Nat.add(count_east(pre), n1)),
        hTf, B.PosQ.eq_refl(sqFactor(ctx, count_north(preE), count_east(preE))))
      +sw1 = {MkGridSweepAt{
        GWStep{pMid, turn, wRest},
        Equal.cong(Nat, Nat, t => 1n+t, GridWalk.turns(pMid, pEnd1, wRest), n1, hTurnsRest),
        B.PosQ.eq_trans(
          B.PosQ.mul(sqFactor(ctx, count_north(preE), count_east(preE)), GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd1, wRest)),
          B.PosQ.mul(sqFactor(ctx, count_north(pre), Nat.add(count_east(pre), n1)), row_prod_at(~Ctx, ~sqFactor, n1, ctx, count_north(pre), count_east(pre))),
          row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, count_north(pre), count_east(pre)),
          W.PosQ.mul_congr(
            sqFactor(ctx, count_north(preE), count_east(preE)), sqFactor(ctx, count_north(pre), Nat.add(count_east(pre), n1)),
            GridWalk.factor_at(~Ctx, ~sqFactor, ctx, pMid, pEnd1, wRest), row_prod_at(~Ctx, ~sqFactor, n1, ctx, count_north(pre), count_east(pre)),
            hTfEq, hFactorRest),
          B.PosQ.eq_sym(
            row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, count_north(pre), count_east(pre)),
            B.PosQ.mul(sqFactor(ctx, count_north(pre), Nat.add(count_east(pre), n1)), row_prod_at(~Ctx, ~sqFactor, n1, ctx, count_north(pre), count_east(pre))),
            row_prod_snoc_at(~Ctx, ~sqFactor, n1, ctx, count_north(pre), count_east(pre))))
      } : GridSweepWitnessAt<Ctx, ctx, pStart, pEnd1, sqFactor, 1n+n1, row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, count_north(pre), count_east(pre))>}
      B.Eq.subst(List<&2, GridMove>,
        t => GridSweepWitnessAt<Ctx, ctx, pStart, t, sqFactor, 1n+n1, row_prod_at(~Ctx, ~sqFactor, 1n+n1, ctx, count_north(pre), count_east(pre))>,
        pEnd1, pEnd, hEndEq, sw1)

def grid_sweep_row_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +n: Nat,
  +ctx: Ctx,
  +pre: List<&2, GridMove>,
  +suf: List<&2, GridMove>
) -> GridSweepWitnessAt<
  Ctx, ctx,
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n), Con{North{}, suf})),
  list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, n), suf)}),
  sqFactor,
  n,
  row_prod_at(~Ctx, ~sqFactor, n, ctx, count_north(pre), count_east(pre))>:
  match n:
    case 0n:
      MkGridSweepAt{GWRefl{{==}}, {==}, B.PosQ.eq_refl(B.PosQ.one())}
    case 1n+n1:
      grid_sweep_row_at.step(~Ctx, ~sqFactor, n1, ctx, pre, suf,
        grid_sweep_row_at(~Ctx, ~sqFactor, n1, ctx, pre, Con{East{}, suf}))

def grid_sweep_concat_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  -p1: List<&2, GridMove>,
  -p2: List<&2, GridMove>,
  -p3: List<&2, GridMove>,
  +t1: Nat,
  +t2: Nat,
  +f1: B.PosQ,
  +f2: B.PosQ,
  sw1: GridSweepWitnessAt<Ctx, ctx, p1, p2, sqFactor, t1, f1>,
  sw2: GridSweepWitnessAt<Ctx, ctx, p2, p3, sqFactor, t2, f2>
) -> GridSweepWitnessAt<Ctx, ctx, p1, p3, sqFactor, Nat.add(t1, t2), B.PosQ.mul(f1, f2)>:
  match sw1 sw2:
    case MkGridSweepAt{+w1, hT1, hF1} MkGridSweepAt{+w2, hT2, hF2}:
      +wAll = grid_walk_concat(p1, p2, p3, w1, w2)
      +hTAll = Equal.trans(Nat,
        GridWalk.turns(p1, p3, wAll),
        Nat.add(GridWalk.turns(p1, p2, w1), GridWalk.turns(p2, p3, w2)),
        Nat.add(t1, t2),
        grid_walk_concat_turns(p1, p2, p3, w1, w2),
        Equal.trans(Nat,
          Nat.add(GridWalk.turns(p1, p2, w1), GridWalk.turns(p2, p3, w2)),
          Nat.add(t1, GridWalk.turns(p2, p3, w2)),
          Nat.add(t1, t2),
          Equal.cong(Nat, Nat, t => Nat.add(t, GridWalk.turns(p2, p3, w2)),
            GridWalk.turns(p1, p2, w1), t1, hT1),
          Equal.cong(Nat, Nat, t => Nat.add(t1, t),
            GridWalk.turns(p2, p3, w2), t2, hT2)))
      +hFAll = B.PosQ.eq_trans(
        GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p3, wAll),
        B.PosQ.mul(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p2, w1), GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2)),
        B.PosQ.mul(f1, f2),
        grid_walk_concat_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, p3, w1, w2),
        W.PosQ.mul_congr(
          GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p1, p2, w1), f1,
          GridWalk.factor_at(~Ctx, ~sqFactor, ctx, p2, p3, w2), f2,
          hF1, hF2))
      MkGridSweepAt{wAll, hTAll, hFAll}

def grid_sweep_rect_at.step(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +m1: Nat,
  +n: Nat,
  +ctx: Ctx,
  +pre: List<&2, GridMove>,
  +suf: List<&2, GridMove>,
  swRow: GridSweepWitnessAt<
    Ctx, ctx,
    list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n), Con{North{}, list_append(~GridMove, repeat_move(North{}, m1), suf)})),
    list_append(~GridMove, pre, Con{North{}, list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m1), suf))}),
    sqFactor,
    n,
    row_prod_at(~Ctx, ~sqFactor, n, ctx, count_north(pre), count_east(pre))>,
  swRest: GridSweepWitnessAt<
    Ctx, ctx,
    list_append(~GridMove, list_append(~GridMove, pre, Con{North{}, Nil{}}), list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m1), suf))),
    list_append(~GridMove, list_append(~GridMove, pre, Con{North{}, Nil{}}), list_append(~GridMove, repeat_move(North{}, m1), list_append(~GridMove, repeat_move(East{}, n), suf))),
    sqFactor,
    N.nat_mul(m1, n),
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, count_north(list_append(~GridMove, pre, Con{North{}, Nil{}})), count_east(list_append(~GridMove, pre, Con{North{}, Nil{}})))>
) -> GridSweepWitnessAt<
  Ctx, ctx,
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, 1n+m1), suf))),
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(North{}, 1n+m1), list_append(~GridMove, repeat_move(East{}, n), suf))),
  sqFactor,
  N.nat_mul(1n+m1, n),
  rect_prod_at(~Ctx, ~sqFactor, 1n+m1, n, ctx, count_north(pre), count_east(pre))>:
  +preN = list_append(~GridMove, pre, Con{North{}, Nil{}})
  +midTail = list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m1), suf))
  +endTail = list_append(~GridMove, repeat_move(North{}, m1), list_append(~GridMove, repeat_move(East{}, n), suf))
  +pStart = list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n), Con{North{}, list_append(~GridMove, repeat_move(North{}, m1), suf)}))
  +pMid0 = list_append(~GridMove, preN, midTail)
  +pMid = list_append(~GridMove, pre, Con{North{}, midTail})
  +pEnd0 = list_append(~GridMove, preN, endTail)
  +pEnd = list_append(~GridMove, pre, Con{North{}, endTail})
  +hMid = list_append_assoc(~GridMove, pre, Con{North{}, Nil{}}, midTail)
  +hEnd = list_append_assoc(~GridMove, pre, Con{North{}, Nil{}}, endTail)
  +hRowN = Equal.trans(Nat,
    count_north(preN),
    Nat.add(count_north(pre), 1n),
    1n+count_north(pre),
    count_north_append(pre, Con{North{}, Nil{}}),
    Equal.trans(Nat, Nat.add(count_north(pre), 1n), 1n+Nat.add(count_north(pre), 0n), 1n+count_north(pre),
      N.nat_add_succ_r(count_north(pre), 0n),
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(count_north(pre), 0n), count_north(pre), N.nat_add_zero_r(count_north(pre)))))
  +hColE = Equal.trans(Nat,
    count_east(preN),
    Nat.add(count_east(pre), 0n),
    count_east(pre),
    count_east_append(pre, Con{North{}, Nil{}}),
    N.nat_add_zero_r(count_east(pre)))
  +hRectEq = Equal.trans(B.PosQ,
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, count_north(preN), count_east(preN)),
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+count_north(pre), count_east(preN)),
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+count_north(pre), count_east(pre)),
    Equal.cong(Nat, B.PosQ, r => rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, r, count_east(preN)),
      count_north(preN), 1n+count_north(pre), hRowN),
    Equal.cong(Nat, B.PosQ, c => rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+count_north(pre), c),
      count_east(preN), count_east(pre), hColE))
  +swRest1 = B.Eq.subst(List<&2, GridMove>,
    t => GridSweepWitnessAt<Ctx, ctx, t, pEnd0, sqFactor, N.nat_mul(m1, n), rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, count_north(preN), count_east(preN))>,
    pMid0, pMid, hMid, swRest)
  +swRest2 = B.Eq.subst(List<&2, GridMove>,
    t => GridSweepWitnessAt<Ctx, ctx, pMid, t, sqFactor, N.nat_mul(m1, n), rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, count_north(preN), count_east(preN))>,
    pEnd0, pEnd, hEnd, swRest1)
  +swRest3 = B.Eq.subst(B.PosQ,
    t => GridSweepWitnessAt<Ctx, ctx, pMid, pEnd, sqFactor, N.nat_mul(m1, n), t>,
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, count_north(preN), count_east(preN)),
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+count_north(pre), count_east(pre)),
    hRectEq, swRest2)
  grid_sweep_concat_at(~Ctx, ~sqFactor, ctx, pStart, pMid, pEnd, n, N.nat_mul(m1, n),
    row_prod_at(~Ctx, ~sqFactor, n, ctx, count_north(pre), count_east(pre)),
    rect_prod_at(~Ctx, ~sqFactor, m1, n, ctx, 1n+count_north(pre), count_east(pre)),
    swRow, swRest3)

def grid_sweep_rect_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +m: Nat,
  +n: Nat,
  +ctx: Ctx,
  +pre: List<&2, GridMove>,
  +suf: List<&2, GridMove>
) -> GridSweepWitnessAt<
  Ctx, ctx,
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m), suf))),
  list_append(~GridMove, pre, list_append(~GridMove, repeat_move(North{}, m), list_append(~GridMove, repeat_move(East{}, n), suf))),
  sqFactor,
  N.nat_mul(m, n),
  rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, count_north(pre), count_east(pre))>:
  match m:
    case 0n:
      MkGridSweepAt{GWRefl{{==}}, {==}, B.PosQ.eq_refl(B.PosQ.one())}
    case 1n+m1:
      grid_sweep_rect_at.step(~Ctx, ~sqFactor, m1, n, ctx, pre, suf,
        grid_sweep_row_at(~Ctx, ~sqFactor, n, ctx, pre, list_append(~GridMove, repeat_move(North{}, m1), suf)),
        grid_sweep_rect_at(~Ctx, ~sqFactor, m1, n, ctx, list_append(~GridMove, pre, Con{North{}, Nil{}}), suf))

# Context-indexed & standalone `m x n` Grid Exchange Witness Types
type GridExchangeWitnessAt<-Ctx: Data, -ctx: Ctx, -m: Nat, -n: Nat, -sqFactor: Ctx -> Nat -> Nat -> B.PosQ> is Data:
  MkGridExchangeAt{
    walk: GridWalk<bottom_right_moves(m, n), top_left_moves(m, n)>,
    hTurns: {GridWalk.turns(bottom_right_moves(m, n), top_left_moves(m, n), walk) == N.nat_mul(m, n) : Nat},
    hFactor: B.PosQ.eq(
      GridWalk.factor_at(~Ctx, ~sqFactor, ctx, bottom_right_moves(m, n), top_left_moves(m, n), walk),
      rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n))
  }

type GridExchangeWitness<-m: Nat, -n: Nat, -sqFactor: Nat -> Nat -> B.PosQ> is Data:
  MkGridExchange{
    walk: GridWalk<bottom_right_moves(m, n), top_left_moves(m, n)>,
    hTurns: {GridWalk.turns(bottom_right_moves(m, n), top_left_moves(m, n), walk) == N.nat_mul(m, n) : Nat},
    hFactor: B.PosQ.eq(
      GridWalk.factor(~sqFactor, bottom_right_moves(m, n), top_left_moves(m, n), walk),
      rect_prod(~sqFactor, m, n, 0n, 0n))
  }

def grid_exchange_of_sweep_at(
  -Ctx: Data,
  -ctx: Ctx,
  -sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  -m: Nat,
  -n: Nat,
  sw: GridSweepWitnessAt<Ctx, ctx, bottom_right_moves(m, n), top_left_moves(m, n), sqFactor, N.nat_mul(m, n), rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n)>
) -> GridExchangeWitnessAt<Ctx, ctx, m, n, sqFactor>:
  match sw:
    case MkGridSweepAt{w, hT, hF}: MkGridExchangeAt{w, hT, hF}

def grid_exchange_rect_at.cast(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  +m: Nat,
  +n: Nat,
  sw: GridSweepWitnessAt<
    Ctx, ctx,
    list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m), Nil{})),
    list_append(~GridMove, repeat_move(North{}, m), list_append(~GridMove, repeat_move(East{}, n), Nil{})),
    sqFactor,
    N.nat_mul(m, n),
    rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n)>
) -> GridExchangeWitnessAt<Ctx, ctx, m, n, sqFactor>:
  +pBR0 = list_append(~GridMove, repeat_move(East{}, n), list_append(~GridMove, repeat_move(North{}, m), Nil{}))
  +pTL0 = list_append(~GridMove, repeat_move(North{}, m), list_append(~GridMove, repeat_move(East{}, n), Nil{}))
  +hBR = Equal.cong(List<&2, GridMove>, List<&2, GridMove>,
    t => list_append(~GridMove, repeat_move(East{}, n), t),
    list_append(~GridMove, repeat_move(North{}, m), Nil{}),
    repeat_move(North{}, m),
    list_append_nil_r(~GridMove, repeat_move(North{}, m)))
  +hTL = Equal.cong(List<&2, GridMove>, List<&2, GridMove>,
    t => list_append(~GridMove, repeat_move(North{}, m), t),
    list_append(~GridMove, repeat_move(East{}, n), Nil{}),
    repeat_move(East{}, n),
    list_append_nil_r(~GridMove, repeat_move(East{}, n)))
  +sw1 = B.Eq.subst(List<&2, GridMove>,
    t => GridSweepWitnessAt<Ctx, ctx, t, pTL0, sqFactor, N.nat_mul(m, n), rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n)>,
    pBR0, bottom_right_moves(m, n), hBR, sw)
  +sw2 = B.Eq.subst(List<&2, GridMove>,
    t => GridSweepWitnessAt<Ctx, ctx, bottom_right_moves(m, n), t, sqFactor, N.nat_mul(m, n), rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n)>,
    pTL0, top_left_moves(m, n), hTL, sw1)
  grid_exchange_of_sweep_at(Ctx, ctx, sqFactor, m, n, sw2)

def grid_exchange_rect_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  +ctx: Ctx,
  +m: Nat,
  +n: Nat
) -> GridExchangeWitnessAt<Ctx, ctx, m, n, sqFactor>:
  grid_exchange_rect_at.cast(~Ctx, ~sqFactor, ctx, m, n, grid_sweep_rect_at(~Ctx, ~sqFactor, m, n, ctx, Nil{}, Nil{}))

def grid_exchange_of_at(
  -sqFactor: Nat -> Nat -> B.PosQ,
  -m: Nat,
  -n: Nat,
  ex: GridExchangeWitnessAt<Unit, Unit{}, m, n, _ => sqFactor>
) -> GridExchangeWitness<m, n, sqFactor>:
  match ex:
    case MkGridExchangeAt{w, hT, hF}: MkGridExchange{w, hT, hF}

# **Theorem 1A (`grid_exchange_rect`)**:
# Transforming `East^n ++ North^m` into `North^m ++ East^n` takes EXACTLY `m * n`
# elementary square turns and multiplies the period/volume by the exact double product
# `prod_{i=0}^{m-1} prod_{j=0}^{n-1} sqFactor(i, j)`!
def grid_exchange_rect(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  +m: Nat,
  +n: Nat
) -> GridExchangeWitness<m, n, sqFactor>:
  grid_exchange_of_at(sqFactor, m, n, grid_exchange_rect_at(~Unit, ~(_ => sqFactor), Unit{}, m, n))

# **Theorem 1B (`grid_exchange_m_squared`)**:
# Square `m x m` specialization taking EXACTLY `m^2 = m * m` elementary square turns!
def grid_exchange_m_squared(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  +m: Nat
) -> GridExchangeWitness<m, m, sqFactor>:
  grid_exchange_rect(~sqFactor, m, m)

# Volume corollaries of `grid_exchange_rect` (forward & Alpöge pullback forms)
def grid_exchange_rect_vol_forward.go(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p2), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p1))),
  +m: Nat,
  +n: Nat,
  ex: GridExchangeWitness<m, n, sqFactor>
) -> B.PosQ.eq(vol(top_left_moves(m, n)), B.PosQ.mul(rect_prod(~sqFactor, m, n, 0n, 0n), vol(bottom_right_moves(m, n)))):
  match ex:
    case MkGridExchange{+w, _, hF}:
      B.PosQ.eq_trans(
        vol(top_left_moves(m, n)),
        B.PosQ.mul(GridWalk.factor(~sqFactor, bottom_right_moves(m, n), top_left_moves(m, n), w), vol(bottom_right_moves(m, n))),
        B.PosQ.mul(rect_prod(~sqFactor, m, n, 0n, 0n), vol(bottom_right_moves(m, n))),
        grid_walk_vol_forward(~sqFactor, ~vol, ~hTurn, bottom_right_moves(m, n), top_left_moves(m, n), w),
        W.PosQ.mul_congr(
          GridWalk.factor(~sqFactor, bottom_right_moves(m, n), top_left_moves(m, n), w),
          rect_prod(~sqFactor, m, n, 0n, 0n),
          vol(bottom_right_moves(m, n)), vol(bottom_right_moves(m, n)),
          hF, B.PosQ.eq_refl(vol(bottom_right_moves(m, n)))))

def grid_exchange_rect_vol_forward(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p2), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p1))),
  +m: Nat,
  +n: Nat
) -> B.PosQ.eq(vol(top_left_moves(m, n)), B.PosQ.mul(rect_prod(~sqFactor, m, n, 0n, 0n), vol(bottom_right_moves(m, n)))):
  grid_exchange_rect_vol_forward.go(~sqFactor, ~vol, ~hTurn, m, n, grid_exchange_rect(~sqFactor, m, n))

def grid_exchange_rect_vol_at.go(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  ~vol: Ctx -> List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+ctx: Ctx -> @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(ctx, p1), B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, t), vol(ctx, p2))),
  +ctx: Ctx,
  +m: Nat,
  +n: Nat,
  ex: GridExchangeWitnessAt<Ctx, ctx, m, n, sqFactor>
) -> B.PosQ.eq(vol(ctx, bottom_right_moves(m, n)), B.PosQ.mul(rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n), vol(ctx, top_left_moves(m, n)))):
  match ex:
    case MkGridExchangeAt{+w, _, hF}:
      B.PosQ.eq_trans(
        vol(ctx, bottom_right_moves(m, n)),
        B.PosQ.mul(GridWalk.factor_at(~Ctx, ~sqFactor, ctx, bottom_right_moves(m, n), top_left_moves(m, n), w), vol(ctx, top_left_moves(m, n))),
        B.PosQ.mul(rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n), vol(ctx, top_left_moves(m, n))),
        grid_walk_vol_backward_at(~Ctx, ~sqFactor, ~vol, ~hTurn, ctx, bottom_right_moves(m, n), top_left_moves(m, n), w),
        W.PosQ.mul_congr(
          GridWalk.factor_at(~Ctx, ~sqFactor, ctx, bottom_right_moves(m, n), top_left_moves(m, n), w),
          rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n),
          vol(ctx, top_left_moves(m, n)), vol(ctx, top_left_moves(m, n)),
          hF, B.PosQ.eq_refl(vol(ctx, top_left_moves(m, n)))))

def grid_exchange_rect_vol_at(
  ~Ctx: Data,
  ~sqFactor: Ctx -> Nat -> Nat -> B.PosQ,
  ~vol: Ctx -> List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+ctx: Ctx -> @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(ctx, p1), B.PosQ.mul(grid_turn_factor_at(~Ctx, ~sqFactor, ctx, p1, p2, t), vol(ctx, p2))),
  +ctx: Ctx,
  +m: Nat,
  +n: Nat
) -> B.PosQ.eq(vol(ctx, bottom_right_moves(m, n)), B.PosQ.mul(rect_prod_at(~Ctx, ~sqFactor, m, n, ctx, 0n, 0n), vol(ctx, top_left_moves(m, n)))):
  grid_exchange_rect_vol_at.go(~Ctx, ~sqFactor, ~vol, ~hTurn, ctx, m, n, grid_exchange_rect_at(~Ctx, ~sqFactor, ctx, m, n))

def grid_exchange_rect_vol(
  ~sqFactor: Nat -> Nat -> B.PosQ,
  ~vol: List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p1), B.PosQ.mul(grid_turn_factor(~sqFactor, p1, p2, t), vol(p2))),
  +m: Nat,
  +n: Nat
) -> B.PosQ.eq(vol(bottom_right_moves(m, n)), B.PosQ.mul(rect_prod(~sqFactor, m, n, 0n, 0n), vol(top_left_moves(m, n)))):
  grid_exchange_rect_vol_at(~Unit, ~(_ => sqFactor), ~(_ => vol), ~(_ => hTurn), Unit{}, m, n)

# --- Alpöge's Chain Volume Factorization in `W.WalletSystem` Height Calculus ---

def family_prod_range(
  ~W: W.WalletSystem,
  ~liftRatio: Nat -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  count: Nat,
  +start: Nat
) -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W):
  match count:
    case 0n: W.unitFamily(~W)
    case 1n+k: W.mulFamily(~W, liftRatio(start), family_prod_range(~W, ~liftRatio, k, 1n+start))

def localNorm_family_prod_range(
  ~W: W.WalletSystem,
  ~liftRatio: Nat -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  +count: Nat,
  +p: W.WalletSystem.Place(W),
  +start: Nat
) -> B.PosQ.eq(
  W.WalletSystem.localNorm(W, p, family_prod_range(~W, ~liftRatio, count, start, p)),
  posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), count, p, start)
):
  match count:
    case 0n: W.WalletSystem.local_one(W, p)
    case 1n+k:
      +hd = liftRatio(start, p)
      +tl = family_prod_range(~W, ~liftRatio, k, 1n+start, p)
      B.PosQ.eq_trans(
        W.WalletSystem.localNorm(W, p, W.WalletSystem.mulC(W, hd, tl)),
        B.PosQ.mul(W.WalletSystem.localNorm(W, p, hd), W.WalletSystem.localNorm(W, p, tl)),
        B.PosQ.mul(W.WalletSystem.localNorm(W, p, hd),
          posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), k, p, 1n+start)),
        W.WalletSystem.local_mul(W, p, hd, tl),
        W.PosQ.mul_congr(
          W.WalletSystem.localNorm(W, p, hd), W.WalletSystem.localNorm(W, p, hd),
          W.WalletSystem.localNorm(W, p, tl),
          posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), k, p, 1n+start),
          B.PosQ.eq_refl(W.WalletSystem.localNorm(W, p, hd)),
          localNorm_family_prod_range(~W, ~liftRatio, k, p, 1n+start)))

def heightLe_prod_range(
  ~W: W.WalletSystem,
  ~C_j: Nat -> B.PosQ,
  ~liftRatio: Nat -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~hLifts: @+j: Nat -> W.HeightLe<W, C_j(j), liftRatio(j)>,
  +count: Nat,
  +start: Nat
) -> W.HeightLe<W, posq_prod_range(~C_j, count, start), family_prod_range(~W, ~liftRatio, count, start)>:
  match count:
    case 0n: W.heightLe_one(~W)
    case 1n+k:
      W.heightLe_mul(~W,
        C_j(start),
        posq_prod_range(~C_j, k, 1n+start),
        liftRatio(start),
        family_prod_range(~W, ~liftRatio, k, 1n+start),
        hLifts(start),
        heightLe_prod_range(~W, ~C_j, ~liftRatio, ~hLifts, k, 1n+start))

# Pointwise factorization helper: if at every place `p`,
#   `|chainRatio(p)|_p = |cRatio(p)|_p * prod_{j=1}^m |liftRatio(j, p)|_p`
# then `HeightLe W C_const cRatio` and `HeightLe W (C_j j) (liftRatio j)` combine to
# `HeightLe W (C_const * prod_{j=1}^m C_j) chainRatio`!
def chain_volume_height_from_factorization(
  ~W: W.WalletSystem,
  ~m: Nat,
  ~C_const: B.PosQ,
  ~C_j: Nat -> B.PosQ,
  ~cRatio: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~liftRatio: Nat -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~chainRatio: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~hFact: @+p: W.WalletSystem.Place(W) ->
    B.PosQ.eq(
      W.WalletSystem.localNorm(W, p, chainRatio(p)),
      B.PosQ.mul(
        W.WalletSystem.localNorm(W, p, cRatio(p)),
        posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n))),
  ~hLifts: @+j: Nat -> W.HeightLe<W, C_j(j), liftRatio(j)>,
  hConst: W.HeightLe<W, C_const, cRatio>
) -> W.HeightLe<W, B.PosQ.mul(C_const, posq_prod_range(~C_j, m, 1n)), chainRatio>:
  hLiftsProd = heightLe_prod_range(~W, ~C_j, ~liftRatio, ~hLifts, m, 1n)
  hMul = W.heightLe_mul(~W,
    C_const, posq_prod_range(~C_j, m, 1n),
    cRatio, family_prod_range(~W, ~liftRatio, m, 1n),
    hConst, hLiftsProd)
  W.heightLe_mono_eq_fn(~W,
    ~(W.mulFamily(~W, cRatio, family_prod_range(~W, ~liftRatio, m, 1n))),
    ~chainRatio,
    ~(+p => (
      +nChain = W.WalletSystem.localNorm(W, p, chainRatio(p))
      +nC = W.WalletSystem.localNorm(W, p, cRatio(p))
      +nProd = posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n)
      +nFam = W.WalletSystem.localNorm(W, p, family_prod_range(~W, ~liftRatio, m, 1n, p))
      +nMul = W.WalletSystem.localNorm(W, p, W.mulFamily(~W, cRatio, family_prod_range(~W, ~liftRatio, m, 1n), p))
      B.PosQ.le_of_eq(nChain, nMul,
        B.PosQ.eq_trans(nChain, B.PosQ.mul(nC, nProd), nMul, hFact(p),
          B.PosQ.eq_trans(B.PosQ.mul(nC, nProd), B.PosQ.mul(nC, nFam), nMul,
            W.PosQ.mul_congr(nC, nC, nProd, nFam, B.PosQ.eq_refl(nC),
              B.PosQ.eq_sym(nFam, nProd, localNorm_family_prod_range(~W, ~liftRatio, m, p, 1n))),
            B.PosQ.eq_sym(nMul, B.PosQ.mul(nC, nFam),
              W.WalletSystem.local_mul(W, p, cRatio(p), family_prod_range(~W, ~liftRatio, m, 1n, p))))))
    )),
    B.PosQ.mul(C_const, posq_prod_range(~C_j, m, 1n)),
    hMul)

# **Theorem 1C (`chain_volume_factors_into_m_lifts`)**:
# End-to-end specialization of the `m x m` commuting-square grid exchange to Alpöge's
# chain volume factorization in `W.WalletSystem` height calculus!
# At every place `p`, if the local `m x m` path volume `vol(p)` satisfies the elementary
# square-turn law with `sqFactor(p)`, `vol(p, first) = |chainRatio(p)|_p`,
# `c_total(p) = prod_{i,j < m} sqFactor(p, i, j) = |cRatio(p)|_p`, and
# `vol(p, last) = prod_{j=1}^m |liftRatio(j, p)|_p`, then combining `HeightLe W C_const cRatio`
# with `m` single-lift bounds `HeightLe W (C_j j) (liftRatio j)` constructively proves
# `HeightLe W (C_const * prod_{j=1}^m C_j) chainRatio`!
def chain_volume_factors_into_m_lifts(
  ~W: W.WalletSystem,
  ~m: Nat,
  ~C_const: B.PosQ,
  ~C_j: Nat -> B.PosQ,
  ~cRatio: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~liftRatio: Nat -> W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~chainRatio: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~sqFactor: W.WalletSystem.Place(W) -> Nat -> Nat -> B.PosQ,
  ~vol: W.WalletSystem.Place(W) -> List<&2, GridMove> -> B.PosQ,
  ~hTurn: @+p: W.WalletSystem.Place(W) ->
    @+p1: List<&2, GridMove> -> @+p2: List<&2, GridMove> -> @+t: SquareTurn<p1, p2> ->
    B.PosQ.eq(vol(p, p1), B.PosQ.mul(grid_turn_factor_at(~W.WalletSystem.Place(W), ~sqFactor, p, p1, p2, t), vol(p, p2))),
  ~hFirst: @+p: W.WalletSystem.Place(W) ->
    B.PosQ.eq(W.WalletSystem.localNorm(W, p, chainRatio(p)), vol(p, bottom_right_moves(m, m))),
  ~hConstGrid: @+p: W.WalletSystem.Place(W) ->
    B.PosQ.eq(rect_prod_at(~W.WalletSystem.Place(W), ~sqFactor, m, m, p, 0n, 0n), W.WalletSystem.localNorm(W, p, cRatio(p))),
  ~hLast: @+p: W.WalletSystem.Place(W) ->
    B.PosQ.eq(vol(p, top_left_moves(m, m)),
      posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n)),
  ~hLifts: @+j: Nat -> W.HeightLe<W, C_j(j), liftRatio(j)>,
  hConst: W.HeightLe<W, C_const, cRatio>
) -> W.HeightLe<W, B.PosQ.mul(C_const, posq_prod_range(~C_j, m, 1n)), chainRatio>:
  chain_volume_height_from_factorization(~W, ~m, ~C_const, ~C_j, ~cRatio, ~liftRatio, ~chainRatio,
    ~(+p => (
      +hEx = grid_exchange_rect_vol_at(~W.WalletSystem.Place(W), ~sqFactor, ~vol, ~hTurn, p, m, m)
      B.PosQ.eq_trans(
        W.WalletSystem.localNorm(W, p, chainRatio(p)),
        vol(p, bottom_right_moves(m, m)),
        B.PosQ.mul(W.WalletSystem.localNorm(W, p, cRatio(p)),
          posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n)),
        hFirst(p),
        B.PosQ.eq_trans(
          vol(p, bottom_right_moves(m, m)),
          B.PosQ.mul(rect_prod_at(~W.WalletSystem.Place(W), ~sqFactor, m, m, p, 0n, 0n), vol(p, top_left_moves(m, m))),
          B.PosQ.mul(W.WalletSystem.localNorm(W, p, cRatio(p)),
            posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n)),
          hEx,
          W.PosQ.mul_congr(
            rect_prod_at(~W.WalletSystem.Place(W), ~sqFactor, m, m, p, 0n, 0n), W.WalletSystem.localNorm(W, p, cRatio(p)),
            vol(p, top_left_moves(m, m)),
            posq_prod_range_at(~W.WalletSystem.Place(W), ~(q => j => W.WalletSystem.localNorm(W, q, liftRatio(j, q))), m, p, 1n),
            hConstGrid(p), hLast(p))))
    )),
    ~hLifts, hConst)

# ----------------------------------------------------------------------------
# 2. Kummer-Chart Exponent Walk (`SafeMoves`, `CutExponentBounds`, `FewLowJumps`)
# ----------------------------------------------------------------------------

# --- Safe Moves: nonzero weight differences not divisible by `p` ---

def is_safe_move_bool.go(+diff: Nat, +p: Nat) -> Bool:
  match diff p:
    case 0n _: False{}
    case 1n+_ 0n: False{}
    case 1n+d1 1n+p1: Bool.not(N.div_bool(p1, 1n+d1))

def is_safe_move_bool(+p: Nat, +w1: Nat, +w2: Nat) -> Bool:
  is_safe_move_bool.go(nat_abs_diff(w1, w2), p)

def IsSafeMove(p: Nat, w1: Nat, w2: Nat) -> Data:
  {is_safe_move_bool(p, w1, w2) == True{} : Bool}

def safe_move_sound.go(+diff: Nat, +p: Nat, h: {is_safe_move_bool.go(diff, p) == True{} : Bool}) ->
  B.PAnd<&2, &0, N.NatLe(1n, diff), B.Not(N.Divides(p, diff))>:
  match diff p h:
    case 0n _ hf:
      B.Empty.elim(B.PAnd<&2, &0, N.NatLe(1n, 0n), B.Not(N.Divides(p, 0n))>, N.bool_false_ne_true(hf))
    case 1n+d1 0n hf:
      B.Empty.elim(B.PAnd<&2, &0, N.NatLe(1n, 1n+d1), B.Not(N.Divides(0n, 1n+d1))>, N.bool_false_ne_true(hf))
    case 1n+d1 1n+p1 ht:
      +hf = N.bool_not_true_imp_false(N.div_bool(p1, 1n+d1), ht)
      B.AndIntro{B.ExIntro{d1, {==}}, hdiv => N.div_bool_false_not_div(p1, 1n+d1, hf, hdiv)}

def safe_move_sound(+p: Nat, +w1: Nat, +w2: Nat, h: IsSafeMove(p, w1, w2)) ->
  B.PAnd<&2, &0, N.NatLe(1n, nat_abs_diff(w1, w2)), B.Not(N.Divides(p, nat_abs_diff(w1, w2)))>:
  safe_move_sound.go(nat_abs_diff(w1, w2), p, h)

def nat_abs_diff_self(+a: Nat) -> {nat_abs_diff(a, a) == 0n : Nat}:
  match a:
    case 0n: {==}
    case 1n+a1: nat_abs_diff_self(a1)

def nat_pos_ne_zero(+n: Nat, hpos: N.NatLe(1n, n), h0: {n == 0n : Nat}) -> Empty:
  match hpos:
    case B.ExIntro{+d, hd}:
      N.nat_succ_ne_zero(d, Equal.trans(Nat, 1n+d, n, 0n, hd, h0))

def safe_move_ne(+p: Nat, +w1: Nat, +w2: Nat, h: IsSafeMove(p, w1, w2), heq: {w1 == w2 : Nat}) -> Empty:
  +hpos = B.PAnd.fst(&2, &0, N.NatLe(1n, nat_abs_diff(w1, w2)), B.Not(N.Divides(p, nat_abs_diff(w1, w2))),
    safe_move_sound(p, w1, w2, h))
  +h0 = Equal.trans(Nat, nat_abs_diff(w1, w2), nat_abs_diff(w1, w1), 0n,
    Equal.cong(Nat, Nat, t => nat_abs_diff(w1, t), w2, w1, Equal.sym(Nat, w1, w2, heq)),
    nat_abs_diff_self(w1))
  nat_pos_ne_zero(nat_abs_diff(w1, w2), hpos, h0)

# --- Sparse Thick / b-Letter Positions: Gap-Separated Windows Imply No 3-AP ---

def HasStepGapFrom(ps: List<&2, Nat>, gap: Nat, prev: Nat) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+x, rest}:
      B.PAnd<&2, &2, N.NatLe(Nat.add(prev, gap), x), HasStepGapFrom(rest, gap, x)>

def HasStepGap(gap: Nat, ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}: Unit
    case Con{+x, rest}: HasStepGapFrom(rest, gap, x)

def has_step_gap_tail(+ps: List<&2, Nat>, +gap: Nat, +prev: Nat, h: HasStepGapFrom(ps, gap, prev)) ->
  HasStepGap(gap, ps):
  match ps h:
    case Nil{} _: Unit{}
    case Con{_, _} B.AndIntro{_, hrest}: hrest

def gap_from_in_le(+ps: List<&2, Nat>, +gap: Nat, +prev: Nat, +y: Nat,
  hgap: HasStepGapFrom(ps, gap, prev), hin: PV.InNatList(y, ps)) -> N.NatLe(Nat.add(prev, gap), y):
  match ps hgap hin:
    case Nil{} _ e: B.Empty.elim(N.NatLe(Nat.add(prev, gap), y), e)
    case Con{+x, _} B.AndIntro{hpx, _} B.OrL{hyx}:
      B.Eq.subst(Nat, t => N.NatLe(Nat.add(prev, gap), t), x, y, Equal.sym(Nat, y, x, hyx), hpx)
    case Con{+x, +rest} B.AndIntro{hpx, hrest} B.OrR{hin_rest}:
      N.nat_le_trans(Nat.add(prev, gap), x, y, hpx,
        N.nat_le_trans(x, Nat.add(x, gap), y, B.ExIntro{gap, {==}},
          gap_from_in_le(rest, gap, x, y, hrest, hin_rest)))

def nat_le_add_pos_absurd(+x: Nat, +k: Nat, h: N.NatLe(Nat.add(x, 1n+k), x)) -> Empty:
  match h:
    case B.ExIntro{+d, hd}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(x, Nat.add(k, d)), Nat.add(Nat.add(x, 1n+k), d), x,
        Equal.trans(Nat, 1n+Nat.add(x, Nat.add(k, d)), Nat.add(x, 1n+Nat.add(k, d)), Nat.add(Nat.add(x, 1n+k), d),
          Equal.sym(Nat, Nat.add(x, 1n+Nat.add(k, d)), 1n+Nat.add(x, Nat.add(k, d)), N.nat_add_succ_r(x, Nat.add(k, d))),
          Equal.sym(Nat, Nat.add(Nat.add(x, 1n+k), d), Nat.add(x, 1n+Nat.add(k, d)), N.nat_add_assoc(x, 1n+k, d))),
        hd)
      N.nat_lt_irrefl(x, B.ExIntro{Nat.add(k, d), h1})

def nat_lt_of_succ_le(+k: Nat, +d: Nat, h: N.NatLe(1n+k, d)) -> N.NatLt(k, d):
  match h:
    case B.ExIntro{+g, hg}: B.ExIntro{g, hg}

def nat_add_pos_ne_self(+x: Nat, +d: Nat, hd1: N.NatLe(1n, d), heq: {Nat.add(x, d) == x : Nat}) -> Empty:
  match hd1:
    case B.ExIntro{+d0, hd0}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(x, d0), Nat.add(x, 1n+d0), x,
        Equal.sym(Nat, Nat.add(x, 1n+d0), 1n+Nat.add(x, d0), N.nat_add_succ_r(x, d0)),
        Equal.trans(Nat, Nat.add(x, 1n+d0), Nat.add(x, d), x,
          Equal.cong(Nat, Nat, t => Nat.add(x, t), 1n+d0, d, hd0), heq))
      N.nat_lt_irrefl(x, B.ExIntro{d0, h1})

def gap_separated_no_close_pair(
  +ps: List<&2, Nat>,
  +k: Nat,
  hgap: HasStepGap(1n+k, ps),
  +x: Nat,
  +d: Nat,
  hd1: N.NatLe(1n, d),
  hdk: N.NatLe(d, k),
  hx: PV.InNatList(x, ps),
  hxd: PV.InNatList(Nat.add(x, d), ps)
) -> Empty:
  match ps hgap hx hxd:
    case Nil{} _ e _: e
    case Con{+h, +rest} hgap_r B.OrL{hxh} B.OrL{hxdh}:
      nat_add_pos_ne_self(x, d, hd1, Equal.trans(Nat, Nat.add(x, d), h, x, hxdh, Equal.sym(Nat, x, h, hxh)))
    case Con{+h, +rest} hgap_r B.OrL{hxh} B.OrR{hin_xd}:
      +h1 = gap_from_in_le(rest, 1n+k, h, Nat.add(x, d), hgap_r, hin_xd)
      +h2 = B.Eq.subst(Nat, t => N.NatLe(Nat.add(t, 1n+k), Nat.add(x, d)), h, x, Equal.sym(Nat, x, h, hxh), h1)
      +h3 = PV.nat_le_add_cancel_l(x, 1n+k, d, h2)
      N.nat_lt_not_le(k, d, nat_lt_of_succ_le(k, d, h3), hdk)
    case Con{+h, +rest} hgap_r B.OrR{hin_x} B.OrL{hxdh}:
      +h1 = gap_from_in_le(rest, 1n+k, h, x, hgap_r, hin_x)
      +h2 = B.Eq.subst(Nat, t => N.NatLe(Nat.add(t, 1n+k), x), h, Nat.add(x, d), Equal.sym(Nat, Nat.add(x, d), h, hxdh), h1)
      +h3 = B.Eq.subst(Nat, t => N.NatLe(t, x), Nat.add(Nat.add(x, d), 1n+k), Nat.add(x, 1n+Nat.add(d, k)),
        Equal.trans(Nat, Nat.add(Nat.add(x, d), 1n+k), Nat.add(x, Nat.add(d, 1n+k)), Nat.add(x, 1n+Nat.add(d, k)),
          N.nat_add_assoc(x, d, 1n+k),
          Equal.cong(Nat, Nat, t => Nat.add(x, t), Nat.add(d, 1n+k), 1n+Nat.add(d, k), N.nat_add_succ_r(d, k))), h2)
      nat_le_add_pos_absurd(x, Nat.add(d, k), h3)
    case Con{+h, +rest} hgap_r B.OrR{hin_x} B.OrR{hin_xd}:
      gap_separated_no_close_pair(rest, k, has_step_gap_tail(rest, 1n+k, h, hgap_r), x, d, hd1, hdk, hin_x, hin_xd)

# No 3-term arithmetic progression of step `1 <= d <= k` in `ps`
def No3APStep(k: Nat, ps: List<&2, Nat>) -> Type:
  @+x: Nat -> @+d: Nat ->
    N.NatLe(1n, d) -> N.NatLe(d, k) ->
    PV.InNatList(x, ps) ->
    PV.InNatList(Nat.add(x, d), ps) ->
    PV.InNatList(Nat.add(x, Nat.add(d, d)), ps) ->
    Empty

def gap_separated_imp_no_3ap(+ps: List<&2, Nat>, +k: Nat, hgap: HasStepGap(1n+k, ps)) -> No3APStep(k, ps):
  +x => +d => hd1 => hdk => hx => hxd => _ =>
    gap_separated_no_close_pair(ps, k, hgap, x, d, hd1, hdk, hx, hxd)

# --- Kummer-Chart Weight Profile, Cut Walk & Crystalline Defect Bounds ---

type JumpSign is Data:
  PosJump{}
  NonPosJump{}

type JumpTier is Data:
  LowJump{}
  SafeHighJump{}

type KummerJump is Data:
  KJ{
    pos: Nat,
    sign: JumpSign,
    weight: Nat,
    tier: JumpTier,
    isThick: Bool
  }

def KummerJump.pos(j: KummerJump) -> Nat:
  KJ{pos, _, _, _, _} = j
  pos

def KummerJump.weight(j: KummerJump) -> Nat:
  KJ{_, _, weight, _, _} = j
  weight

def kummer_rank(jumps: List<&2, KummerJump>) -> Nat:
  match jumps:
    case Nil{}: 0n
    case Con{_, rest}: 1n+kummer_rank(rest)

def count_neg_jumps(jumps: List<&2, KummerJump>) -> Nat:
  match jumps:
    case Nil{}: 0n
    case Con{KJ{_, PosJump{}, _, _, _}, rest}: count_neg_jumps(rest)
    case Con{KJ{_, NonPosJump{}, _, _, _}, rest}: 1n+count_neg_jumps(rest)

def count_low_jumps(jumps: List<&2, KummerJump>) -> Nat:
  match jumps:
    case Nil{}: 0n
    case Con{KJ{_, _, _, LowJump{}, _}, rest}: 1n+count_low_jumps(rest)
    case Con{KJ{_, _, _, SafeHighJump{}, _}, rest}: count_low_jumps(rest)

def kummer_thick_bit(isThick: Bool) -> Nat:
  match isThick:
    case False{}: 0n
    case True{}: 1n

def kummer_tier_bit(tier: JumpTier) -> Nat:
  match tier:
    case LowJump{}: 1n
    case SafeHighJump{}: 0n

def count_thick_jumps(jumps: List<&2, KummerJump>) -> Nat:
  match jumps:
    case Nil{}: 0n
    case Con{KJ{_, _, _, _, isThick}, rest}: Nat.add(kummer_thick_bit(isThick), count_thick_jumps(rest))

def thick_positions(jumps: List<&2, KummerJump>) -> List<&2, Nat>:
  match jumps:
    case Nil{}: Nil{}
    case Con{KJ{pos, _, _, _, True{}}, rest}: Con{pos, thick_positions(rest)}
    case Con{KJ{_, _, _, _, False{}}, rest}: thick_positions(rest)

def count_thick_le_rank(+jumps: List<&2, KummerJump>) -> N.NatLe(count_thick_jumps(jumps), kummer_rank(jumps)):
  match jumps:
    case Nil{}: B.ExIntro{0n, {==}}
    case Con{KJ{_, _, _, _, True{}}, rest}:
      PV.nat_le_succ_cong(count_thick_jumps(rest), kummer_rank(rest), count_thick_le_rank(rest))
    case Con{KJ{_, _, _, _, False{}}, rest}:
      N.nat_le_trans(count_thick_jumps(rest), kummer_rank(rest), 1n+kummer_rank(rest),
        count_thick_le_rank(rest),
        B.ExIntro{1n, Equal.trans(Nat, Nat.add(kummer_rank(rest), 1n), 1n+Nat.add(kummer_rank(rest), 0n), 1n+kummer_rank(rest),
          N.nat_add_succ_r(kummer_rank(rest), 0n),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(kummer_rank(rest), 0n), kummer_rank(rest), N.nat_add_zero_r(kummer_rank(rest))))})

def AllLowJumpsBounded(jumps: List<&2, KummerJump>, W_max: Nat) -> Data:
  match jumps:
    case Nil{}: Unit
    case Con{KJ{_, _, w, LowJump{}, _}, rest}:
      B.PAnd<&2, &2, N.NatLe(w, W_max), AllLowJumpsBounded(rest, W_max)>
    case Con{KJ{_, _, _, SafeHighJump{}, _}, rest}:
      AllLowJumpsBounded(rest, W_max)

def SafeHighOrigin(p: Nat, j: KummerJump) -> Data:
  match j:
    case KJ{_, _, _, LowJump{}, _}: Unit
    case KJ{_, _, w, SafeHighJump{}, _}: IsSafeMove(p, 0n, w)

def SafeAdjacentMove(p: Nat, j1: KummerJump, j2: KummerJump) -> Data:
  match j1 j2:
    case KJ{_, _, _, LowJump{}, _} KJ{_, _, _, LowJump{}, _}: Unit
    case KJ{_, _, w1, _, _} KJ{_, _, w2, _, _}: IsSafeMove(p, w1, w2)

def AllSafeHighMovesFrom(jumps: List<&2, KummerJump>, p: Nat, prev: KummerJump) -> Data:
  match jumps:
    case Nil{}: Unit
    case Con{+j, rest}:
      B.PAnd<&2, &2, SafeHighOrigin(p, j),
        B.PAnd<&2, &2, SafeAdjacentMove(p, prev, j), AllSafeHighMovesFrom(rest, p, j)>>

def AllSafeHighMoves(p: Nat, jumps: List<&2, KummerJump>) -> Data:
  match jumps:
    case Nil{}: Unit
    case Con{+j, rest}:
      B.PAnd<&2, &2, SafeHighOrigin(p, j), AllSafeHighMovesFrom(rest, p, j)>

# Exact Kummer-chart cut walk step cost & total crystalline defect exponent
def cut_window_cost(+windowWidth: Nat, isThick: Bool) -> Nat:
  match isThick:
    case False{}: windowWidth
    case True{}: 1n+windowWidth

def kummer_step_defect(+p: Nat, +windowWidth: Nat, j: KummerJump) -> Nat:
  match j:
    case KJ{_, PosJump{}, _, _, _}: 0n
    case KJ{_, NonPosJump{}, w, LowJump{}, isThick}:
      Nat.add(1n+nat_div(p, w), cut_window_cost(windowWidth, isThick))
    case KJ{_, NonPosJump{}, _, SafeHighJump{}, isThick}:
      cut_window_cost(windowWidth, isThick)

def kummer_walk_defect(jumps: List<&2, KummerJump>, +p: Nat, +windowWidth: Nat) -> Nat:
  match jumps:
    case Nil{}: 0n
    case Con{j, rest}:
      Nat.add(kummer_step_defect(p, windowWidth, j), kummer_walk_defect(rest, p, windowWidth))

# Verified finite Kummer-chart weight profile (`p >= 5` prime, bounded low jumps,
# safe high moves, and gap-separated sparse thick / b-letter positions)
type KummerProfile is Data:
  MkKummerProfile{
    p: Nat,
    hp: N.IsPrime(p),
    hp5: N.NatLe(5n, p),
    windowWidth: Nat,
    W_max: Nat,
    jumps: List<&2, KummerJump>,
    hLowBound: AllLowJumpsBounded(jumps, W_max),
    hSafeHigh: AllSafeHighMoves(p, jumps),
    hSparseThick: HasStepGap(1n+windowWidth, thick_positions(jumps))
  }

# **Theorem 2A (`kummer_walk_zero_loss_pos_weights`)**:
# When all Hodge-Tate jumps are positive (`count_neg_jumps(jumps) == 0`),
# the total crystalline defect of the Kummer-chart walk is identically `0`!
def kummer_walk_zero_loss_pos_weights(
  +jumps: List<&2, KummerJump>,
  +p: Nat,
  +windowWidth: Nat,
  hNoNeg: {count_neg_jumps(jumps) == 0n : Nat}
) -> {kummer_walk_defect(jumps, p, windowWidth) == 0n : Nat}:
  match jumps hNoNeg:
    case Nil{} _: {==}
    case Con{KJ{_, PosJump{}, _, _, _}, rest} h0:
      kummer_walk_zero_loss_pos_weights(rest, p, windowWidth, h0)
    case Con{KJ{pos, NonPosJump{}, w, tier, isThick}, rest} h0:
      B.Empty.elim(
        {kummer_walk_defect(Con{KJ{pos, NonPosJump{}, w, tier, isThick}, rest}, p, windowWidth) == 0n : Nat},
        N.nat_succ_ne_zero(count_neg_jumps(rest), h0))

def kummer_walk_zero_loss_pos_weights_q(
  +jumps: List<&2, KummerJump>,
  +p: Nat,
  +windowWidth: Nat,
  hNoNeg: {count_neg_jumps(jumps) == 0n : Nat}
) -> B.Q.eq(N.q_of_nat(kummer_walk_defect(jumps, p, windowWidth)), B.Q.zero()):
  N.q_of_nat_congr(kummer_walk_defect(jumps, p, windowWidth), 0n,
    kummer_walk_zero_loss_pos_weights(jumps, p, windowWidth, hNoNeg))

# Per-step rational bound helper for `kummer_walk_defect_bound_sparse`
def kummer_low_unit_cap(+p: Nat, +W_max: Nat) -> B.Q:
  B.Q.add(B.Q.one(), B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)))

def kummer_low_unit_cap_nonneg(+p: Nat, +W_max: Nat) -> B.Q.nonneg(kummer_low_unit_cap(p, W_max)):
  B.Q.add_nonneg(B.Q.one(), B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)),
    B.Q.nonneg_one(),
    B.Q.mul_nonneg(N.q_of_nat(W_max), B.Q.inv_posq(PV.posq_of_nat_pos(p)),
      N.q_of_nat_nonneg(W_max), B.PosQ.q_nonneg(B.PosQ.inv(PV.posq_of_nat_pos(p)))))

def kummer_low_step_le(+p: Nat, +w: Nat, +W_max: Nat, hp: N.NatLe(1n, p), hw: N.NatLe(w, W_max)) ->
  B.Q.le(N.q_of_nat(1n+nat_div(p, w)), kummer_low_unit_cap(p, W_max)):
  +hdiv = B.Q.le_trans(
    N.q_of_nat(nat_div(p, w)),
    B.Q.div_posq(N.q_of_nat(w), PV.posq_of_nat_pos(p)),
    B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)),
    q_nat_div_le_div_posq(p, w, hp),
    B.Q.le_mul_nonneg(N.q_of_nat(w), N.q_of_nat(W_max), B.Q.inv_posq(PV.posq_of_nat_pos(p)),
      q_of_nat_le(w, W_max, hw), B.PosQ.q_nonneg(B.PosQ.inv(PV.posq_of_nat_pos(p)))))
  B.Q.le_rw(
    B.Q.add(B.Q.one(), N.q_of_nat(nat_div(p, w))), N.q_of_nat(1n+nat_div(p, w)),
    kummer_low_unit_cap(p, W_max), kummer_low_unit_cap(p, W_max),
    B.Q.eq_sym(N.q_of_nat(1n+nat_div(p, w)), B.Q.add(B.Q.one(), N.q_of_nat(nat_div(p, w))),
      N.q_of_nat_succ_eq(nat_div(p, w))),
    B.Q.eq_refl(kummer_low_unit_cap(p, W_max)),
    B.Q.le_add_le(B.Q.one(), B.Q.one(), N.q_of_nat(nat_div(p, w)),
      B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)),
      B.Q.le_refl(B.Q.one()), hdiv))

def LowWeightBound(tier: JumpTier, w: Nat, W_max: Nat) -> Data:
  match tier:
    case LowJump{}: N.NatLe(w, W_max)
    case SafeHighJump{}: Unit

def kummer_cut_cost_q_eq(+windowWidth: Nat, +isThick: Bool) ->
  B.Q.eq(N.q_of_nat(cut_window_cost(windowWidth, isThick)),
         B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)))):
  match isThick:
    case False{}:
      B.Q.eq_sym(B.Q.add(N.q_of_nat(windowWidth), B.Q.zero()), N.q_of_nat(windowWidth),
        B.Q.add_zero_r(N.q_of_nat(windowWidth)))
    case True{}:
      B.Q.eq_trans(N.q_of_nat(1n+windowWidth), B.Q.add(B.Q.one(), N.q_of_nat(windowWidth)),
        B.Q.add(N.q_of_nat(windowWidth), B.Q.one()),
        N.q_of_nat_succ_eq(windowWidth),
        B.Q.add_comm(B.Q.one(), N.q_of_nat(windowWidth)))

def kummer_step_combine_le(
  +stepD: Nat, +restD: Nat,
  +cLow: Nat, +dLow: Nat,
  +cRank: Nat,
  +cThick: Nat, +dThick: Nat,
  +capLow: B.Q, +windowWidth: Nat,
  hStep: B.Q.le(N.q_of_nat(stepD),
    B.Q.add(B.Q.mul(N.q_of_nat(dLow), capLow),
            B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(dThick)))),
  hRest: B.Q.le(N.q_of_nat(restD),
    B.Q.add(B.Q.mul(N.q_of_nat(cLow), capLow),
            B.Q.add(B.Q.mul(N.q_of_nat(cRank), N.q_of_nat(windowWidth)), N.q_of_nat(cThick))))
) -> B.Q.le(
  N.q_of_nat(Nat.add(stepD, restD)),
  B.Q.add(
    B.Q.mul(N.q_of_nat(Nat.add(dLow, cLow)), capLow),
    B.Q.add(
      B.Q.mul(N.q_of_nat(1n+cRank), N.q_of_nat(windowWidth)),
      N.q_of_nat(Nat.add(dThick, cThick))))):
  +qS = N.q_of_nat(stepD)
  +qR = N.q_of_nat(restD)
  +qSR = N.q_of_nat(Nat.add(stepD, restD))
  +qdL = N.q_of_nat(dLow)
  +qcL = N.q_of_nat(cLow)
  +qdcL = N.q_of_nat(Nat.add(dLow, cLow))
  +qcRk = N.q_of_nat(cRank)
  +q1Rk = N.q_of_nat(1n+cRank)
  +qW = N.q_of_nat(windowWidth)
  +qdT = N.q_of_nat(dThick)
  +qcT = N.q_of_nat(cThick)
  +qdcT = N.q_of_nat(Nat.add(dThick, cThick))
  +env = {Con{qS, Con{qR, Con{qSR, Con{qdL, Con{qcL, Con{qdcL, Con{qcRk, Con{q1Rk, Con{qW, Con{qdT, Con{qcT, Con{qdcT, Con{capLow, Nil{}}}}}}}}}}}}}} : R.QEnv()}
  +eqS = {R.QV{0} : R.QExpr}
  +eqR = {R.QV{1} : R.QExpr}
  +eqSR = {R.QV{2} : R.QExpr}
  +eqdL = {R.QV{3} : R.QExpr}
  +eqcL = {R.QV{4} : R.QExpr}
  +eqdcL = {R.QV{5} : R.QExpr}
  +eqcRk = {R.QV{6} : R.QExpr}
  +eq1Rk = {R.QV{7} : R.QExpr}
  +eqW = {R.QV{8} : R.QExpr}
  +eqdT = {R.QV{9} : R.QExpr}
  +eqcT = {R.QV{10} : R.QExpr}
  +eqdcT = {R.QV{11} : R.QExpr}
  +ecap = {R.QV{12} : R.QExpr}
  +ls = {
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), eqS, R.QAdd{R.QMul{eqdL, ecap}, R.QAdd{eqW, eqdT}}, hStep},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), eqR, R.QAdd{R.QMul{eqcL, ecap}, R.QAdd{R.QMul{eqcRk, eqW}, eqcT}}, hRest},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  +es = {
    Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, eqSR, R.QAdd{eqS, eqR}, N.q_of_nat_add(stepD, restD)},
    Con{R.EqHyp{ecap, eqdcL, R.QAdd{eqdL, eqcL}, N.q_of_nat_add(dLow, cLow)},
    Con{R.EqHyp{eqW, eq1Rk, R.QAdd{R.QC{B.Q.one()}, eqcRk}, N.q_of_nat_succ_eq(cRank)},
    Con{R.EqHyp{R.QC{B.Q.one()}, eqdcT, R.QAdd{eqdT, eqcT}, N.q_of_nat_add(dThick, cThick)},
    Nil{}}}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_le_farkas(env, eqSR, R.QAdd{R.QMul{eqdcL, ecap}, R.QAdd{R.QMul{eq1Rk, eqW}, eqdcT}},
    B.Q.zero(), B.Q.nonneg_zero(), ls, es, Nil{}, {==})

def kummer_step_bound_single(
  +p: Nat, +W_max: Nat, +windowWidth: Nat, +hp: N.NatLe(1n, p),
  +pos: Nat, +sign: JumpSign, +w: Nat, +tier: JumpTier, +isThick: Bool,
  hw: LowWeightBound(tier, w, W_max)
) -> B.Q.le(
  N.q_of_nat(kummer_step_defect(p, windowWidth, KJ{pos, sign, w, tier, isThick})),
  B.Q.add(
    B.Q.mul(N.q_of_nat(kummer_tier_bit(tier)), kummer_low_unit_cap(p, W_max)),
    B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))))):
  match sign tier hw:
    case PosJump{} LowJump{} _:
      +cap = kummer_low_unit_cap(p, W_max)
      +hcap = kummer_low_unit_cap_nonneg(p, W_max)
      +hCutNN = B.Q.add_nonneg(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)),
        N.q_of_nat_nonneg(windowWidth), N.q_of_nat_nonneg(kummer_thick_bit(isThick)))
      B.Q.add_nonneg(B.Q.mul(B.Q.one(), cap),
        B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))),
        B.Q.mul_nonneg(B.Q.one(), cap, B.Q.nonneg_one(), hcap), hCutNN)
    case PosJump{} SafeHighJump{} _:
      +cap = kummer_low_unit_cap(p, W_max)
      +hcap = kummer_low_unit_cap_nonneg(p, W_max)
      +hCutNN = B.Q.add_nonneg(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)),
        N.q_of_nat_nonneg(windowWidth), N.q_of_nat_nonneg(kummer_thick_bit(isThick)))
      B.Q.add_nonneg(B.Q.mul(B.Q.zero(), cap),
        B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))),
        B.Q.mul_nonneg(B.Q.zero(), cap, B.Q.nonneg_zero(), hcap), hCutNN)
    case NonPosJump{} LowJump{} hwL:
      +cap = kummer_low_unit_cap(p, W_max)
      +hCutEq = kummer_cut_cost_q_eq(windowWidth, isThick)
      +h1 = kummer_low_step_le(p, w, W_max, hp, hwL)
      +h1m = B.Q.le_rw(N.q_of_nat(1n+nat_div(p, w)), N.q_of_nat(1n+nat_div(p, w)),
        cap, B.Q.mul(B.Q.one(), cap),
        B.Q.eq_refl(N.q_of_nat(1n+nat_div(p, w))),
        B.Q.eq_sym(B.Q.mul(B.Q.one(), cap), cap, B.Q.mul_one_l(cap)), h1)
      +h2 = B.Q.le_of_eq(N.q_of_nat(cut_window_cost(windowWidth, isThick)),
        B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))), hCutEq)
      B.Q.le_rw(
        B.Q.add(N.q_of_nat(1n+nat_div(p, w)), N.q_of_nat(cut_window_cost(windowWidth, isThick))),
        N.q_of_nat(Nat.add(1n+nat_div(p, w), cut_window_cost(windowWidth, isThick))),
        B.Q.add(B.Q.mul(B.Q.one(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)))),
        B.Q.add(B.Q.mul(B.Q.one(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)))),
        B.Q.eq_sym(N.q_of_nat(Nat.add(1n+nat_div(p, w), cut_window_cost(windowWidth, isThick))),
          B.Q.add(N.q_of_nat(1n+nat_div(p, w)), N.q_of_nat(cut_window_cost(windowWidth, isThick))),
          N.q_of_nat_add(1n+nat_div(p, w), cut_window_cost(windowWidth, isThick))),
        B.Q.eq_refl(B.Q.add(B.Q.mul(B.Q.one(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))))),
        B.Q.le_add_le(N.q_of_nat(1n+nat_div(p, w)), B.Q.mul(B.Q.one(), cap),
          N.q_of_nat(cut_window_cost(windowWidth, isThick)),
          B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))), h1m, h2))
    case NonPosJump{} SafeHighJump{} _:
      +cap = kummer_low_unit_cap(p, W_max)
      +hCutEq = kummer_cut_cost_q_eq(windowWidth, isThick)
      +h2 = B.Q.le_of_eq(N.q_of_nat(cut_window_cost(windowWidth, isThick)),
        B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))), hCutEq)
      B.Q.le_rw(
        B.Q.add(B.Q.zero(), N.q_of_nat(cut_window_cost(windowWidth, isThick))),
        N.q_of_nat(cut_window_cost(windowWidth, isThick)),
        B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)))),
        B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick)))),
        B.Q.add_zero_l(N.q_of_nat(cut_window_cost(windowWidth, isThick))),
        B.Q.eq_refl(B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))))),
        B.Q.le_add_le(B.Q.zero(), B.Q.mul(B.Q.zero(), cap),
          N.q_of_nat(cut_window_cost(windowWidth, isThick)),
          B.Q.add(N.q_of_nat(windowWidth), N.q_of_nat(kummer_thick_bit(isThick))),
          B.Q.le_of_eq(B.Q.zero(), B.Q.mul(B.Q.zero(), cap), B.Q.eq_sym(B.Q.mul(B.Q.zero(), cap), B.Q.zero(), B.Q.mul_zero_l(cap))),
          h2))

# **Theorem 2B (`kummer_walk_defect_bound_sparse`)**:
# Refined sparse bound separating thin vs thick (b-letter) positions:
#   `defect <= countLow * (1 + W_max / p) + rank * windowWidth + countThick`!
def kummer_walk_defect_bound_sparse(
  +jumps: List<&2, KummerJump>,
  +p: Nat,
  +W_max: Nat,
  +windowWidth: Nat,
  +hp: N.NatLe(1n, p),
  hLowBound: AllLowJumpsBounded(jumps, W_max)
) -> B.Q.le(
  N.q_of_nat(kummer_walk_defect(jumps, p, windowWidth)),
  B.Q.add(
    B.Q.mul(N.q_of_nat(count_low_jumps(jumps)), kummer_low_unit_cap(p, W_max)),
    B.Q.add(
      B.Q.mul(N.q_of_nat(kummer_rank(jumps)), N.q_of_nat(windowWidth)),
      N.q_of_nat(count_thick_jumps(jumps))))):
  match jumps hLowBound:
    case Nil{} _:
      +cap = kummer_low_unit_cap(p, W_max)
      +h0 = B.Q.eq_trans(
        B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(B.Q.mul(B.Q.zero(), N.q_of_nat(windowWidth)), B.Q.zero())),
        B.Q.add(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.zero())),
        B.Q.zero(),
        B.Q.add_congr(B.Q.mul(B.Q.zero(), cap), B.Q.zero(),
          B.Q.add(B.Q.mul(B.Q.zero(), N.q_of_nat(windowWidth)), B.Q.zero()), B.Q.add(B.Q.zero(), B.Q.zero()),
          B.Q.mul_zero_l(cap),
          B.Q.add_congr(B.Q.mul(B.Q.zero(), N.q_of_nat(windowWidth)), B.Q.zero(), B.Q.zero(), B.Q.zero(),
            B.Q.mul_zero_l(N.q_of_nat(windowWidth)), B.Q.eq_refl(B.Q.zero()))),
        {==})
      B.Q.le_of_eq(B.Q.zero(),
        B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(B.Q.mul(B.Q.zero(), N.q_of_nat(windowWidth)), B.Q.zero())),
        B.Q.eq_sym(B.Q.add(B.Q.mul(B.Q.zero(), cap), B.Q.add(B.Q.mul(B.Q.zero(), N.q_of_nat(windowWidth)), B.Q.zero())),
          B.Q.zero(), h0))
    case Con{KJ{+pos, +sign, +w, LowJump{}, +isThick}, +rest} B.AndIntro{hw, hrest}:
      +cap = kummer_low_unit_cap(p, W_max)
      kummer_step_combine_le(
        kummer_step_defect(p, windowWidth, KJ{pos, sign, w, LowJump{}, isThick}),
        kummer_walk_defect(rest, p, windowWidth),
        count_low_jumps(rest), 1n,
        kummer_rank(rest),
        count_thick_jumps(rest), kummer_thick_bit(isThick),
        cap, windowWidth,
        kummer_step_bound_single(p, W_max, windowWidth, hp, pos, sign, w, LowJump{}, isThick, hw),
        kummer_walk_defect_bound_sparse(rest, p, W_max, windowWidth, hp, hrest))
    case Con{KJ{+pos, +sign, +w, SafeHighJump{}, +isThick}, +rest} hrest:
      +cap = kummer_low_unit_cap(p, W_max)
      kummer_step_combine_le(
        kummer_step_defect(p, windowWidth, KJ{pos, sign, w, SafeHighJump{}, isThick}),
        kummer_walk_defect(rest, p, windowWidth),
        count_low_jumps(rest), 0n,
        kummer_rank(rest),
        count_thick_jumps(rest), kummer_thick_bit(isThick),
        cap, windowWidth,
        kummer_step_bound_single(p, W_max, windowWidth, hp, pos, sign, w, SafeHighJump{}, isThick, Unit{}),
        kummer_walk_defect_bound_sparse(rest, p, W_max, windowWidth, hp, hrest))

# **Theorem 2C (`kummer_walk_defect_bound`)**:
# Exact discrete analogue of `CupOrthogonalityBounds`: for any list of Hodge-Tate jumps
# partitioned into low jumps (bounded by `W_max`) and safe high jumps, total crystalline
# defect is constructively bounded by `countLow * (1 + W_max / p) + rank * (windowWidth + 1)`!
def kummer_walk_defect_bound(
  +jumps: List<&2, KummerJump>,
  +p: Nat,
  +W_max: Nat,
  +windowWidth: Nat,
  +hp: N.NatLe(1n, p),
  hLowBound: AllLowJumpsBounded(jumps, W_max)
) -> B.Q.le(
  N.q_of_nat(kummer_walk_defect(jumps, p, windowWidth)),
  B.Q.add(
    B.Q.mul(N.q_of_nat(count_low_jumps(jumps)),
            B.Q.add(B.Q.one(), B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)))),
    B.Q.mul(N.q_of_nat(kummer_rank(jumps)), N.q_of_nat(1n+windowWidth)))):
  +hSparse = kummer_walk_defect_bound_sparse(jumps, p, W_max, windowWidth, hp, hLowBound)
  +hThickLe = q_of_nat_le(count_thick_jumps(jumps), kummer_rank(jumps), count_thick_le_rank(jumps))
  +qD = N.q_of_nat(kummer_walk_defect(jumps, p, windowWidth))
  +qLowTerm = B.Q.mul(N.q_of_nat(count_low_jumps(jumps)), kummer_low_unit_cap(p, W_max))
  +qRk = N.q_of_nat(kummer_rank(jumps))
  +qW = N.q_of_nat(windowWidth)
  +qW1 = N.q_of_nat(1n+windowWidth)
  +qTh = N.q_of_nat(count_thick_jumps(jumps))
  +env = {Con{qD, Con{qLowTerm, Con{qRk, Con{qW, Con{qW1, Con{qTh, Nil{}}}}}}} : R.QEnv()}
  +eqD = {R.QV{0} : R.QExpr}
  +eqL = {R.QV{1} : R.QExpr}
  +eqRk = {R.QV{2} : R.QExpr}
  +eqW = {R.QV{3} : R.QExpr}
  +eqW1 = {R.QV{4} : R.QExpr}
  +eqTh = {R.QV{5} : R.QExpr}
  +ls = {
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), eqD, R.QAdd{eqL, R.QAdd{R.QMul{eqRk, eqW}, eqTh}}, hSparse},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), eqTh, eqRk, hThickLe},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  +es = {
    Con{R.EqHyp{eqRk, eqW1, R.QAdd{R.QC{B.Q.one()}, eqW}, N.q_of_nat_succ_eq(windowWidth)},
    Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_le_farkas(env, eqD, R.QAdd{eqL, R.QMul{eqRk, eqW1}},
    B.Q.zero(), B.Q.nonneg_zero(), ls, es, Nil{}, {==})

# Profile-level Cup Orthogonality Bundle: combines `kummer_walk_defect_bound` and
# `gap_separated_imp_no_3ap` on a verified `KummerProfile`
def kummer_profile_defect(P: KummerProfile) -> Nat:
  MkKummerProfile{p, _, _, windowWidth, _, jumps, _, _, _} = P
  kummer_walk_defect(jumps, p, windowWidth)

def KummerProfileCupBound(P: KummerProfile) -> Type:
  match P:
    case MkKummerProfile{p, _, _, windowWidth, W_max, jumps, _, _, _}:
      B.PAnd<&2, &0,
        B.Q.le(
          N.q_of_nat(kummer_walk_defect(jumps, p, windowWidth)),
          B.Q.add(
            B.Q.mul(N.q_of_nat(count_low_jumps(jumps)),
                    B.Q.add(B.Q.one(), B.Q.div_posq(N.q_of_nat(W_max), PV.posq_of_nat_pos(p)))),
            B.Q.mul(N.q_of_nat(kummer_rank(jumps)), N.q_of_nat(1n+windowWidth)))),
        No3APStep(windowWidth, thick_positions(jumps))>

def kummer_profile_cup_orthogonality_bound(+P: KummerProfile) -> KummerProfileCupBound(P):
  match P:
    case MkKummerProfile{+p, +hp, _, +windowWidth, +W_max, +jumps, hLowBound, _, hSparseThick}:
      B.AndIntro{
        kummer_walk_defect_bound(jumps, p, W_max, windowWidth, PV.nat_le_of_ge2(p, N.prime_ge2(p, hp)), hLowBound),
        gap_separated_imp_no_3ap(thick_positions(jumps), windowWidth, hSparseThick)}

# ----------------------------------------------------------------------------
# 3. Tested Clearing Denominator & Congruence Budget Bridge
#    (`congruence_clearing_budget`, `congruence_clearing_sharp_padic`,
#     `ultrametric_twist_extraction`, `ultrametric_twist_extraction_normalized`)
# ----------------------------------------------------------------------------

def nat_mul_swap_l(+a: Nat, +b: Nat, +c: Nat) ->
  {N.nat_mul(a, N.nat_mul(b, c)) == N.nat_mul(b, N.nat_mul(a, c)) : Nat}:
  Equal.trans(Nat,
    N.nat_mul(a, N.nat_mul(b, c)),
    N.nat_mul(N.nat_mul(a, b), c),
    N.nat_mul(b, N.nat_mul(a, c)),
    Equal.sym(Nat, N.nat_mul(N.nat_mul(a, b), c), N.nat_mul(a, N.nat_mul(b, c)), N.nat_mul_assoc(a, b, c)),
    Equal.trans(Nat, N.nat_mul(N.nat_mul(a, b), c), N.nat_mul(N.nat_mul(b, a), c), N.nat_mul(b, N.nat_mul(a, c)),
      Equal.cong(Nat, Nat, t => N.nat_mul(t, c), N.nat_mul(a, b), N.nat_mul(b, a), N.nat_mul_comm(a, b)),
      N.nat_mul_assoc(b, a, c)))

def padic_norm_le_one_of_nat_div(
  +p: Nat, +D: Nat, +X: Nat, +hp: N.IsPrime(p),
  +hD: N.NatLe(1n, D), +hX: N.NatLe(1n, X),
  hdiv: N.Divides(D, X)
) -> B.PosQ.le(PV.posq_padic_norm(p, PV.posq_ratio_nat(X, D)), B.PosQ.one()):
  +hvle = PV.nat_padic_val_le_of_div(p, D, X, hp, hD, hX, hdiv)
  PV.posq_padic_norm_le_one_of_val_le(p, PV.posq_ratio_nat(X, D), hp,
    B.Eq.subst(Nat, t => N.NatLe(t, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(X)))),
      PV.nat_padic_val(p, D), PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(D))),
      Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), D, PV.pos_to_nat(PV.pos_of_nat_pos(D)),
        Equal.sym(Nat, PV.pos_to_nat(PV.pos_of_nat_pos(D)), D, PV.pos_to_nat_of_nat_pos(D, hD))),
      B.Eq.subst(Nat, t => N.NatLe(PV.nat_padic_val(p, D), t),
        PV.nat_padic_val(p, X), PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(X))),
        Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), X, PV.pos_to_nat(PV.pos_of_nat_pos(X)),
          Equal.sym(Nat, PV.pos_to_nat(PV.pos_of_nat_pos(X)), X, PV.pos_to_nat_of_nat_pos(X, hX))),
        hvle)))

def padic_inv_norm_le_of_div(
  +p: Nat, +M: Nat, +C: Nat, +hp: N.IsPrime(p),
  +hM: N.NatLe(1n, M), +hC: N.NatLe(1n, C),
  hdiv: N.Divides(M, C)
) -> B.PosQ.le(
  PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(M))),
  PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(C)))
):
  +hvle = PV.nat_padic_val_le_of_div(p, M, C, hp, hM, hC, hdiv)
  +hM_eq = PV.pos_to_nat_of_nat_pos(M, hM)
  +hC_eq = PV.pos_to_nat_of_nat_pos(C, hC)
  +hv1 = B.Eq.subst(Nat, t => N.NatLe(t, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(C)))),
    PV.nat_padic_val(p, M), PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(M))),
    Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), M, PV.pos_to_nat(PV.pos_of_nat_pos(M)),
      Equal.sym(Nat, PV.pos_to_nat(PV.pos_of_nat_pos(M)), M, hM_eq)),
    B.Eq.subst(Nat, t => N.NatLe(PV.nat_padic_val(p, M), t),
      PV.nat_padic_val(p, C), PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(C))),
      Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), C, PV.pos_to_nat(PV.pos_of_nat_pos(C)),
        Equal.sym(Nat, PV.pos_to_nat(PV.pos_of_nat_pos(C)), C, hC_eq)),
      hvle))
  +v1 = PV.nat_padic_val(p, 1n)
  +vM = PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(M)))
  +vC = PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(C)))
  +hz = B.BNat.le_add_l(PV.bnat_of_nat(vM), PV.bnat_of_nat(vC), PV.bnat_of_nat(v1),
    PV.bnat_le_of_nat_le(vM, vC, hv1))
  PV.posq_padic_norm_le_of_val_le(p, B.PosQ.inv(PV.posq_of_nat_pos(M)), B.PosQ.inv(PV.posq_of_nat_pos(C)), hp, hz)

def posq_inv_mul_cancel_l(+a: B.PosQ, +x: B.PosQ) ->
  B.PosQ.eq(x, B.PosQ.mul(B.PosQ.inv(a), B.PosQ.mul(a, x))):
  B.PosQ.eq_trans(x, B.PosQ.mul(B.PosQ.one(), x), B.PosQ.mul(B.PosQ.inv(a), B.PosQ.mul(a, x)),
    B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.one(), x), x, B.PosQ.mul_one_l(x)),
    B.PosQ.eq_trans(
      B.PosQ.mul(B.PosQ.one(), x),
      B.PosQ.mul(B.PosQ.mul(B.PosQ.inv(a), a), x),
      B.PosQ.mul(B.PosQ.inv(a), B.PosQ.mul(a, x)),
      W.PosQ.mul_congr(B.PosQ.one(), B.PosQ.mul(B.PosQ.inv(a), a), x, x,
        B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.inv(a), a), B.PosQ.one(),
          B.PosQ.eq_trans(B.PosQ.mul(B.PosQ.inv(a), a), B.PosQ.mul(a, B.PosQ.inv(a)), B.PosQ.one(),
            B.PosQ.mul_comm(B.PosQ.inv(a), a), B.PosQ.inv_cancel(a))),
        B.PosQ.eq_refl(x)),
      B.PosQ.mul_assoc(B.PosQ.inv(a), a, x)))

def posq_padic_prod_le_map(
  ~B_p: Nat -> B.PosQ,
  ~M0: Nat,
  ~hLe: @+p: Nat -> @+hp: N.IsPrime(p) -> B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(M0))), B_p(p)),
  +ps: List<&2, Nat>,
  +hps: N.AllPrimes(ps)
) -> B.PosQ.le(
  PV.posq_padic_prod(ps, B.PosQ.inv(PV.posq_of_nat_pos(M0))),
  B.PosQ.prod(B.PosQ.map(~Nat, ~B_p, ps))
):
  match ps hps:
    case Nil{} _: B.PosQ.le_refl(B.PosQ.one())
    case Con{+p, +rest} B.AndIntro{+hp, +hrest}:
      B.PosQ.le_mul_le(
        PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(M0))), B_p(p),
        PV.posq_padic_prod(rest, B.PosQ.inv(PV.posq_of_nat_pos(M0))), B.PosQ.prod(B.PosQ.map(~Nat, ~B_p, rest)),
        hLe(p, hp),
        posq_padic_prod_le_map(~B_p, ~M0, ~hLe, rest, hrest))

def posq_eq_padic_prod_of_inv(+a: B.PosQ) ->
  B.PosQ.eq(a, PV.posq_padic_prod(PV.posq_prime_support(B.PosQ.inv(a)), B.PosQ.inv(a))):
  +ia = B.PosQ.inv(a)
  +prod = PV.posq_padic_prod(PV.posq_prime_support(ia), ia)
  +hpf = PV.posq_adelic_product_formula(ia)
  B.PosQ.eq_trans(a, B.PosQ.mul(a, B.PosQ.one()), prod,
    B.PosQ.eq_sym(B.PosQ.mul(a, B.PosQ.one()), a, B.PosQ.mul_one_r(a)),
    B.PosQ.eq_trans(B.PosQ.mul(a, B.PosQ.one()), B.PosQ.mul(a, B.PosQ.mul(ia, prod)), prod,
      W.PosQ.mul_congr(a, a, B.PosQ.one(), B.PosQ.mul(ia, prod), B.PosQ.eq_refl(a),
        B.PosQ.eq_sym(B.PosQ.mul(ia, prod), B.PosQ.one(), hpf)),
      B.PosQ.eq_trans(B.PosQ.mul(a, B.PosQ.mul(ia, prod)), B.PosQ.mul(B.PosQ.mul(a, ia), prod), prod,
        B.PosQ.eq_sym(B.PosQ.mul(B.PosQ.mul(a, ia), prod), B.PosQ.mul(a, B.PosQ.mul(ia, prod)),
          B.PosQ.mul_assoc(a, ia, prod)),
        B.PosQ.eq_trans(B.PosQ.mul(B.PosQ.mul(a, ia), prod), B.PosQ.mul(B.PosQ.one(), prod), prod,
          W.PosQ.mul_congr(B.PosQ.mul(a, ia), B.PosQ.one(), prod, prod,
            B.PosQ.inv_cancel(a), B.PosQ.eq_refl(prod)),
          B.PosQ.mul_one_l(prod)))))

# Bundled Congruence Clearing Budget Witness (`congruence_clearing_budget`)
type CongruenceClearingBudget<-D: Nat, -a: Nat, -b: Nat, -B_p: Nat -> B.PosQ> is Type:
  MkCongruenceClearingBudget{
    M: Nat,
    hM_eq: {M == PV.tested_clearing_multiplier(D, a, b) : Nat},
    hM_pos: N.NatLe(1n, M),
    hDivD: N.Divides(M, D),
    hTestedDiv: @+k: Nat -> N.Divides(D, N.nat_mul(M, N.nat_mul(k, N.nat_mul(a, b)))),
    hTestedPadic: @+k: Nat -> @+hk: N.NatLe(1n, k) -> @+p: Nat -> @+hp: N.IsPrime(p) ->
      B.PosQ.le(
        PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(M), PV.posq_ratio_nat(N.nat_mul(k, N.nat_mul(a, b)), D))),
        B.PosQ.one()),
    hMinorPadicBound: @+k: Nat -> @+hk: N.NatLe(1n, k) -> @+p: Nat -> @+hp: N.IsPrime(p) ->
      B.PosQ.le(PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(k, N.nat_mul(a, b)), D)), B_p(p)),
    hGlobalBudgetLe: B.PosQ.le(
      PV.posq_of_nat_pos(M),
      B.PosQ.prod(B.PosQ.map(~Nat, ~B_p, PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(M)))))),
    hSharpDiv: @+C: Nat -> N.NatLe(1n, C) ->
      (@+k: Nat -> N.NatLe(1n, k) -> N.Divides(D, N.nat_mul(C, N.nat_mul(k, N.nat_mul(a, b))))) ->
      N.Divides(M, C),
    hSharpPadicList: @+C: Nat -> @+hC: N.NatLe(1n, C) ->
      PV.AllPrimesNormLeOne(
        PV.posq_prime_support(PV.posq_ratio_nat(N.nat_mul(C, N.nat_mul(a, b)), D)),
        B.PosQ.mul(PV.posq_of_nat_pos(C), PV.posq_ratio_nat(N.nat_mul(a, b), D))) ->
      N.Divides(M, C),
    hSharpNorm: @+C: Nat -> @+hC: N.NatLe(1n, C) ->
      (@+k: Nat -> N.NatLe(1n, k) -> N.Divides(D, N.nat_mul(C, N.nat_mul(k, N.nat_mul(a, b))))) ->
      @+p: Nat -> @+hp: N.IsPrime(p) ->
      B.PosQ.le(
        PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(M))),
        PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(C))))
  }

def clearing_min_div_from_exact.go(+D: Nat, +a: Nat, +b: Nat, +C: Nat,
  hC: N.NatLe(1n, C), hdivC: N.Divides(D, N.nat_mul(C, N.nat_mul(a, b))),
  tc: PV.TestedClearingExact<D, a, b>) -> N.Divides(PV.tested_clearing_multiplier(D, a, b), C):
  match tc:
    case PV.MkTestedClearingExact{_, +M, hM_eq, _, _, _, _, _, hmin_div, _}:
      N.div_rew_l(M, PV.tested_clearing_multiplier(D, a, b), C, hM_eq, hmin_div(C, hC, hdivC))

def clearing_min_div_from_exact(+D: Nat, +a: Nat, +b: Nat, +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b),
  +C: Nat, hC: N.NatLe(1n, C), hdivC: N.Divides(D, N.nat_mul(C, N.nat_mul(a, b)))) ->
  N.Divides(PV.tested_clearing_multiplier(D, a, b), C):
  clearing_min_div_from_exact.go(D, a, b, C, hC, hdivC, PV.tested_clearing_multiplier_exact(D, a, b, hD, ha, hb))

def congruence_clearing_budget.go(
  ~D: Nat, ~a: Nat, ~b: Nat,
  ~B_p: Nat -> B.PosQ,
  ~hBudget: @+p: Nat -> @+hp: N.IsPrime(p) ->
    B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(PV.tested_clearing_multiplier(D, a, b)))), B_p(p)),
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b),
  tc: PV.TestedClearingExact<D, a, b>
) -> CongruenceClearingBudget<D, a, b, B_p>:
  match tc:
    case PV.MkTestedClearingExact{+g, +M, +hM_eq, _, +hM_pos, +hgM, +hdiv_M, _, hmin_div, hmin_padic}:
      +AB = N.nat_mul(a, b)
      +hAB = PV.nat_mul_pos(a, b, ha, hb)
      +hDivD = {B.ExIntro{g, Equal.trans(Nat, N.nat_mul(M, g), N.nat_mul(g, M), D, N.nat_mul_comm(M, g), hgM)} : N.Divides(M, D)}
      +M0 = PV.tested_clearing_multiplier(D, a, b)
      +hGlobalBudget0 = B.PosQ.le_trans(
        PV.posq_of_nat_pos(M0),
        PV.posq_padic_prod(PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(M0))), B.PosQ.inv(PV.posq_of_nat_pos(M0))),
        B.PosQ.prod(B.PosQ.map(~Nat, ~B_p, PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(M0))))),
        B.PosQ.le_of_eq(
          PV.posq_of_nat_pos(M0),
          PV.posq_padic_prod(PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(M0))), B.PosQ.inv(PV.posq_of_nat_pos(M0))),
          posq_eq_padic_prod_of_inv(PV.posq_of_nat_pos(M0))),
        posq_padic_prod_le_map(~B_p, ~PV.tested_clearing_multiplier(D, a, b), ~hBudget,
          PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(M0))),
          PV.posq_prime_support_all_primes(B.PosQ.inv(PV.posq_of_nat_pos(M0)))))
      +hGlobalBudget = B.Eq.subst(Nat,
        t => B.PosQ.le(
          PV.posq_of_nat_pos(t),
          B.PosQ.prod(B.PosQ.map(~Nat, ~B_p, PV.posq_prime_support(B.PosQ.inv(PV.posq_of_nat_pos(t)))))),
        M0, M, Equal.sym(Nat, M, M0, hM_eq), hGlobalBudget0)
      MkCongruenceClearingBudget{
        M,
        hM_eq,
        hM_pos,
        hDivD,
        +k => N.div_rew_r(D, N.nat_mul(k, N.nat_mul(M, AB)), N.nat_mul(M, N.nat_mul(k, AB)),
          nat_mul_swap_l(k, M, AB), N.div_mul_l(D, k, N.nat_mul(M, AB), hdiv_M)),
        +k => +hk => +p => +hp => (
          +hkAB = PV.nat_mul_pos(k, AB, hk, hAB)
          +hMkAB = PV.nat_mul_pos(M, N.nat_mul(k, AB), hM_pos, hkAB)
          +hdivK = N.div_rew_r(D, N.nat_mul(k, N.nat_mul(M, AB)), N.nat_mul(M, N.nat_mul(k, AB)),
            nat_mul_swap_l(k, M, AB), N.div_mul_l(D, k, N.nat_mul(M, AB), hdiv_M))
          +h1 = padic_norm_le_one_of_nat_div(p, D, N.nat_mul(M, N.nat_mul(k, AB)), hp, hD, hMkAB, hdivK)
          W.PosQ.le_rw(
            PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D)),
            PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(M), PV.posq_ratio_nat(N.nat_mul(k, AB), D))),
            B.PosQ.one(), B.PosQ.one(),
            B.PosQ.eq_sym(
              PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(M), PV.posq_ratio_nat(N.nat_mul(k, AB), D))),
              PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D)),
              PV.posq_padic_norm_congr(p,
                B.PosQ.mul(PV.posq_of_nat_pos(M), PV.posq_ratio_nat(N.nat_mul(k, AB), D)),
                PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D), hp,
                PV.posq_mul_nat_ratio_eq(M, N.nat_mul(k, AB), D, hM_pos, hkAB, hD))),
            B.PosQ.eq_refl(B.PosQ.one()), h1)
        ),
        +k => +hk => +p => +hp => (
          +hkAB = PV.nat_mul_pos(k, AB, hk, hAB)
          +hMkAB = PV.nat_mul_pos(M, N.nat_mul(k, AB), hM_pos, hkAB)
          +x = PV.posq_ratio_nat(N.nat_mul(k, AB), D)
          +pM = PV.posq_of_nat_pos(M)
          +hdivK = N.div_rew_r(D, N.nat_mul(k, N.nat_mul(M, AB)), N.nat_mul(M, N.nat_mul(k, AB)),
            nat_mul_swap_l(k, M, AB), N.div_mul_l(D, k, N.nat_mul(M, AB), hdiv_M))
          +hInt = W.PosQ.le_rw(
            PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D)),
            PV.posq_padic_norm(p, B.PosQ.mul(pM, x)),
            B.PosQ.one(), B.PosQ.one(),
            B.PosQ.eq_sym(
              PV.posq_padic_norm(p, B.PosQ.mul(pM, x)),
              PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D)),
              PV.posq_padic_norm_congr(p, B.PosQ.mul(pM, x), PV.posq_ratio_nat(N.nat_mul(M, N.nat_mul(k, AB)), D), hp,
                PV.posq_mul_nat_ratio_eq(M, N.nat_mul(k, AB), D, hM_pos, hkAB, hD))),
            B.PosQ.eq_refl(B.PosQ.one()),
            padic_norm_le_one_of_nat_div(p, D, N.nat_mul(M, N.nat_mul(k, AB)), hp, hD, hMkAB, hdivK))
          +hBudM = B.Eq.subst(Nat, t => B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(t))), B_p(p)),
            PV.tested_clearing_multiplier(D, a, b), M,
            Equal.sym(Nat, M, PV.tested_clearing_multiplier(D, a, b), hM_eq),
            hBudget(p, hp))
          +hSplit = B.PosQ.eq_trans(
            PV.posq_padic_norm(p, x),
            PV.posq_padic_norm(p, B.PosQ.mul(B.PosQ.inv(pM), B.PosQ.mul(pM, x))),
            B.PosQ.mul(PV.posq_padic_norm(p, B.PosQ.inv(pM)), PV.posq_padic_norm(p, B.PosQ.mul(pM, x))),
            PV.posq_padic_norm_congr(p, x, B.PosQ.mul(B.PosQ.inv(pM), B.PosQ.mul(pM, x)), hp, posq_inv_mul_cancel_l(pM, x)),
            PV.posq_padic_norm_mul(p, B.PosQ.inv(pM), B.PosQ.mul(pM, x), hp))
          B.PosQ.le_trans(
            PV.posq_padic_norm(p, x),
            B.PosQ.mul(PV.posq_padic_norm(p, B.PosQ.inv(pM)), PV.posq_padic_norm(p, B.PosQ.mul(pM, x))),
            B_p(p),
            B.PosQ.le_of_eq(PV.posq_padic_norm(p, x),
              B.PosQ.mul(PV.posq_padic_norm(p, B.PosQ.inv(pM)), PV.posq_padic_norm(p, B.PosQ.mul(pM, x))), hSplit),
            B.PosQ.le_trans(
              B.PosQ.mul(PV.posq_padic_norm(p, B.PosQ.inv(pM)), PV.posq_padic_norm(p, B.PosQ.mul(pM, x))),
              B.PosQ.mul(B_p(p), B.PosQ.one()),
              B_p(p),
              B.PosQ.le_mul_le(PV.posq_padic_norm(p, B.PosQ.inv(pM)), B_p(p),
                PV.posq_padic_norm(p, B.PosQ.mul(pM, x)), B.PosQ.one(), hBudM, hInt),
              B.PosQ.le_of_eq(B.PosQ.mul(B_p(p), B.PosQ.one()), B_p(p), B.PosQ.mul_one_r(B_p(p)))))
        ),
        hGlobalBudget,
        +C => hC => hAll => hmin_div(C, hC,
          N.div_rew_r(D, N.nat_mul(C, N.nat_mul(1n, AB)), N.nat_mul(C, AB),
            Equal.cong(Nat, Nat, t => N.nat_mul(C, t), Nat.add(AB, 0n), AB, N.nat_add_zero_r(AB)),
            hAll(1n, B.ExIntro{0n, {==}}))),
        hmin_padic,
        +C => +hC => hAll => +p => +hp =>
          padic_inv_norm_le_of_div(p, M, C, hp, hM_pos, hC,
            N.div_rew_l(PV.tested_clearing_multiplier(D, a, b), M, C,
              Equal.sym(Nat, M, PV.tested_clearing_multiplier(D, a, b), hM_eq),
              clearing_min_div_from_exact(D, a, b, hD, ha, hb, C, hC,
                N.div_rew_r(D, N.nat_mul(C, N.nat_mul(1n, AB)), N.nat_mul(C, AB),
                  Equal.cong(Nat, Nat, t => N.nat_mul(C, t), Nat.add(AB, 0n), AB, N.nat_add_zero_r(AB)),
                  hAll(1n, B.ExIntro{0n, {==}})))))
      }

# **Theorem 3A (`congruence_clearing_budget`)**:
# Built directly on `PV.tested_clearing_multiplier_exact`: for Gram determinant `D >= 1`,
# mixed minor gcds `a, b >= 1`, and prime clearing budget `|1/M|_p <= B_p(p)`, proves:
#   - Every tested projected minor `k * a * b / D` becomes `p`-adically integral after
#     multiplying by `M = D / gcd(D, a*b)`, and satisfies `|k * a * b / D|_p <= B_p(p)`;
#   - Globally `M <= prod_{p in supp(1/M)} B_p(p)`;
#   - Any other universal clearing multiplier `C >= 1` is divisible by `M` (globally sharp!).
def congruence_clearing_budget(
  ~D: Nat, ~a: Nat, ~b: Nat,
  ~B_p: Nat -> B.PosQ,
  ~hBudget: @+p: Nat -> @+hp: N.IsPrime(p) ->
    B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(PV.tested_clearing_multiplier(D, a, b)))), B_p(p)),
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b)
) -> CongruenceClearingBudget<D, a, b, B_p>:
  congruence_clearing_budget.go(~D, ~a, ~b, ~B_p, ~hBudget, hD, ha, hb,
    PV.tested_clearing_multiplier_exact(D, a, b, hD, ha, hb))

# **Theorem 3B (`congruence_clearing_sharp_padic`)**:
# Uses `PV.tested_clearing_multiplier_min_padic` directly: ANY universal `p`-adic clearing
# multiplier `C >= 1` for all tested minors `k * a * b / D` is divisible by
# `M = PV.tested_clearing_multiplier(D, a, b)`!
def congruence_clearing_sharp_padic(
  ~D: Nat, ~a: Nat, ~b: Nat, ~C: Nat,
  ~hClearsAll: @+k: Nat -> @+hk: N.NatLe(1n, k) -> @+p: Nat -> @+hp: N.IsPrime(p) ->
    B.PosQ.le(
      PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(C), PV.posq_ratio_nat(N.nat_mul(k, N.nat_mul(a, b)), D))),
      B.PosQ.one()),
  +hD: N.NatLe(1n, D), +ha: N.NatLe(1n, a), +hb: N.NatLe(1n, b), +hC: N.NatLe(1n, C)
) -> N.Divides(PV.tested_clearing_multiplier(D, a, b), C):
  PV.tested_clearing_multiplier_min_padic(~D, ~a, ~b, ~C,
    ~(+p => +hp =>
      B.Eq.subst(Nat,
        t => B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(C), PV.posq_ratio_nat(t, D))), B.PosQ.one()),
        Nat.add(N.nat_mul(a, b), 0n), N.nat_mul(a, b), N.nat_add_zero_r(N.nat_mul(a, b)),
        hClearsAll(1n, B.ExIntro{0n, {==}}, p, hp))),
    hD, ha, hb, hC)

# --- Ultrametric Twist Extraction (built directly on `PV.ultrametric_averaging`) ---

def build_twist_list(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  count: Nat,
  +start: Nat
) -> List<&2, PV.WeightedQ>:
  match count:
    case 0n: Nil{}
    case 1n+k: Con{PV.WQ{w(start), proj(start)}, build_twist_list(~w, ~proj, k, 1n+start)}

def twist_avg_proj(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  count: Nat,
  +start: Nat
) -> B.Q:
  PV.wq_weighted_sum(build_twist_list(~w, ~proj, count, start))

def nat_lt_of_add_succ_le(+start: Nat, +k: Nat, +limit: Nat,
  h: N.NatLe(Nat.add(start, 1n+k), limit)) -> N.NatLt(start, limit):
  match h:
    case B.ExIntro{+d, hd}:
      +h1 = Equal.trans(Nat, 1n+Nat.add(start, Nat.add(k, d)), Nat.add(Nat.add(start, 1n+k), d), limit,
        Equal.trans(Nat, 1n+Nat.add(start, Nat.add(k, d)), Nat.add(start, 1n+Nat.add(k, d)), Nat.add(Nat.add(start, 1n+k), d),
          Equal.sym(Nat, Nat.add(start, 1n+Nat.add(k, d)), 1n+Nat.add(start, Nat.add(k, d)), N.nat_add_succ_r(start, Nat.add(k, d))),
          Equal.sym(Nat, Nat.add(Nat.add(start, 1n+k), d), Nat.add(start, 1n+Nat.add(k, d)), N.nat_add_assoc(start, 1n+k, d))),
        hd)
      B.ExIntro{Nat.add(k, d), h1}

def nat_add_succ_shift(+start: Nat, +k: Nat) -> {Nat.add(1n+start, k) == Nat.add(start, 1n+k) : Nat}:
  Equal.sym(Nat, Nat.add(start, 1n+k), 1n+Nat.add(start, k), N.nat_add_succ_r(start, k))

def all_weights_le_one_of_fn(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  ~p: Nat,
  ~limit: Nat,
  ~hw: @+i: Nat -> N.NatLt(i, limit) -> B.Q.le(PV.q_padic_norm(p, w(i)), B.Q.one()),
  +count: Nat,
  +start: Nat,
  +hle: N.NatLe(Nat.add(start, count), limit)
) -> PV.AllWeightsLeOne(p, build_twist_list(~w, ~proj, count, start)):
  match count hle:
    case 0n _: Unit{}
    case 1n+k +hle1:
      B.AndIntro{
        hw(start, nat_lt_of_add_succ_le(start, k, limit, hle1)),
        all_weights_le_one_of_fn(~w, ~proj, ~p, ~limit, ~hw, k, 1n+start,
          B.Eq.subst(Nat, t => N.NatLe(t, limit), Nat.add(start, 1n+k), Nat.add(1n+start, k),
            Equal.sym(Nat, Nat.add(1n+start, k), Nat.add(start, 1n+k), nat_add_succ_shift(start, k)), hle1))}

def in_twist_list_index.lift(
  ~proj: Nat -> B.Q,
  +start: Nat, +k: Nat, +it: PV.WeightedQ,
  ex: B.PEx<&2, &2, Nat, i =>
    B.PAnd<&2, &2,
      B.PAnd<&2, &2, N.NatLe(1n+start, i), N.NatLt(i, Nat.add(1n+start, k))>,
      {PV.WeightedQ.x(it) == proj(i) : B.Q}>>
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    B.PAnd<&2, &2, N.NatLe(start, i), N.NatLt(i, Nat.add(start, 1n+k))>,
    {PV.WeightedQ.x(it) == proj(i) : B.Q}>>:
  match ex:
    case B.ExIntro{+i, B.AndIntro{B.AndIntro{hlo, hhi}, hx}}:
      +hlo0 = N.nat_le_trans(start, 1n+start, i,
        B.ExIntro{1n, Equal.trans(Nat, Nat.add(start, 1n), 1n+Nat.add(start, 0n), 1n+start,
          N.nat_add_succ_r(start, 0n),
          Equal.cong(Nat, Nat, t => 1n+t, Nat.add(start, 0n), start, N.nat_add_zero_r(start)))}, hlo)
      +hhi0 = N.nat_lt_rew_r(i, Nat.add(1n+start, k), Nat.add(start, 1n+k), nat_add_succ_shift(start, k), hhi)
      B.ExIntro{i, B.AndIntro{B.AndIntro{hlo0, hhi0}, hx}}

def in_twist_list_index(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  +count: Nat,
  +start: Nat,
  +it: PV.WeightedQ,
  hin: PV.InWeightedList(it, build_twist_list(~w, ~proj, count, start))
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    B.PAnd<&2, &2, N.NatLe(start, i), N.NatLt(i, Nat.add(start, count))>,
    {PV.WeightedQ.x(it) == proj(i) : B.Q}>>:
  match count hin:
    case 0n e:
      B.Empty.elim(
        B.PEx<&2, &2, Nat, i =>
          B.PAnd<&2, &2,
            B.PAnd<&2, &2, N.NatLe(start, i), N.NatLt(i, Nat.add(start, 0n))>,
            {PV.WeightedQ.x(it) == proj(i) : B.Q}>>, e)
    case 1n+k B.OrL{heq}:
      B.ExIntro{start,
        B.AndIntro{
          B.AndIntro{
            N.nat_le_refl(start),
            B.ExIntro{k, Equal.sym(Nat, Nat.add(start, 1n+k), 1n+Nat.add(start, k), N.nat_add_succ_r(start, k))}},
          Equal.cong(PV.WeightedQ, B.Q, PV.WeightedQ.x, it, PV.WQ{w(start), proj(start)}, heq)}}
    case 1n+k B.OrR{hin_rest}:
      in_twist_list_index.lift(~proj, start, k, it,
        in_twist_list_index(~w, ~proj, k, 1n+start, it, hin_rest))

def ultrametric_twist_extraction.unpack(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  +p: Nat,
  +n1: Nat,
  +it: PV.WeightedQ,
  hle: B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, PV.WeightedQ.x(it))),
  idx: B.PEx<&2, &2, Nat, i =>
    B.PAnd<&2, &2,
      B.PAnd<&2, &2, N.NatLe(0n, i), N.NatLt(i, 1n+n1)>,
      {PV.WeightedQ.x(it) == proj(i) : B.Q}>>
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    N.NatLt(i, 1n+n1),
    B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, proj(i)))>>:
  match idx:
    case B.ExIntro{+i, B.AndIntro{B.AndIntro{_, hlt}, hx}}:
      B.ExIntro{i, B.AndIntro{hlt,
        B.Eq.subst(B.Q, t => B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, t)),
          PV.WeightedQ.x(it), proj(i), hx, hle)}}

def ultrametric_twist_extraction.go(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  +p: Nat,
  +n1: Nat,
  ex: B.PEx<&2, &2, PV.WeightedQ, it =>
    B.PAnd<&2, &2,
      PV.InWeightedList(it, Con{PV.WQ{w(0n), proj(0n)}, build_twist_list(~w, ~proj, n1, 1n)}),
      B.Q.le(PV.q_padic_norm(p, PV.wq_weighted_sum(Con{PV.WQ{w(0n), proj(0n)}, build_twist_list(~w, ~proj, n1, 1n)})),
             PV.q_padic_norm(p, PV.WeightedQ.x(it)))>>
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    N.NatLt(i, 1n+n1),
    B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, proj(i)))>>:
  match ex:
    case B.ExIntro{+it, B.AndIntro{hin, hle}}:
      ultrametric_twist_extraction.unpack(~w, ~proj, p, n1, it, hle,
        in_twist_list_index(~w, ~proj, 1n+n1, 0n, it, hin))

# **Theorem 3C (`ultrametric_twist_extraction`)**:
# Built directly on `PV.ultrametric_averaging`: for any prime `p` and any nonempty finite
# character-weighted family of projections `(w_i, proj_i)_{0 <= i < 1+n1}` with `|w_i|_p <= 1`,
# constructively extracts a twist index `i < 1+n1` whose `p`-adic norm dominates the
# averaged projection norm `|sum_j w_j * proj_j|_p <= |proj_i|_p`!
def ultrametric_twist_extraction(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  ~p: Nat,
  ~n1: Nat,
  ~hw: @+i: Nat -> N.NatLt(i, 1n+n1) -> B.Q.le(PV.q_padic_norm(p, w(i)), B.Q.one()),
  +hp: N.IsPrime(p)
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    N.NatLt(i, 1n+n1),
    B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, proj(i)))>>:
  ultrametric_twist_extraction.go(~w, ~proj, p, n1,
    PV.ultrametric_averaging(p, hp,
      PV.WQ{w(0n), proj(0n)},
      build_twist_list(~w, ~proj, n1, 1n),
      all_weights_le_one_of_fn(~w, ~proj, ~p, ~(1n+n1), ~hw, 1n+n1, 0n, N.nat_le_refl(1n+n1))))

# Corollary for normalized character average `(1 / N) * sum_{i=0}^{N-1} w_i * proj_i` when `p ∤ N`
def inv_nat_padic_norm_eq_one(+p: Nat, +N_sz: Nat, +hp: N.IsPrime(p), +hN: N.NatLe(1n, N_sz),
  hndiv: B.Not(N.Divides(p, N_sz))) ->
  B.Q.eq(PV.q_padic_norm(p, B.Q.inv_posq(PV.posq_of_nat_pos(N_sz))), B.Q.one()):
  +pN = PV.posq_of_nat_pos(N_sz)
  +hN_eq = PV.pos_to_nat_of_nat_pos(N_sz, hN)
  +hv0 = PV.nat_padic_val_unique(p, N_sz, 0n, N_sz, hp, hN, hndiv, N.nat_add_zero_r(N_sz))
  +hvN = Equal.trans(Nat, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(N_sz))), PV.nat_padic_val(p, N_sz), 0n,
    Equal.cong(Nat, Nat, t => PV.nat_padic_val(p, t), PV.pos_to_nat(PV.pos_of_nat_pos(N_sz)), N_sz, hN_eq), hv0)
  +hv1 = PV.nat_padic_val_one(p, hp)
  +hposq = B.PosQ.eq_trans(
    PV.posq_padic_norm(p, B.PosQ.inv(pN)),
    B.PosQ.inv(PV.posq_padic_norm(p, pN)),
    B.PosQ.one(),
    PV.posq_padic_norm_inv(p, pN, hp),
    B.PosQ.eq_trans(
      B.PosQ.inv(PV.posq_padic_norm(p, pN)),
      B.PosQ.inv(B.PosQ.one()),
      B.PosQ.one(),
      B.PosQ.eq_sym(B.PosQ.inv(B.PosQ.one()), B.PosQ.inv(PV.posq_padic_norm(p, pN)),
        B.PosQ.le_antisymm(B.PosQ.inv(B.PosQ.one()), B.PosQ.inv(PV.posq_padic_norm(p, pN)),
          B.PosQ.le_of_eq(B.PosQ.inv(B.PosQ.one()), B.PosQ.inv(PV.posq_padic_norm(p, pN)),
            B.Eq.subst(B.PosQ, t => B.PosQ.eq(B.PosQ.inv(B.PosQ.one()), B.PosQ.inv(t)),
              B.PosQ.one(), PV.posq_padic_norm(p, pN),
              Equal.trans(B.PosQ, B.PosQ.one(),
                B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                PV.posq_padic_norm(p, pN),
                {==},
                Equal.trans(B.PosQ,
                  B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                  B.PosQ.mul(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                  PV.posq_padic_norm(p, pN),
                  Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), e), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                    0n, PV.nat_padic_val(p, 1n), Equal.sym(Nat, PV.nat_padic_val(p, 1n), 0n, hv1)),
                  Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)), B.PosQ.inv(W.powPosQ(N.nat_pred(p), e))),
                    0n, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(N_sz))),
                    Equal.sym(Nat, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(N_sz))), 0n, hvN)))),
              B.PosQ.eq_refl(B.PosQ.inv(B.PosQ.one())))),
          B.PosQ.le_of_eq(B.PosQ.inv(PV.posq_padic_norm(p, pN)), B.PosQ.inv(B.PosQ.one()),
            B.Eq.subst(B.PosQ, t => B.PosQ.eq(B.PosQ.inv(t), B.PosQ.inv(B.PosQ.one())),
              B.PosQ.one(), PV.posq_padic_norm(p, pN),
              Equal.trans(B.PosQ, B.PosQ.one(),
                B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                PV.posq_padic_norm(p, pN),
                {==},
                Equal.trans(B.PosQ,
                  B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                  B.PosQ.mul(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                  PV.posq_padic_norm(p, pN),
                  Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), e), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
                    0n, PV.nat_padic_val(p, 1n), Equal.sym(Nat, PV.nat_padic_val(p, 1n), 0n, hv1)),
                  Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)), B.PosQ.inv(W.powPosQ(N.nat_pred(p), e))),
                    0n, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(N_sz))),
                    Equal.sym(Nat, PV.nat_padic_val(p, PV.pos_to_nat(PV.pos_of_nat_pos(N_sz))), 0n, hvN)))),
              B.PosQ.eq_refl(B.PosQ.inv(B.PosQ.one())))))),
      B.PosQ.eq_refl(B.PosQ.one())))
  B.Q.eq_trans(
    PV.q_padic_norm(p, B.Q.inv_posq(pN)),
    B.Q.of_posq(PV.posq_padic_norm(p, B.PosQ.inv(pN))),
    B.Q.one(),
    PV.q_padic_norm_of_posq(p, B.PosQ.inv(pN)),
    B.PosQ.q_eq_of_eq(PV.posq_padic_norm(p, B.PosQ.inv(pN)), B.PosQ.one(), hposq))

def ultrametric_twist_extraction_normalized.go(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  +p: Nat,
  +n1: Nat,
  +hp: N.IsPrime(p),
  hInv1: B.Q.eq(PV.q_padic_norm(p, B.Q.inv_posq(PV.posq_of_nat_pos(1n+n1))), B.Q.one()),
  ex: B.PEx<&2, &2, Nat, i =>
    B.PAnd<&2, &2,
      N.NatLt(i, 1n+n1),
      B.Q.le(PV.q_padic_norm(p, twist_avg_proj(~w, ~proj, 1n+n1, 0n)), PV.q_padic_norm(p, proj(i)))>>
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    N.NatLt(i, 1n+n1),
    B.Q.le(
      PV.q_padic_norm(p, B.Q.div_posq(twist_avg_proj(~w, ~proj, 1n+n1, 0n), PV.posq_of_nat_pos(1n+n1))),
      PV.q_padic_norm(p, proj(i)))>>:
  match ex:
    case B.ExIntro{+i, B.AndIntro{hlt, hle}}:
      +avg = twist_avg_proj(~w, ~proj, 1n+n1, 0n)
      +invN = B.Q.inv_posq(PV.posq_of_nat_pos(1n+n1))
      +heq = B.Q.eq_trans(
        PV.q_padic_norm(p, B.Q.mul(avg, invN)),
        B.Q.mul(PV.q_padic_norm(p, avg), PV.q_padic_norm(p, invN)),
        PV.q_padic_norm(p, avg),
        PV.q_padic_norm_mul(p, avg, invN, hp),
        B.Q.eq_trans(
          B.Q.mul(PV.q_padic_norm(p, avg), PV.q_padic_norm(p, invN)),
          B.Q.mul(PV.q_padic_norm(p, avg), B.Q.one()),
          PV.q_padic_norm(p, avg),
          B.Q.mul_congr(PV.q_padic_norm(p, avg), PV.q_padic_norm(p, avg),
            PV.q_padic_norm(p, invN), B.Q.one(), B.Q.eq_refl(PV.q_padic_norm(p, avg)), hInv1),
          B.Q.mul_one_r(PV.q_padic_norm(p, avg))))
      B.ExIntro{i, B.AndIntro{hlt,
        B.Q.le_rw(PV.q_padic_norm(p, avg), PV.q_padic_norm(p, B.Q.mul(avg, invN)),
          PV.q_padic_norm(p, proj(i)), PV.q_padic_norm(p, proj(i)),
          B.Q.eq_sym(PV.q_padic_norm(p, B.Q.mul(avg, invN)), PV.q_padic_norm(p, avg), heq),
          B.Q.eq_refl(PV.q_padic_norm(p, proj(i))), hle)}}

def ultrametric_twist_extraction_normalized(
  ~w: Nat -> B.Q,
  ~proj: Nat -> B.Q,
  ~p: Nat,
  ~n1: Nat,
  ~hw: @+i: Nat -> N.NatLt(i, 1n+n1) -> B.Q.le(PV.q_padic_norm(p, w(i)), B.Q.one()),
  +hp: N.IsPrime(p),
  hndiv: B.Not(N.Divides(p, 1n+n1))
) -> B.PEx<&2, &2, Nat, i =>
  B.PAnd<&2, &2,
    N.NatLt(i, 1n+n1),
    B.Q.le(
      PV.q_padic_norm(p, B.Q.div_posq(twist_avg_proj(~w, ~proj, 1n+n1, 0n), PV.posq_of_nat_pos(1n+n1))),
      PV.q_padic_norm(p, proj(i)))>>:
  ultrametric_twist_extraction_normalized.go(~w, ~proj, p, n1, hp,
    inv_nat_padic_norm_eq_one(p, 1n+n1, hp, B.ExIntro{n1, {==}}, hndiv),
    ultrametric_twist_extraction(~w, ~proj, ~p, ~n1, ~hw, hp))

# ----------------------------------------------------------------------------
# 4. Concrete Non-Vacuity Checks
# ----------------------------------------------------------------------------

# --- 4.1. Concrete `2 x 2` (4 turns) and `3 x 3` (9 turns) Grid Exchange Witnesses ---

def GridExchangeWitness.walk(
  -m: Nat, -n: Nat, -sqFactor: Nat -> Nat -> B.PosQ,
  ex: GridExchangeWitness<m, n, sqFactor>
) -> GridWalk<bottom_right_moves(m, n), top_left_moves(m, n)>:
  match ex:
    case MkGridExchange{w, _, _}: w

def sqFactor_2x2(i: Nat, j: Nat) -> B.PosQ:
  match i j:
    case 0n 0n: B.PosQ.two()
    case 0n _: B.PosQ.three()
    case 1n+_ 0n: B.PosQ.five()
    case 1n+_ _: B.PosQ.seven()

def check_grid_exchange_2x2() -> GridExchangeWitness<2n, 2n, sqFactor_2x2>:
  grid_exchange_m_squared(~sqFactor_2x2, 2n)

def check_grid_2x2_turns_4() ->
  {GridWalk.turns(bottom_right_moves(2n, 2n), top_left_moves(2n, 2n),
     GridExchangeWitness.walk(2n, 2n, sqFactor_2x2, check_grid_exchange_2x2())) == 4n : Nat}:
  {==}

def check_grid_2x2_factor_210() ->
  B.PosQ.eq(rect_prod(~sqFactor_2x2, 2n, 2n, 0n, 0n), B.PosQ.of_pos(B.Pos.of_nat_succ(209n))):
  {==}

def sqFactor_3x3(i: Nat, j: Nat) -> B.PosQ:
  PV.posq_of_nat_pos(2n+Nat.add(i, j))

def check_grid_exchange_3x3() -> GridExchangeWitness<3n, 3n, sqFactor_3x3>:
  grid_exchange_m_squared(~sqFactor_3x3, 3n)

def check_grid_3x3_turns_9() ->
  {GridWalk.turns(bottom_right_moves(3n, 3n), top_left_moves(3n, 3n),
     GridExchangeWitness.walk(3n, 3n, sqFactor_3x3, check_grid_exchange_3x3())) == 9n : Nat}:
  {==}

def check_grid_3x3_factor() ->
  B.PosQ.eq(rect_prod(~sqFactor_3x3, 3n, 3n, 0n, 0n),
    B.PosQ.mul(B.PosQ.of_pos(B.Pos.of_nat_succ(23n)),
      B.PosQ.mul(B.PosQ.of_pos(B.Pos.of_nat_succ(59n)),
                 B.PosQ.of_pos(B.Pos.of_nat_succ(119n))))):
  {==}

# --- 4.2. Concrete Kummer-Chart Walk Witnesses at `p = 5` ---

def check_prime_5() -> N.IsPrime(5n):
  {==}

# (a) Positive-weights profile at `p = 5`: 0 negative jumps => total crystalline defect = 0!
def kummer_pos_jumps_p5() -> List<&2, KummerJump>:
  Con{KJ{0n, PosJump{}, 2n, LowJump{}, True{}},
  Con{KJ{3n, PosJump{}, 7n, SafeHighJump{}, False{}},
  Con{KJ{6n, PosJump{}, 13n, SafeHighJump{}, True{}}, Nil{}}}}

def check_kummer_pos_zero_loss_p5() -> {kummer_walk_defect(kummer_pos_jumps_p5(), 5n, 2n) == 0n : Nat}:
  kummer_walk_zero_loss_pos_weights(kummer_pos_jumps_p5(), 5n, 2n, {==})

# (b) Mixed low-jump + safe-high-jump profile at `p = 5`, `windowWidth = 2`, `W_max = 12`:
#     - pos 0: NonPosJump, w = 7  (LowJump, thick):  1 + floor(7/5)  + (2+1) = 5
#     - pos 3: NonPosJump, w = 19 (SafeHigh, thin):  0               + 2     = 2  (|19-7|=12, 5∤12; 5∤19)
#     - pos 6: NonPosJump, w = 11 (LowJump, thick):  1 + floor(11/5) + (2+1) = 6  (|11-19|=8, 5∤8)
#     Total defect = 13 <= 2*(1 + 12/5) + 3*(2 + 1) = 79/5!
#     Thick positions [0, 6] have step gap 6 >= 3 = 1 + windowWidth => No3APStep(2)!
def kummer_mixed_jumps_p5() -> List<&2, KummerJump>:
  Con{KJ{0n, NonPosJump{}, 7n, LowJump{}, True{}},
  Con{KJ{3n, NonPosJump{}, 19n, SafeHighJump{}, False{}},
  Con{KJ{6n, NonPosJump{}, 11n, LowJump{}, True{}}, Nil{}}}}

def check_kummer_profile_p5() -> KummerProfile:
  MkKummerProfile{
    5n,
    check_prime_5(),
    B.ExIntro{0n, {==}},
    2n,
    12n,
    kummer_mixed_jumps_p5(),
    B.AndIntro{B.ExIntro{5n, {==}}, B.AndIntro{B.ExIntro{1n, {==}}, Unit{}}},
    B.AndIntro{Unit{}, B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{Unit{}, B.AndIntro{{==}, Unit{}}}}}},
    B.AndIntro{B.ExIntro{3n, {==}}, Unit{}}
  }

def check_kummer_defect_val_p5() -> {kummer_walk_defect(kummer_mixed_jumps_p5(), 5n, 2n) == 13n : Nat}:
  {==}

def check_kummer_cup_bound_p5() -> KummerProfileCupBound(check_kummer_profile_p5()):
  kummer_profile_cup_orthogonality_bound(check_kummer_profile_p5())

# --- 4.3. Concrete Tested Clearing Budget Check at `D = 12, a = 2, b = 3` (`M = 2`) ---

def budget_12_2_3(p: Nat) -> B.PosQ:
  match p:
    case 2n: B.PosQ.two()
    case _: B.PosQ.one()

def budget_12_2_3_gt2(+p: Nat, hgt: N.NatLt(2n, p),
  h1: B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))), B.PosQ.one())) ->
  B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))), budget_12_2_3(p)):
  match p hgt h1:
    case 0n hgt0 _:
      B.Empty.elim(B.PosQ.le(PV.posq_padic_norm(0n, B.PosQ.inv(PV.posq_of_nat_pos(2n))), B.PosQ.one()),
        N.nat_lt_not_le(2n, 0n, hgt0, B.ExIntro{2n, {==}}))
    case 1n hgt1 _:
      B.Empty.elim(B.PosQ.le(PV.posq_padic_norm(1n, B.PosQ.inv(PV.posq_of_nat_pos(2n))), B.PosQ.one()),
        N.nat_lt_not_le(2n, 1n, hgt1, B.ExIntro{1n, {==}}))
    case 2n hgt2 _:
      B.Empty.elim(B.PosQ.le(PV.posq_padic_norm(2n, B.PosQ.inv(PV.posq_of_nat_pos(2n))), B.PosQ.two()),
        N.nat_lt_irrefl(2n, hgt2))
    case 3n+_ _ h1ok: h1ok

def budget_12_2_3_valid.cmp(+p: Nat, +hp: N.IsPrime(p),
  cmp: B.POr<&2, &2, {p == 2n : Nat}, B.POr<&2, &2, N.NatLt(p, 2n), N.NatLt(2n, p)>>) ->
  B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))), budget_12_2_3(p)):
  match cmp:
    case B.OrL{heq}:
      B.Eq.subst(Nat, t => B.PosQ.le(PV.posq_padic_norm(t, B.PosQ.inv(PV.posq_of_nat_pos(2n))), budget_12_2_3(t)),
        2n, p, Equal.sym(Nat, p, 2n, heq), B.PosQ.le_refl(B.PosQ.two()))
    case B.OrR{B.OrL{hlt}}:
      B.Empty.elim(B.PosQ.le(PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))), budget_12_2_3(p)),
        N.nat_lt_not_le(p, 2n, hlt, N.prime_ge2(p, hp)))
    case B.OrR{B.OrR{+hgt}}:
      +hv0 = PV.nat_padic_val_prime_ne(p, 2n, hp, {==},
        heq => PV.nat_lt_ne(2n, p, hgt, Equal.sym(Nat, p, 2n, heq)))
      +hv1 = PV.nat_padic_val_one(p, hp)
      +hnorm1 = Equal.trans(B.PosQ,
        PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))),
        B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
        B.PosQ.one(),
        Equal.trans(B.PosQ,
          B.PosQ.mul(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 2n)), B.PosQ.inv(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)))),
          B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)))),
          B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), 0n))),
          Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), e), B.PosQ.inv(W.powPosQ(N.nat_pred(p), PV.nat_padic_val(p, 1n)))),
            PV.nat_padic_val(p, 2n), 0n, hv0),
          Equal.cong(Nat, B.PosQ, e => B.PosQ.mul(W.powPosQ(N.nat_pred(p), 0n), B.PosQ.inv(W.powPosQ(N.nat_pred(p), e))),
            PV.nat_padic_val(p, 1n), 0n, hv1)),
        {==})
      +h1 = B.Eq.subst(B.PosQ, t => B.PosQ.le(t, B.PosQ.one()), B.PosQ.one(),
        PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))),
        Equal.sym(B.PosQ, PV.posq_padic_norm(p, B.PosQ.inv(PV.posq_of_nat_pos(2n))), B.PosQ.one(), hnorm1),
        B.PosQ.le_refl(B.PosQ.one()))
      budget_12_2_3_gt2(p, hgt, h1)

def check_clearing_M_12_2_3() -> {PV.tested_clearing_multiplier(12n, 2n, 3n) == 2n : Nat}:
  {==}

def check_congruence_clearing_12_2_3() -> CongruenceClearingBudget<12n, 2n, 3n, budget_12_2_3>:
  congruence_clearing_budget(~12n, ~2n, ~3n, ~budget_12_2_3,
    ~(+p => +hp => budget_12_2_3_valid.cmp(p, hp, N.nat_trichotomy(p, 2n))),
    B.ExIntro{11n, {==}}, B.ExIntro{1n, {==}}, B.ExIntro{2n, {==}})

# --- 4.4. Concrete Ultrametric Twist Extraction Witness at `p = 5` ---

def sample_twist_w(i: Nat) -> B.Q:
  match i:
    case 0n: B.Q.one()
    case 1n: B.Q.two()
    case _: B.Q.three()

def sample_twist_proj(i: Nat) -> B.Q:
  match i:
    case 0n: B.Q.of_posq(B.PosQ.fifth())
    case 1n: B.Q.two()
    case _: B.Q.of_posq(B.PosQ.mul(B.PosQ.fifth(), B.PosQ.fifth()))

def sample_twist_w_le_one(+i: Nat, _hlt: N.NatLt(i, 3n)) ->
  B.Q.le(PV.q_padic_norm(5n, sample_twist_w(i)), B.Q.one()):
  match i:
    case 0n: B.Q.le_of_dec(PV.q_padic_norm(5n, B.Q.one()), B.Q.one(), {==})
    case 1n: B.Q.le_of_dec(PV.q_padic_norm(5n, B.Q.two()), B.Q.one(), {==})
    case 2n+_: B.Q.le_of_dec(PV.q_padic_norm(5n, B.Q.three()), B.Q.one(), {==})

def check_ultrametric_twist_p5() ->
  B.PEx<&2, &2, Nat, i =>
    B.PAnd<&2, &2,
      N.NatLt(i, 3n),
      B.Q.le(PV.q_padic_norm(5n, twist_avg_proj(~sample_twist_w, ~sample_twist_proj, 3n, 0n)),
             PV.q_padic_norm(5n, sample_twist_proj(i)))>>:
  ultrametric_twist_extraction(~sample_twist_w, ~sample_twist_proj, ~5n, ~2n,
    ~sample_twist_w_le_one, check_prime_5())

# --- 4.5. Instantiation Witnesses for `chain_volume_factors_into_m_lifts`,
#          `congruence_clearing_sharp_padic`, and `ultrametric_twist_extraction_normalized` ---

# Concrete `m = 2` Alpöge chain-volume factorization check on `PV.rational_wallet_system()`!
def check_chain_volume_2_lifts() ->
  W.HeightLe<PV.rational_wallet_system(),
    B.PosQ.mul(B.PosQ.one(), posq_prod_range(~(_ => B.PosQ.one()), 2n, 1n)),
    W.unitFamily(~PV.rational_wallet_system())>:
  chain_volume_factors_into_m_lifts(
    ~PV.rational_wallet_system(),
    ~2n,
    ~B.PosQ.one(),
    ~(_ => B.PosQ.one()),
    ~W.unitFamily(~PV.rational_wallet_system()),
    ~(_ => W.unitFamily(~PV.rational_wallet_system())),
    ~W.unitFamily(~PV.rational_wallet_system()),
    ~(_ => _ => _ => B.PosQ.one()),
    ~(_ => _ => B.PosQ.one()),
    ~(_ => _ => _ => _ => B.PosQ.eq_refl(B.PosQ.one())),
    ~(+p => PV.posq_padic_norm_one(PV.Prime.val(p), PV.Prime.is_prime(p))),
    ~(+p => B.PosQ.eq_sym(PV.posq_padic_norm(PV.Prime.val(p), B.PosQ.one()), B.PosQ.one(),
      PV.posq_padic_norm_one(PV.Prime.val(p), PV.Prime.is_prime(p)))),
    ~(+p => (
      +n1 = PV.posq_padic_norm(PV.Prime.val(p), B.PosQ.one())
      +h1 = PV.posq_padic_norm_one(PV.Prime.val(p), PV.Prime.is_prime(p))
      B.PosQ.eq_sym(
        B.PosQ.mul(n1, B.PosQ.mul(n1, B.PosQ.one())), B.PosQ.one(),
        B.PosQ.eq_trans(B.PosQ.mul(n1, B.PosQ.mul(n1, B.PosQ.one())), B.PosQ.mul(B.PosQ.one(), B.PosQ.mul(B.PosQ.one(), B.PosQ.one())), B.PosQ.one(),
          W.PosQ.mul_congr(n1, B.PosQ.one(), B.PosQ.mul(n1, B.PosQ.one()), B.PosQ.mul(B.PosQ.one(), B.PosQ.one()),
            h1, W.PosQ.mul_congr(n1, B.PosQ.one(), B.PosQ.one(), B.PosQ.one(), h1, B.PosQ.eq_refl(B.PosQ.one()))),
          {==}))
    )),
    ~(_ => W.heightLe_one(~PV.rational_wallet_system())),
    W.heightLe_one(~PV.rational_wallet_system()))

# Concrete normalized twist extraction check at `p = 5`, `N = 3` (`5 ∤ 3`)!
def check_ultrametric_twist_norm_p5() ->
  B.PEx<&2, &2, Nat, i =>
    B.PAnd<&2, &2,
      N.NatLt(i, 3n),
      B.Q.le(
        PV.q_padic_norm(5n, B.Q.div_posq(twist_avg_proj(~sample_twist_w, ~sample_twist_proj, 3n, 0n), PV.posq_of_nat_pos(3n))),
        PV.q_padic_norm(5n, sample_twist_proj(i)))>>:
  ultrametric_twist_extraction_normalized(~sample_twist_w, ~sample_twist_proj, ~5n, ~2n,
    ~sample_twist_w_le_one, check_prime_5(),
    hdiv => N.div_bool_false_not_div(4n, 3n, {==}, hdiv))

# Concrete sharpness check via `congruence_clearing_sharp_padic`: `C = 6` clears `k * 2 * 3 / 12` => `2 | 6`!
def check_clearing_sharp_padic_12_2_3() -> N.Divides(PV.tested_clearing_multiplier(12n, 2n, 3n), 6n):
  congruence_clearing_sharp_padic(~12n, ~2n, ~3n, ~6n,
    ~(+k => +hk => +p => +hp => (
      +hk6 = PV.nat_mul_pos(k, 6n, hk, B.ExIntro{5n, {==}})
      +h6k6 = PV.nat_mul_pos(6n, N.nat_mul(k, 6n), B.ExIntro{5n, {==}}, hk6)
      +hdiv12 = {B.ExIntro{N.nat_mul(3n, k),
        Equal.trans(Nat, N.nat_mul(12n, N.nat_mul(3n, k)), N.nat_mul(36n, k), N.nat_mul(6n, N.nat_mul(k, 6n)),
          Equal.sym(Nat, N.nat_mul(N.nat_mul(12n, 3n), k), N.nat_mul(12n, N.nat_mul(3n, k)), N.nat_mul_assoc(12n, 3n, k)),
          Equal.trans(Nat, N.nat_mul(36n, k), N.nat_mul(N.nat_mul(6n, 6n), k), N.nat_mul(6n, N.nat_mul(k, 6n)),
            {==},
            Equal.trans(Nat, N.nat_mul(N.nat_mul(6n, 6n), k), N.nat_mul(6n, N.nat_mul(6n, k)), N.nat_mul(6n, N.nat_mul(k, 6n)),
              N.nat_mul_assoc(6n, 6n, k),
              Equal.cong(Nat, Nat, t => N.nat_mul(6n, t), N.nat_mul(6n, k), N.nat_mul(k, 6n), N.nat_mul_comm(6n, k)))))} : N.Divides(12n, N.nat_mul(6n, N.nat_mul(k, 6n)))}
      W.PosQ.le_rw(
        PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(6n, N.nat_mul(k, 6n)), 12n)),
        PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(6n), PV.posq_ratio_nat(N.nat_mul(k, 6n), 12n))),
        B.PosQ.one(), B.PosQ.one(),
        B.PosQ.eq_sym(
          PV.posq_padic_norm(p, B.PosQ.mul(PV.posq_of_nat_pos(6n), PV.posq_ratio_nat(N.nat_mul(k, 6n), 12n))),
          PV.posq_padic_norm(p, PV.posq_ratio_nat(N.nat_mul(6n, N.nat_mul(k, 6n)), 12n)),
          PV.posq_padic_norm_congr(p,
            B.PosQ.mul(PV.posq_of_nat_pos(6n), PV.posq_ratio_nat(N.nat_mul(k, 6n), 12n)),
            PV.posq_ratio_nat(N.nat_mul(6n, N.nat_mul(k, 6n)), 12n), hp,
            PV.posq_mul_nat_ratio_eq(6n, N.nat_mul(k, 6n), 12n, B.ExIntro{5n, {==}}, hk6, B.ExIntro{11n, {==}}))),
        B.PosQ.eq_refl(B.PosQ.one()),
        padic_norm_le_one_of_nat_div(p, 12n, N.nat_mul(6n, N.nat_mul(k, 6n)), hp, B.ExIntro{11n, {==}}, h6k6, hdiv12))
    )),
    B.ExIntro{11n, {==}}, B.ExIntro{1n, {==}}, B.ExIntro{2n, {==}}, B.ExIntro{5n, {==}})
