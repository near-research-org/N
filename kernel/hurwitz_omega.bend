import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./equidynamics.bend as EC
import ./omega_completeness.bend as OC

# ============================================================================
# Theory of N (`ToN`) — Hurwitz Quaternion Arithmetic (24-Cell Euclidean
# Division & Hurwitz Prime Factorization) + Unified Polymorphic ω-Completeness
# over `(Domain, EquiCat)` (`kernel/hurwitz_omega.bend`)
#
# Pure constructive Bend 2: total, terminating, assumption-free kernel module.
# All imports stay strictly inside `./`.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Exact Bridges Between `Pos`, `BNat`, `Z`, `Nat`, and `Q`
# ----------------------------------------------------------------------------

def pos_to_nat(p: B.Pos) -> Nat:
  match p:
    case B.P1{}: 1n
    case B.P0{+q}: Nat.add(pos_to_nat(q), pos_to_nat(q))
    case B.PI{+q}: 1n+Nat.add(pos_to_nat(q), pos_to_nat(q))

def bnat_to_nat(b: B.BNat) -> Nat:
  match b:
    case B.BZ{}: 0n
    case B.BP{p}: pos_to_nat(p)

def z_of_nat(n: Nat) -> B.Z:
  match n:
    case 0n: B.Z.zero()
    case 1n+p: B.Z.of_pos(B.Pos.of_nat_succ(p))

def z_to_nat(+z: B.Z) -> Nat:
  N.nat_sub(bnat_to_nat(B.Z.p(z)), bnat_to_nat(B.Z.n(z)))

def z_two() -> B.Z: B.Z.of_pos(B.Pos.two())
def z_neg_one() -> B.Z: B.Z.neg(B.Z.one())

def pos_add_self(+p: B.Pos) -> {B.Pos.add(p, p) == B.P0{p} : B.Pos}:
  match p:
    case B.P1{}: {==}
    case B.P0{+q}: Equal.cong(B.Pos, B.Pos, t => B.P0{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))
    case B.PI{+q}: Equal.cong(B.Pos, B.Pos, t => B.P0{B.Pos.succ(t)}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))

def q_of_pos_p0(+p: B.Pos) -> B.Q.eq(B.Q.of_pos(B.P0{p}), B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p))):
  B.Q.eq_trans(
    B.Q.of_pos(B.P0{p}),
    B.Q.of_pos(B.Pos.add(p, p)),
    B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p)),
    N.q_of_pos_congr(B.P0{p}, B.Pos.add(p, p), Equal.sym(B.Pos, B.Pos.add(p, p), B.P0{p}, pos_add_self(p))),
    N.q_of_pos_add(p, p))

def q_of_pos_pi(+p: B.Pos) -> B.Q.eq(B.Q.of_pos(B.PI{p}), B.Q.add(B.Q.one(), B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p)))):
  +e1 = Equal.trans(B.Pos, B.Pos.add(B.P1{}, B.P0{p}), B.Pos.add(B.P0{p}, B.P1{}), B.PI{p},
    B.Pos.add_comm(B.P1{}, B.P0{p}),
    B.Pos.add_one_r(B.P0{p}))
  B.Q.eq_trans(
    B.Q.of_pos(B.PI{p}),
    B.Q.of_pos(B.Pos.add(B.P1{}, B.P0{p})),
    B.Q.add(B.Q.one(), B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p))),
    N.q_of_pos_congr(B.PI{p}, B.Pos.add(B.P1{}, B.P0{p}), Equal.sym(B.Pos, B.Pos.add(B.P1{}, B.P0{p}), B.PI{p}, e1)),
    B.Q.eq_trans(
      B.Q.of_pos(B.Pos.add(B.P1{}, B.P0{p})),
      B.Q.add(B.Q.one(), B.Q.of_pos(B.P0{p})),
      B.Q.add(B.Q.one(), B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p))),
      N.q_of_pos_add(B.P1{}, B.P0{p}),
      B.Q.add_congr(B.Q.one(), B.Q.one(), B.Q.of_pos(B.P0{p}), B.Q.add(B.Q.of_pos(p), B.Q.of_pos(p)),
        B.Q.eq_refl(B.Q.one()), q_of_pos_p0(p))))

def q_of_nat_pos_to_nat(+p: B.Pos) -> B.Q.eq(N.q_of_nat(pos_to_nat(p)), B.Q.of_pos(p)):
  match p:
    case B.P1{}: B.Q.eq_refl(B.Q.one())
    case B.P0{+q}:
      +ih = q_of_nat_pos_to_nat(q)
      B.Q.eq_trans(
        N.q_of_nat(Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.Q.add(N.q_of_nat(pos_to_nat(q)), N.q_of_nat(pos_to_nat(q))),
        B.Q.of_pos(B.P0{q}),
        N.q_of_nat_add(pos_to_nat(q), pos_to_nat(q)),
        B.Q.eq_trans(
          B.Q.add(N.q_of_nat(pos_to_nat(q)), N.q_of_nat(pos_to_nat(q))),
          B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)),
          B.Q.of_pos(B.P0{q}),
          B.Q.add_congr(N.q_of_nat(pos_to_nat(q)), B.Q.of_pos(q), N.q_of_nat(pos_to_nat(q)), B.Q.of_pos(q), ih, ih),
          B.Q.eq_sym(B.Q.of_pos(B.P0{q}), B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)), q_of_pos_p0(q))))
    case B.PI{+q}:
      +ih = q_of_nat_pos_to_nat(q)
      +h2 = B.Q.eq_trans(
        N.q_of_nat(Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.Q.add(N.q_of_nat(pos_to_nat(q)), N.q_of_nat(pos_to_nat(q))),
        B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)),
        N.q_of_nat_add(pos_to_nat(q), pos_to_nat(q)),
        B.Q.add_congr(N.q_of_nat(pos_to_nat(q)), B.Q.of_pos(q), N.q_of_nat(pos_to_nat(q)), B.Q.of_pos(q), ih, ih))
      B.Q.eq_trans(
        N.q_of_nat(1n+Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.Q.add(B.Q.one(), N.q_of_nat(Nat.add(pos_to_nat(q), pos_to_nat(q)))),
        B.Q.of_pos(B.PI{q}),
        N.q_of_nat_succ_eq(Nat.add(pos_to_nat(q), pos_to_nat(q))),
        B.Q.eq_trans(
          B.Q.add(B.Q.one(), N.q_of_nat(Nat.add(pos_to_nat(q), pos_to_nat(q)))),
          B.Q.add(B.Q.one(), B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q))),
          B.Q.of_pos(B.PI{q}),
          B.Q.add_congr(B.Q.one(), B.Q.one(), N.q_of_nat(Nat.add(pos_to_nat(q), pos_to_nat(q))),
            B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)), B.Q.eq_refl(B.Q.one()), h2),
          B.Q.eq_sym(B.Q.of_pos(B.PI{q}), B.Q.add(B.Q.one(), B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q))), q_of_pos_pi(q))))

def q_of_nat_bnat_to_nat(+b: B.BNat) -> B.Q.eq(N.q_of_nat(bnat_to_nat(b)), B.Q.of_bnat(b)):
  match b:
    case B.BZ{}: B.Q.eq_refl(B.Q.zero())
    case B.BP{+p}: q_of_nat_pos_to_nat(p)

def q_of_nat_z_of_nat(+n: Nat) -> B.Q.eq(B.Q.of_z(z_of_nat(n)), N.q_of_nat(n)):
  match n:
    case 0n: B.Q.eq_refl(B.Q.zero())
    case 1n+p: B.Q.eq_refl(N.q_of_nat(1n+p))

def q_of_nat_lt_of_nat_lt(+a: Nat, +b: Nat, hlt: N.NatLt(a, b)) -> B.Q.lt(N.q_of_nat(a), N.q_of_nat(b)):
  match hlt:
    case B.ExIntro{+d, hd}:
      +hadd = B.Eq.subst(Nat, t => B.Q.eq(N.q_of_nat(t), B.Q.add(N.q_of_nat(1n+a), N.q_of_nat(d))),
        1n+Nat.add(a, d), b, hd, N.q_of_nat_add(1n+a, d))
      +hstep = B.Q.eq_trans(N.q_of_nat(b), B.Q.add(N.q_of_nat(1n+a), N.q_of_nat(d)),
        B.Q.add(N.q_of_nat(a), B.Q.add(B.Q.one(), N.q_of_nat(d))),
        hadd,
        B.Q.eq_trans(B.Q.add(N.q_of_nat(1n+a), N.q_of_nat(d)),
          B.Q.add(B.Q.add(B.Q.one(), N.q_of_nat(a)), N.q_of_nat(d)),
          B.Q.add(N.q_of_nat(a), B.Q.add(B.Q.one(), N.q_of_nat(d))),
          B.Q.add_congr(N.q_of_nat(1n+a), B.Q.add(B.Q.one(), N.q_of_nat(a)), N.q_of_nat(d), N.q_of_nat(d),
            N.q_of_nat_succ_eq(a), B.Q.eq_refl(N.q_of_nat(d))),
          R.Ring.q_eq({Con{N.q_of_nat(a), Con{N.q_of_nat(d), Nil{}}} : R.QEnv()},
            R.QAdd{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}},
            R.QAdd{R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}, {==})))
      +hpos = B.Q.pos_add_nonneg(B.Q.one(), N.q_of_nat(d), B.Q.pos_one(), N.q_of_nat_nonneg(d))
      +hsub = B.Q.eq_trans(B.Q.sub(N.q_of_nat(b), N.q_of_nat(a)),
        B.Q.sub(B.Q.add(N.q_of_nat(a), B.Q.add(B.Q.one(), N.q_of_nat(d))), N.q_of_nat(a)),
        B.Q.add(B.Q.one(), N.q_of_nat(d)),
        B.Q.sub_congr(N.q_of_nat(b), B.Q.add(N.q_of_nat(a), B.Q.add(B.Q.one(), N.q_of_nat(d))),
          N.q_of_nat(a), N.q_of_nat(a), hstep, B.Q.eq_refl(N.q_of_nat(a))),
        R.Ring.q_eq({Con{N.q_of_nat(a), Con{N.q_of_nat(d), Nil{}}} : R.QEnv()},
          R.QSub{R.QAdd{R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}, R.QV{0}},
          R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, {==}))
      B.Q.lt_of_pos_sub(N.q_of_nat(a), N.q_of_nat(b),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.one(), N.q_of_nat(d)), B.Q.sub(N.q_of_nat(b), N.q_of_nat(a)),
          B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(N.q_of_nat(b), N.q_of_nat(a)), B.Q.add(B.Q.one(), N.q_of_nat(d)), hsub), hpos))

def q_of_nat_le_reflect.go(+a: Nat, +b: Nat, hle: B.Q.le(N.q_of_nat(a), N.q_of_nat(b)),
  cmp: B.POr<&2, &2, N.NatLe(a, b), N.NatLe(b, a)>) -> N.NatLe(a, b):
  match cmp:
    case B.OrL{hab}: hab
    case B.OrR{B.ExIntro{+d, hd}}:
      match d hd:
        case 0n e0:
          B.ExIntro{0n, Equal.trans(Nat, Nat.add(a, 0n), a, b, N.nat_add_zero_r(a),
            Equal.sym(Nat, b, a, Equal.trans(Nat, b, Nat.add(b, 0n), a, Equal.sym(Nat, Nat.add(b, 0n), b, N.nat_add_zero_r(b)), e0)))}
        case 1n+d1 e1:
          +hlt = q_of_nat_lt_of_nat_lt(b, a, B.ExIntro{d1, Equal.trans(Nat, 1n+Nat.add(b, d1), Nat.add(b, 1n+d1), a,
            Equal.sym(Nat, Nat.add(b, 1n+d1), 1n+Nat.add(b, d1), N.nat_add_succ_r(b, d1)), e1)})
          B.Empty.elim(N.NatLe(a, b), B.Q.lt_not_le(N.q_of_nat(b), N.q_of_nat(a), hlt, hle))

def q_of_nat_le_reflect(+a: Nat, +b: Nat, hle: B.Q.le(N.q_of_nat(a), N.q_of_nat(b))) -> N.NatLe(a, b):
  q_of_nat_le_reflect.go(a, b, hle, N.nat_le_total(a, b))

def q_of_nat_inj(+a: Nat, +b: Nat, +heq: B.Q.eq(N.q_of_nat(a), N.q_of_nat(b))) -> {a == b : Nat}:
  N.nat_le_antisym(a, b,
    q_of_nat_le_reflect(a, b, B.Q.le_of_eq(N.q_of_nat(a), N.q_of_nat(b), heq)),
    q_of_nat_le_reflect(b, a, B.Q.le_of_eq(N.q_of_nat(b), N.q_of_nat(a), B.Q.eq_sym(N.q_of_nat(a), N.q_of_nat(b), heq))))

def q_of_nat_lt_reflect.go(+a: Nat, +b: Nat, hlt: B.Q.lt(N.q_of_nat(a), N.q_of_nat(b)),
  cmp: B.POr<&2, &2, {a == b : Nat}, B.POr<&2, &2, N.NatLt(a, b), N.NatLt(b, a)>>) -> N.NatLt(a, b):
  match cmp:
    case B.OrL{heq}:
      B.Empty.elim(N.NatLt(a, b), B.Q.lt_not_le(N.q_of_nat(a), N.q_of_nat(b), hlt,
        B.Q.le_of_eq(N.q_of_nat(b), N.q_of_nat(a), B.Q.eq_sym(N.q_of_nat(a), N.q_of_nat(b), N.q_of_nat_congr(a, b, heq)))))
    case B.OrR{B.OrL{hab}}: hab
    case B.OrR{B.OrR{hba}}:
      B.Empty.elim(N.NatLt(a, b), B.Q.lt_not_le(N.q_of_nat(a), N.q_of_nat(b), hlt,
        B.Q.le_of_lt(N.q_of_nat(b), N.q_of_nat(a), q_of_nat_lt_of_nat_lt(b, a, hba))))

def q_of_nat_lt_reflect(+a: Nat, +b: Nat, hlt: B.Q.lt(N.q_of_nat(a), N.q_of_nat(b))) -> N.NatLt(a, b):
  q_of_nat_lt_reflect.go(a, b, hlt, N.nat_trichotomy(a, b))

def q_of_z_eq_diff(+z: B.Z) -> B.Q.eq(B.Q.of_z(z), B.Q.sub(N.q_of_nat(bnat_to_nat(B.Z.p(z))), N.q_of_nat(bnat_to_nat(B.Z.n(z))))):
  match z:
    case B.Z{+zp, +zn}:
      +h1 = B.Q.eq_trans(
        B.Q.sub(B.Q.of_bnat(zp), B.Q.of_bnat(zn)),
        B.Q.of_z(B.Z{zp, zn}),
        B.Q.of_z(B.Z{zp, zn}),
        Equal.trans(B.BNat,
          B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BNat.mul(B.BZ{}, B.BP{B.P1{}})), B.BP{B.P1{}}),
            B.BNat.mul(zn, B.BP{B.Pos.mul(B.P1{}, B.P1{})})),
          B.BNat.add(zp, zn),
          B.BNat.add(B.BNat.mul(zp, B.BP{B.Pos.mul(B.P1{}, B.P1{})}),
            B.BNat.mul(B.BNat.add(B.BNat.mul(B.BZ{}, B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}})), B.BP{B.P1{}})),
          Equal.trans(B.BNat,
            B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}})),
            B.BNat.add(B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), zn),
            B.BNat.add(zp, zn),
            Equal.trans(B.BNat,
              B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}})),
              B.BNat.add(B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}})),
              B.BNat.add(B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), zn),
              Equal.cong(B.BNat, B.BNat, t => B.BNat.add(B.BNat.mul(t, B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}})),
                B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BZ{}), B.BNat.mul(zp, B.BP{B.P1{}}), B.BNat.add_zero_r(B.BNat.mul(zp, B.BP{B.P1{}}))),
              Equal.cong(B.BNat, B.BNat, t => B.BNat.add(B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), t),
                B.BNat.mul(zn, B.BP{B.P1{}}), zn, B.BNat.mul_one_r(zn))),
            Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, zn),
              B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), zp,
              Equal.trans(B.BNat, B.BNat.mul(B.BNat.mul(zp, B.BP{B.P1{}}), B.BP{B.P1{}}), B.BNat.mul(zp, B.BP{B.P1{}}), zp,
                B.BNat.mul_one_r(B.BNat.mul(zp, B.BP{B.P1{}})), B.BNat.mul_one_r(zp)))),
          Equal.sym(B.BNat,
            B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}})),
            B.BNat.add(zp, zn),
            Equal.trans(B.BNat,
              B.BNat.add(B.BNat.mul(zp, B.BP{B.P1{}}), B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}})),
              B.BNat.add(zp, B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}})),
              B.BNat.add(zp, zn),
              Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}})),
                B.BNat.mul(zp, B.BP{B.P1{}}), zp, B.BNat.mul_one_r(zp)),
              Equal.cong(B.BNat, B.BNat, t => B.BNat.add(zp, t),
                B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}}), zn,
                Equal.trans(B.BNat, B.BNat.mul(B.BNat.mul(zn, B.BP{B.P1{}}), B.BP{B.P1{}}), B.BNat.mul(zn, B.BP{B.P1{}}), zn,
                  B.BNat.mul_one_r(B.BNat.mul(zn, B.BP{B.P1{}})), B.BNat.mul_one_r(zn)))))),
        B.Q.eq_refl(B.Q.of_z(B.Z{zp, zn})))
      B.Q.eq_trans(
        B.Q.of_z(B.Z{zp, zn}),
        B.Q.sub(B.Q.of_bnat(zp), B.Q.of_bnat(zn)),
        B.Q.sub(N.q_of_nat(bnat_to_nat(zp)), N.q_of_nat(bnat_to_nat(zn))),
        B.Q.eq_sym(B.Q.sub(B.Q.of_bnat(zp), B.Q.of_bnat(zn)), B.Q.of_z(B.Z{zp, zn}), h1),
        B.Q.sub_congr(B.Q.of_bnat(zp), N.q_of_nat(bnat_to_nat(zp)), B.Q.of_bnat(zn), N.q_of_nat(bnat_to_nat(zn)),
          B.Q.eq_sym(N.q_of_nat(bnat_to_nat(zp)), B.Q.of_bnat(zp), q_of_nat_bnat_to_nat(zp)),
          B.Q.eq_sym(N.q_of_nat(bnat_to_nat(zn)), B.Q.of_bnat(zn), q_of_nat_bnat_to_nat(zn))))

def q_of_nat_z_to_nat(+z: B.Z, hnn: B.Q.nonneg(B.Q.of_z(z))) -> B.Q.eq(N.q_of_nat(z_to_nat(z)), B.Q.of_z(z)):
  +np = bnat_to_nat(B.Z.p(z))
  +nn = bnat_to_nat(B.Z.n(z))
  +hdiff = q_of_z_eq_diff(z)
  +hsub_nn = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.of_z(z), B.Q.sub(N.q_of_nat(np), N.q_of_nat(nn)),
    B.Q.eq_refl(B.Q.zero()), hdiff, hnn)
  +hle_q = B.Q.le_of_nonneg_sub(N.q_of_nat(nn), N.q_of_nat(np), hsub_nn)
  +hle_n = q_of_nat_le_reflect(nn, np, hle_q)
  +hadd_n = N.nat_add_sub_of_le(nn, np, hle_n)
  +hadd_q = B.Q.eq_trans(B.Q.add(N.q_of_nat(nn), N.q_of_nat(N.nat_sub(np, nn))),
    N.q_of_nat(Nat.add(nn, N.nat_sub(np, nn))), N.q_of_nat(np),
    B.Q.eq_sym(N.q_of_nat(Nat.add(nn, N.nat_sub(np, nn))), B.Q.add(N.q_of_nat(nn), N.q_of_nat(N.nat_sub(np, nn))),
      N.q_of_nat_add(nn, N.nat_sub(np, nn))),
    N.q_of_nat_congr(Nat.add(nn, N.nat_sub(np, nn)), np, hadd_n))
  +env = {Con{N.q_of_nat(nn), Con{N.q_of_nat(N.nat_sub(np, nn)), Con{N.q_of_nat(np), Nil{}}}} : R.QEnv()}
  +heq1 = R.Ring.q_eq_ideal(env, R.QV{1}, R.QSub{R.QV{2}, R.QV{0}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}, hadd_q}, Nil{}}, {==})
  B.Q.eq_trans(N.q_of_nat(N.nat_sub(np, nn)), B.Q.sub(N.q_of_nat(np), N.q_of_nat(nn)), B.Q.of_z(z),
    heq1, B.Q.eq_sym(B.Q.of_z(z), B.Q.sub(N.q_of_nat(np), N.q_of_nat(nn)), hdiff))

# Homomorphisms of `B.Q.of_z`
def z_mul_pos_one(+x: B.Z) -> {B.Z.mul_pos(B.P1{}, x) == x : B.Z}:
  match x:
    case B.Z{+xp, +xn}:
      B.Z.mk_cong(B.BNat.mul(xp, B.BP{B.P1{}}), xp, B.BNat.mul(xn, B.BP{B.P1{}}), xn,
        B.BNat.mul_one_r(xp), B.BNat.mul_one_r(xn))

def q_of_z_eq_of_z_eq(+x: B.Z, +y: B.Z, h: B.Z.eq(x, y)) -> B.Q.eq(B.Q.of_z(x), B.Q.of_z(y)):
  B.Z.eq_rw(x, B.Z.mul_pos(B.P1{}, x), y, B.Z.mul_pos(B.P1{}, y),
    Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, x), x, z_mul_pos_one(x)),
    Equal.sym(B.Z, B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(y)), h)

def z_eq_of_q_of_z_eq(+x: B.Z, +y: B.Z, h: B.Q.eq(B.Q.of_z(x), B.Q.of_z(y))) -> B.Z.eq(x, y):
  B.Z.eq_rw(B.Z.mul_pos(B.P1{}, x), x, B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(x), z_mul_pos_one(y), h)

def q_of_z_add(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.add(x, y)), B.Q.add(B.Q.of_z(x), B.Q.of_z(y))):
  +e = Equal.trans(B.Z, B.Z.add(B.Z.mul_pos(B.P1{}, x), B.Z.mul_pos(B.P1{}, y)),
    B.Z.add(x, B.Z.mul_pos(B.P1{}, y)), B.Z.add(x, y),
    Equal.cong(B.Z, B.Z, t => B.Z.add(t, B.Z.mul_pos(B.P1{}, y)), B.Z.mul_pos(B.P1{}, x), x, z_mul_pos_one(x)),
    Equal.cong(B.Z, B.Z, t => B.Z.add(x, t), B.Z.mul_pos(B.P1{}, y), y, z_mul_pos_one(y)))
  %Equal.sym(B.Z, B.Z.add(B.Z.mul_pos(B.P1{}, x), B.Z.mul_pos(B.P1{}, y)), B.Z.add(x, y), e) :
    B.Q.eq(B.Q.of_z(B.Z.add(x, y)), B.Q{_, B.P1{}})
  B.Q.eq_refl(B.Q.of_z(B.Z.add(x, y)))

def q_of_z_neg(+x: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.neg(x)), B.Q.neg(B.Q.of_z(x))):
  B.Q.eq_refl(B.Q.of_z(B.Z.neg(x)))

def q_of_z_sub(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.sub(x, y)), B.Q.sub(B.Q.of_z(x), B.Q.of_z(y))):
  q_of_z_add(x, B.Z.neg(y))

def q_of_z_mul(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.mul(x, y)), B.Q.mul(B.Q.of_z(x), B.Q.of_z(y))):
  B.Q.eq_refl(B.Q.of_z(B.Z.mul(x, y)))

def q_dec_le_complete.go(+a: B.Q, +b: B.Q, bv: Bool, hb: {B.Q.dec_le(a, b) == bv : Bool}, hle: B.Q.le(a, b)) ->
  {B.Q.dec_le(a, b) == True{} : Bool}:
  match bv hb:
    case True{} ht: ht
    case False{} hf:
      B.Empty.elim({B.Q.dec_le(a, b) == True{} : Bool}, B.Q.lt_not_le(b, a, B.Q.lt_of_dec(b, a, hf), hle))

def q_dec_le_complete(+a: B.Q, +b: B.Q, hle: B.Q.le(a, b)) -> {B.Q.dec_le(a, b) == True{} : Bool}:
  q_dec_le_complete.go(a, b, B.Q.dec_le(a, b), {==}, hle)

def q_dec_eq(+a: B.Q, +b: B.Q) -> Bool:
  Bool.and(B.Q.dec_le(a, b), B.Q.dec_le(b, a))

def q_dec_eq_sound(+a: B.Q, +b: B.Q, +h: {q_dec_eq(a, b) == True{} : Bool}) -> B.Q.eq(a, b):
  B.Q.le_antisymm(a, b,
    B.Q.le_of_dec(a, b, B.Bool.and_left(B.Q.dec_le(a, b), B.Q.dec_le(b, a), h)),
    B.Q.le_of_dec(b, a, B.Bool.and_right(B.Q.dec_le(a, b), B.Q.dec_le(b, a), h)))

def q_dec_eq_complete(+a: B.Q, +b: B.Q, +h: B.Q.eq(a, b)) -> {q_dec_eq(a, b) == True{} : Bool}:
  B.Bool.and_intro(B.Q.dec_le(a, b), B.Q.dec_le(b, a),
    q_dec_le_complete(a, b, B.Q.le_of_eq(a, b, h)),
    q_dec_le_complete(b, a, B.Q.le_of_eq(b, a, B.Q.eq_sym(a, b, h))))

def z_dec_eq(+x: B.Z, +y: B.Z) -> Bool:
  q_dec_eq(B.Q.of_z(x), B.Q.of_z(y))

def z_dec_eq_sound(+x: B.Z, +y: B.Z, h: {z_dec_eq(x, y) == True{} : Bool}) -> B.Z.eq(x, y):
  z_eq_of_q_of_z_eq(x, y, q_dec_eq_sound(B.Q.of_z(x), B.Q.of_z(y), h))

def z_dec_eq_complete(+x: B.Z, +y: B.Z, h: B.Z.eq(x, y)) -> {z_dec_eq(x, y) == True{} : Bool}:
  q_dec_eq_complete(B.Q.of_z(x), B.Q.of_z(y), q_of_z_eq_of_z_eq(x, y, h))

# ----------------------------------------------------------------------------
# 1. Hurwitz Integer Quaternions H (24-Cell Lattice in Basis {1, i, j, w})
#    where w = (1 + i + j + k)/2, so 2q = (2k0+k3) + (2k1+k3)i + (2k2+k3)j + k3*k
# ----------------------------------------------------------------------------

type Hurw is Data:
  Hurw{k0: B.Z, k1: B.Z, k2: B.Z, k3: B.Z}

def hurw_k0(q: Hurw) -> B.Z:
  Hurw{k0, _, _, _} = q
  k0

def hurw_k1(q: Hurw) -> B.Z:
  Hurw{_, k1, _, _} = q
  k1

def hurw_k2(q: Hurw) -> B.Z:
  Hurw{_, _, k2, _} = q
  k2

def hurw_k3(q: Hurw) -> B.Z:
  Hurw{_, _, _, k3} = q
  k3

def hurw_zero() -> Hurw: Hurw{B.Z.zero(), B.Z.zero(), B.Z.zero(), B.Z.zero()}
def hurw_one() -> Hurw: Hurw{B.Z.one(), B.Z.zero(), B.Z.zero(), B.Z.zero()}
def hurw_i() -> Hurw: Hurw{B.Z.zero(), B.Z.one(), B.Z.zero(), B.Z.zero()}
def hurw_j() -> Hurw: Hurw{B.Z.zero(), B.Z.zero(), B.Z.one(), B.Z.zero()}
def hurw_k() -> Hurw: Hurw{z_neg_one(), z_neg_one(), z_neg_one(), z_two()}
def hurw_half() -> Hurw: Hurw{B.Z.zero(), B.Z.zero(), B.Z.zero(), B.Z.one()}

def hurw_of_z(z: B.Z) -> Hurw: Hurw{z, B.Z.zero(), B.Z.zero(), B.Z.zero()}
def hurw_of_nat(n: Nat) -> Hurw: hurw_of_z(z_of_nat(n))

def hurw_add(a: Hurw, b: Hurw) -> Hurw:
  Hurw{a0, a1, a2, a3} = a
  Hurw{b0, b1, b2, b3} = b
  Hurw{B.Z.add(a0, b0), B.Z.add(a1, b1), B.Z.add(a2, b2), B.Z.add(a3, b3)}

def hurw_neg(a: Hurw) -> Hurw:
  Hurw{a0, a1, a2, a3} = a
  Hurw{B.Z.neg(a0), B.Z.neg(a1), B.Z.neg(a2), B.Z.neg(a3)}

def hurw_sub(a: Hurw, b: Hurw) -> Hurw:
  hurw_add(a, hurw_neg(b))

def hurw_conj(a: Hurw) -> Hurw:
  Hurw{a0, a1, a2, +a3} = a
  Hurw{B.Z.add(a0, a3), B.Z.neg(a1), B.Z.neg(a2), B.Z.neg(a3)}

def z_double(+x: B.Z) -> B.Z:
  B.Z.add(x, x)

def hurw_mul(+p: Hurw, +q: Hurw) -> Hurw:
  Hurw{+p0, +p1, +p2, +p3} = p
  Hurw{+q0, +q1, +q2, +q3} = q
  +r0 = B.Z.sub(B.Z.sub(B.Z.sub(B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(B.Z.mul(p0, q0), B.Z.mul(p1, q1)), B.Z.mul(p1, q2)), B.Z.mul(p1, q3)), B.Z.mul(p2, q1)), B.Z.mul(p2, q2)), B.Z.mul(p3, q2)), B.Z.mul(p3, q3))
  +r1 = B.Z.sub(B.Z.add(B.Z.add(B.Z.add(B.Z.sub(B.Z.add(B.Z.mul(p0, q1), B.Z.mul(p1, q0)), B.Z.mul(p1, q2)), B.Z.mul(p2, q1)), B.Z.mul(p2, q3)), B.Z.mul(p3, q1)), B.Z.mul(p3, q2))
  +r2 = B.Z.add(B.Z.add(B.Z.add(B.Z.sub(B.Z.sub(B.Z.add(B.Z.mul(p0, q2), B.Z.mul(p2, q0)), B.Z.mul(p1, q2)), B.Z.mul(p1, q3)), B.Z.mul(p2, q1)), B.Z.mul(p2, q3)), B.Z.mul(p3, q1))
  +r3 = B.Z.add(B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(B.Z.add(B.Z.add(B.Z.add(B.Z.mul(p0, q3), B.Z.mul(p3, q0)), z_double(B.Z.mul(p1, q2))), B.Z.mul(p1, q3)), z_double(B.Z.mul(p2, q1))), B.Z.mul(p2, q3)), B.Z.mul(p3, q1)), B.Z.mul(p3, q2)), B.Z.mul(p3, q3))
  Hurw{r0, r1, r2, r3}

def hurw_norm_z(+q: Hurw) -> B.Z:
  Hurw{+k0, +k1, +k2, +k3} = q
  B.Z.add(
    B.Z.add(B.Z.mul(k0, k0), B.Z.mul(k1, k1)),
    B.Z.add(B.Z.add(B.Z.mul(k2, k2), B.Z.mul(k3, k3)),
      B.Z.mul(k3, B.Z.add(k0, B.Z.add(k1, k2)))))

def hurw_norm(+q: Hurw) -> Nat:
  z_to_nat(hurw_norm_z(q))

def hurw_eq(+a: Hurw, +b: Hurw) -> Data:
  B.PAnd<&2, &2, B.Z.eq(hurw_k0(a), hurw_k0(b)),
  B.PAnd<&2, &2, B.Z.eq(hurw_k1(a), hurw_k1(b)),
  B.PAnd<&2, &2, B.Z.eq(hurw_k2(a), hurw_k2(b)),
                 B.Z.eq(hurw_k3(a), hurw_k3(b))>>>

def hurw_eq_bool(+a: Hurw, +b: Hurw) -> Bool:
  Bool.and(z_dec_eq(hurw_k0(a), hurw_k0(b)),
  Bool.and(z_dec_eq(hurw_k1(a), hurw_k1(b)),
  Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)),
           z_dec_eq(hurw_k3(a), hurw_k3(b)))))

def hurw_eq_bool_sound(+a: Hurw, +b: Hurw, +h: {hurw_eq_bool(a, b) == True{} : Bool}) -> hurw_eq(a, b):
  +h0 = B.Bool.and_left(z_dec_eq(hurw_k0(a), hurw_k0(b)),
    Bool.and(z_dec_eq(hurw_k1(a), hurw_k1(b)), Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)))), h)
  +r1 = B.Bool.and_right(z_dec_eq(hurw_k0(a), hurw_k0(b)),
    Bool.and(z_dec_eq(hurw_k1(a), hurw_k1(b)), Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)))), h)
  +h1 = B.Bool.and_left(z_dec_eq(hurw_k1(a), hurw_k1(b)), Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b))), r1)
  +r2 = B.Bool.and_right(z_dec_eq(hurw_k1(a), hurw_k1(b)), Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b))), r1)
  +h2 = B.Bool.and_left(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)), r2)
  +h3 = B.Bool.and_right(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)), r2)
  B.AndIntro{z_dec_eq_sound(hurw_k0(a), hurw_k0(b), h0),
  B.AndIntro{z_dec_eq_sound(hurw_k1(a), hurw_k1(b), h1),
  B.AndIntro{z_dec_eq_sound(hurw_k2(a), hurw_k2(b), h2),
             z_dec_eq_sound(hurw_k3(a), hurw_k3(b), h3)}}}

def hurw_eq_bool_complete(+a: Hurw, +b: Hurw, h: hurw_eq(a, b)) -> {hurw_eq_bool(a, b) == True{} : Bool}:
  match h:
    case B.AndIntro{e0, B.AndIntro{e1, B.AndIntro{e2, e3}}}:
      B.Bool.and_intro(z_dec_eq(hurw_k0(a), hurw_k0(b)),
        Bool.and(z_dec_eq(hurw_k1(a), hurw_k1(b)), Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)))),
        z_dec_eq_complete(hurw_k0(a), hurw_k0(b), e0),
        B.Bool.and_intro(z_dec_eq(hurw_k1(a), hurw_k1(b)),
          Bool.and(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b))),
          z_dec_eq_complete(hurw_k1(a), hurw_k1(b), e1),
          B.Bool.and_intro(z_dec_eq(hurw_k2(a), hurw_k2(b)), z_dec_eq(hurw_k3(a), hurw_k3(b)),
            z_dec_eq_complete(hurw_k2(a), hurw_k2(b), e2),
            z_dec_eq_complete(hurw_k3(a), hurw_k3(b), e3))))

# Exact Embedding into Rational Quaternions `B.HQ`
def hexpr_hurw(+e0: R.QExpr, +e1: R.QExpr, +e2: R.QExpr, +e3: R.QExpr) -> R.HExpr:
  +h3 = R.QExpr.mul(R.QExpr.c(B.Q.half()), e3)
  R.HExpr{R.QExpr.add(e0, h3), R.QExpr.add(e1, h3), R.QExpr.add(e2, h3), h3}

def hurw_to_hq(+q: Hurw) -> B.HQ:
  Hurw{k0, k1, k2, +k3} = q
  +h3 = B.Q.mul(B.Q.half(), B.Q.of_z(k3))
  B.HQ{B.Q.add(B.Q.of_z(k0), h3), B.Q.add(B.Q.of_z(k1), h3), B.Q.add(B.Q.of_z(k2), h3), h3}

def hurw_eq_to_hq(+a: Hurw, +b: Hurw, h: hurw_eq(a, b)) -> B.HQ.eq(hurw_to_hq(a), hurw_to_hq(b)):
  match a b h:
    case Hurw{+a0, +a1, +a2, +a3} Hurw{+b0, +b1, +b2, +b3} B.AndIntro{e0, B.AndIntro{e1, B.AndIntro{e2, e3}}}:
      +q0 = q_of_z_eq_of_z_eq(a0, b0, e0)
      +q1 = q_of_z_eq_of_z_eq(a1, b1, e1)
      +q2 = q_of_z_eq_of_z_eq(a2, b2, e2)
      +q3 = q_of_z_eq_of_z_eq(a3, b3, e3)
      +qh = B.Q.mul_congr_r(B.Q.half(), B.Q.of_z(a3), B.Q.of_z(b3), q3)
      B.AndIntro{B.Q.add_congr(B.Q.of_z(a0), B.Q.of_z(b0), B.Q.mul(B.Q.half(), B.Q.of_z(a3)), B.Q.mul(B.Q.half(), B.Q.of_z(b3)), q0, qh),
      B.AndIntro{B.Q.add_congr(B.Q.of_z(a1), B.Q.of_z(b1), B.Q.mul(B.Q.half(), B.Q.of_z(a3)), B.Q.mul(B.Q.half(), B.Q.of_z(b3)), q1, qh),
      B.AndIntro{B.Q.add_congr(B.Q.of_z(a2), B.Q.of_z(b2), B.Q.mul(B.Q.half(), B.Q.of_z(a3)), B.Q.mul(B.Q.half(), B.Q.of_z(b3)), q2, qh),
                 qh}}}

def hq_eq_to_hurw(+a: Hurw, +b: Hurw, h: B.HQ.eq(hurw_to_hq(a), hurw_to_hq(b))) -> hurw_eq(a, b):
  match a b h:
    case Hurw{+a0, +a1, +a2, +a3} Hurw{+b0, +b1, +b2, +b3} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, +hz}}}:
      +env = {Con{B.Q.of_z(a0), Con{B.Q.of_z(a1), Con{B.Q.of_z(a2), Con{B.Q.of_z(a3),
              Con{B.Q.of_z(b0), Con{B.Q.of_z(b1), Con{B.Q.of_z(b2), Con{B.Q.of_z(b3), Nil{}}}}}}}}} : R.QEnv()}
      +ez = {R.EqHyp{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}, R.QMul{R.QC{B.Q.half()}, R.QV{7}}, hz} : R.EqHyp<env>}
      +ew = {R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}}, R.QAdd{R.QV{4}, R.QMul{R.QC{B.Q.half()}, R.QV{7}}}, hw} : R.EqHyp<env>}
      +ex = {R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}}, R.QAdd{R.QV{5}, R.QMul{R.QC{B.Q.half()}, R.QV{7}}}, hx} : R.EqHyp<env>}
      +ey = {R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QV{2}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}}, R.QAdd{R.QV{6}, R.QMul{R.QC{B.Q.half()}, R.QV{7}}}, hy} : R.EqHyp<env>}
      +ez_neg = {R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QMul{R.QC{B.Q.half()}, R.QV{3}}, R.QMul{R.QC{B.Q.half()}, R.QV{7}}, hz} : R.EqHyp<env>}
      +q3 = R.Ring.q_eq_ideal(env, R.QV{3}, R.QV{7}, Con{ez, Nil{}}, {==})
      +q0 = R.Ring.q_eq_ideal(env, R.QV{0}, R.QV{4}, Con{ew, Con{ez_neg, Nil{}}}, {==})
      +q1 = R.Ring.q_eq_ideal(env, R.QV{1}, R.QV{5}, Con{ex, Con{ez_neg, Nil{}}}, {==})
      +q2 = R.Ring.q_eq_ideal(env, R.QV{2}, R.QV{6}, Con{ey, Con{ez_neg, Nil{}}}, {==})
      B.AndIntro{z_eq_of_q_of_z_eq(a0, b0, q0),
      B.AndIntro{z_eq_of_q_of_z_eq(a1, b1, q1),
      B.AndIntro{z_eq_of_q_of_z_eq(a2, b2, q2),
                 z_eq_of_q_of_z_eq(a3, b3, q3)}}}

def hurw_eq_refl(+a: Hurw) -> hurw_eq(a, a):
  hq_eq_to_hurw(a, a, B.HQ.eq_refl(hurw_to_hq(a)))

def hurw_eq_sym(+a: Hurw, +b: Hurw, h: hurw_eq(a, b)) -> hurw_eq(b, a):
  hq_eq_to_hurw(b, a, B.HQ.eq_sym(hurw_to_hq(a), hurw_to_hq(b), hurw_eq_to_hq(a, b, h)))

def hurw_eq_trans(+a: Hurw, +b: Hurw, +c: Hurw, h1: hurw_eq(a, b), h2: hurw_eq(b, c)) -> hurw_eq(a, c):
  hq_eq_to_hurw(a, c, B.HQ.eq_trans(hurw_to_hq(a), hurw_to_hq(b), hurw_to_hq(c),
    hurw_eq_to_hq(a, b, h1), hurw_eq_to_hq(b, c, h2)))

# Homomorphisms `hurw_to_hq` for `add`, `neg`, `sub`, `conj`, `mul`, `norm_z`
def hurw_to_hq_add(+a: Hurw, +b: Hurw) -> B.HQ.eq(hurw_to_hq(hurw_add(a, b)), B.HQ.add(hurw_to_hq(a), hurw_to_hq(b))):
  match a b:
    case Hurw{+a0, +a1, +a2, +a3} Hurw{+b0, +b1, +b2, +b3}:
      +env = {Con{B.Q.of_z(a0), Con{B.Q.of_z(a1), Con{B.Q.of_z(a2), Con{B.Q.of_z(a3),
              Con{B.Q.of_z(b0), Con{B.Q.of_z(b1), Con{B.Q.of_z(b2), Con{B.Q.of_z(b3),
              Con{B.Q.of_z(B.Z.add(a0, b0)), Con{B.Q.of_z(B.Z.add(a1, b1)),
              Con{B.Q.of_z(B.Z.add(a2, b2)), Con{B.Q.of_z(B.Z.add(a3, b3)), Nil{}}}}}}}}}}}}} : R.QEnv()}
      +e0 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{8}, R.QAdd{R.QV{0}, R.QV{4}}, q_of_z_add(a0, b0)} : R.EqHyp<env>}
      +e1 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{9}, R.QAdd{R.QV{1}, R.QV{5}}, q_of_z_add(a1, b1)} : R.EqHyp<env>}
      +e2 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{10}, R.QAdd{R.QV{2}, R.QV{6}}, q_of_z_add(a2, b2)} : R.EqHyp<env>}
      +e3 = {R.EqHyp{R.QC{B.Q.half()}, R.QV{11}, R.QAdd{R.QV{3}, R.QV{7}}, q_of_z_add(a3, b3)} : R.EqHyp<env>}
      +ea = hexpr_hurw(R.QExpr.v(8), R.QExpr.v(9), R.QExpr.v(10), R.QExpr.v(11))
      +eb = R.HExpr.add(hexpr_hurw(R.QExpr.v(0), R.QExpr.v(1), R.QExpr.v(2), R.QExpr.v(3)),
                        hexpr_hurw(R.QExpr.v(4), R.QExpr.v(5), R.QExpr.v(6), R.QExpr.v(7)))
      R.Ring.h_eq(env, ea, eb, Con{e0, Con{e3, Nil{}}}, Con{e1, Con{e3, Nil{}}}, Con{e2, Con{e3, Nil{}}}, Con{e3, Nil{}}, {==}, {==}, {==}, {==})

def hurw_to_hq_neg(+a: Hurw) -> B.HQ.eq(hurw_to_hq(hurw_neg(a)), B.HQ.neg(hurw_to_hq(a))):
  match a:
    case Hurw{+a0, +a1, +a2, +a3}:
      +env = {Con{B.Q.of_z(a0), Con{B.Q.of_z(a1), Con{B.Q.of_z(a2), Con{B.Q.of_z(a3), Nil{}}}}} : R.QEnv()}
      +ea = hexpr_hurw(R.QExpr.neg(R.QExpr.v(0)), R.QExpr.neg(R.QExpr.v(1)), R.QExpr.neg(R.QExpr.v(2)), R.QExpr.neg(R.QExpr.v(3)))
      +eb = R.HExpr.neg(hexpr_hurw(R.QExpr.v(0), R.QExpr.v(1), R.QExpr.v(2), R.QExpr.v(3)))
      R.Ring.h_eq(env, ea, eb, Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_add_congr(+a1: B.HQ, +a2: B.HQ, +b1: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a1, a2), hb: B.HQ.eq(b1, b2)) ->
  B.HQ.eq(B.HQ.add(a1, b1), B.HQ.add(a2, b2)):
  match a1 a2 b1 b2 ha hb:
    case B.HQ{+aw1, +ax1, +ay1, +az1} B.HQ{+aw2, +ax2, +ay2, +az2} B.HQ{+bw1, +bx1, +by1, +bz1} B.HQ{+bw2, +bx2, +by2, +bz2}
         B.AndIntro{haw, B.AndIntro{hax, B.AndIntro{hay, haz}}} B.AndIntro{hbw, B.AndIntro{hbx, B.AndIntro{hby, hbz}}}:
      B.AndIntro{B.Q.add_congr(aw1, aw2, bw1, bw2, haw, hbw),
      B.AndIntro{B.Q.add_congr(ax1, ax2, bx1, bx2, hax, hbx),
      B.AndIntro{B.Q.add_congr(ay1, ay2, by1, by2, hay, hby),
                 B.Q.add_congr(az1, az2, bz1, bz2, haz, hbz)}}}

def hq_conj_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.HQ.eq(B.HQ.conj(a), B.HQ.conj(b)):
  match a b h:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}:
      B.AndIntro{hw, B.AndIntro{B.Q.neg_congr(ax, bx, hx), B.AndIntro{B.Q.neg_congr(ay, by, hy), B.Q.neg_congr(az, bz, hz)}}}

def hq_add_neg_eq_sub(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.add(a, B.HQ.neg(b)), B.HQ.sub(a, b)):
  match a b:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz}:
      B.HQ.eq_refl(B.HQ.sub(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}))

def hurw_to_hq_sub(+a: Hurw, +b: Hurw) -> B.HQ.eq(hurw_to_hq(hurw_sub(a, b)), B.HQ.sub(hurw_to_hq(a), hurw_to_hq(b))):
  B.HQ.eq_trans(hurw_to_hq(hurw_sub(a, b)), B.HQ.add(hurw_to_hq(a), hurw_to_hq(hurw_neg(b))), B.HQ.sub(hurw_to_hq(a), hurw_to_hq(b)),
    hurw_to_hq_add(a, hurw_neg(b)),
    B.HQ.eq_trans(B.HQ.add(hurw_to_hq(a), hurw_to_hq(hurw_neg(b))), B.HQ.add(hurw_to_hq(a), B.HQ.neg(hurw_to_hq(b))), B.HQ.sub(hurw_to_hq(a), hurw_to_hq(b)),
      hq_add_congr(hurw_to_hq(a), hurw_to_hq(a), hurw_to_hq(hurw_neg(b)), B.HQ.neg(hurw_to_hq(b)), B.HQ.eq_refl(hurw_to_hq(a)), hurw_to_hq_neg(b)),
      hq_add_neg_eq_sub(hurw_to_hq(a), hurw_to_hq(b))))

def hurw_to_hq_conj(+a: Hurw) -> B.HQ.eq(hurw_to_hq(hurw_conj(a)), B.HQ.conj(hurw_to_hq(a))):
  match a:
    case Hurw{+a0, +a1, +a2, +a3}:
      +env = {Con{B.Q.of_z(a0), Con{B.Q.of_z(a1), Con{B.Q.of_z(a2), Con{B.Q.of_z(a3),
              Con{B.Q.of_z(B.Z.add(a0, a3)), Nil{}}}}}} : R.QEnv()}
      +e03 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QAdd{R.QV{0}, R.QV{3}}, q_of_z_add(a0, a3)} : R.EqHyp<env>}
      +ea = hexpr_hurw(R.QExpr.v(4), R.QExpr.neg(R.QExpr.v(1)), R.QExpr.neg(R.QExpr.v(2)), R.QExpr.neg(R.QExpr.v(3)))
      +eb = R.HExpr.conj(hexpr_hurw(R.QExpr.v(0), R.QExpr.v(1), R.QExpr.v(2), R.QExpr.v(3)))
      R.Ring.h_eq(env, ea, eb, Con{e03, Nil{}}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

# Modular Z -> Q arithmetic lift helpers (keeps polynomial goals compact and instant!)
def q_of_z_add_r(+x: B.Z, +y: B.Z, +qx: B.Q, +qy: B.Q,
  hx: B.Q.eq(B.Q.of_z(x), qx), hy: B.Q.eq(B.Q.of_z(y), qy)) -> B.Q.eq(B.Q.of_z(B.Z.add(x, y)), B.Q.add(qx, qy)):
  B.Q.eq_trans(B.Q.of_z(B.Z.add(x, y)), B.Q.add(B.Q.of_z(x), B.Q.of_z(y)), B.Q.add(qx, qy),
    q_of_z_add(x, y), B.Q.add_congr(B.Q.of_z(x), qx, B.Q.of_z(y), qy, hx, hy))

def q_of_z_sub_r(+x: B.Z, +y: B.Z, +qx: B.Q, +qy: B.Q,
  hx: B.Q.eq(B.Q.of_z(x), qx), hy: B.Q.eq(B.Q.of_z(y), qy)) -> B.Q.eq(B.Q.of_z(B.Z.sub(x, y)), B.Q.sub(qx, qy)):
  B.Q.eq_trans(B.Q.of_z(B.Z.sub(x, y)), B.Q.sub(B.Q.of_z(x), B.Q.of_z(y)), B.Q.sub(qx, qy),
    q_of_z_sub(x, y), B.Q.sub_congr(B.Q.of_z(x), qx, B.Q.of_z(y), qy, hx, hy))

def q_of_z_double(+x: B.Z) -> B.Q.eq(B.Q.of_z(z_double(x)), B.Q.add(B.Q.of_z(x), B.Q.of_z(x))):
  q_of_z_add(x, x)

def hurw_to_hq_mul(+p: Hurw, +q: Hurw) -> B.HQ.eq(hurw_to_hq(hurw_mul(p, q)), B.HQ.mul(hurw_to_hq(p), hurw_to_hq(q))):
  match p q:
    case Hurw{+p0, +p1, +p2, +p3} Hurw{+q0, +q1, +q2, +q3}:
      +qp0 = B.Q.of_z(p0)
      +qp1 = B.Q.of_z(p1)
      +qp2 = B.Q.of_z(p2)
      +qp3 = B.Q.of_z(p3)
      +qq0 = B.Q.of_z(q0)
      +qq1 = B.Q.of_z(q1)
      +qq2 = B.Q.of_z(q2)
      +qq3 = B.Q.of_z(q3)
      +m00 = B.Z.mul(p0, q0)
      +m11 = B.Z.mul(p1, q1)
      +m12 = B.Z.mul(p1, q2)
      +m13 = B.Z.mul(p1, q3)
      +m21 = B.Z.mul(p2, q1)
      +m22 = B.Z.mul(p2, q2)
      +m32 = B.Z.mul(p3, q2)
      +m33 = B.Z.mul(p3, q3)
      +m01 = B.Z.mul(p0, q1)
      +m10 = B.Z.mul(p1, q0)
      +m23 = B.Z.mul(p2, q3)
      +m31 = B.Z.mul(p3, q1)
      +m02 = B.Z.mul(p0, q2)
      +m20 = B.Z.mul(p2, q0)
      +m03 = B.Z.mul(p0, q3)
      +m30 = B.Z.mul(p3, q0)
      +e_r0 = q_of_z_sub_r(
        B.Z.sub(B.Z.sub(B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(m00, m11), m12), m13), m21), m22), m32), m33,
        B.Q.sub(B.Q.sub(B.Q.add(B.Q.sub(B.Q.sub(B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)), B.Q.mul(qp2, qq1)), B.Q.mul(qp2, qq2)), B.Q.mul(qp3, qq2)),
        B.Q.mul(qp3, qq3),
        q_of_z_sub_r(
          B.Z.sub(B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(m00, m11), m12), m13), m21), m22), m32,
          B.Q.sub(B.Q.add(B.Q.sub(B.Q.sub(B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)), B.Q.mul(qp2, qq1)), B.Q.mul(qp2, qq2)),
          B.Q.mul(qp3, qq2),
          q_of_z_sub_r(
            B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(m00, m11), m12), m13), m21), m22,
            B.Q.add(B.Q.sub(B.Q.sub(B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)), B.Q.mul(qp2, qq1)),
            B.Q.mul(qp2, qq2),
            q_of_z_add_r(
              B.Z.sub(B.Z.sub(B.Z.sub(m00, m11), m12), m13), m21,
              B.Q.sub(B.Q.sub(B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)),
              B.Q.mul(qp2, qq1),
              q_of_z_sub_r(
                B.Z.sub(B.Z.sub(m00, m11), m12), m13,
                B.Q.sub(B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)), B.Q.mul(qp1, qq2)),
                B.Q.mul(qp1, qq3),
                q_of_z_sub_r(
                  B.Z.sub(m00, m11), m12,
                  B.Q.sub(B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1)),
                  B.Q.mul(qp1, qq2),
                  q_of_z_sub_r(m00, m11, B.Q.mul(qp0, qq0), B.Q.mul(qp1, qq1), q_of_z_mul(p0, q0), q_of_z_mul(p1, q1)),
                  q_of_z_mul(p1, q2)),
                q_of_z_mul(p1, q3)),
              q_of_z_mul(p2, q1)),
            q_of_z_mul(p2, q2)),
          q_of_z_mul(p3, q2)),
        q_of_z_mul(p3, q3))
      +e_r1 = q_of_z_sub_r(
        B.Z.add(B.Z.add(B.Z.add(B.Z.sub(B.Z.add(m01, m10), m12), m21), m23), m31), m32,
        B.Q.add(B.Q.add(B.Q.add(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp2, qq1)), B.Q.mul(qp2, qq3)), B.Q.mul(qp3, qq1)),
        B.Q.mul(qp3, qq2),
        q_of_z_add_r(
          B.Z.add(B.Z.add(B.Z.sub(B.Z.add(m01, m10), m12), m21), m23), m31,
          B.Q.add(B.Q.add(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp2, qq1)), B.Q.mul(qp2, qq3)),
          B.Q.mul(qp3, qq1),
          q_of_z_add_r(
            B.Z.add(B.Z.sub(B.Z.add(m01, m10), m12), m21), m23,
            B.Q.add(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp2, qq1)),
            B.Q.mul(qp2, qq3),
            q_of_z_add_r(
              B.Z.sub(B.Z.add(m01, m10), m12), m21,
              B.Q.sub(B.Q.add(B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0)), B.Q.mul(qp1, qq2)),
              B.Q.mul(qp2, qq1),
              q_of_z_sub_r(
                B.Z.add(m01, m10), m12,
                B.Q.add(B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0)),
                B.Q.mul(qp1, qq2),
                q_of_z_add_r(m01, m10, B.Q.mul(qp0, qq1), B.Q.mul(qp1, qq0), q_of_z_mul(p0, q1), q_of_z_mul(p1, q0)),
                q_of_z_mul(p1, q2)),
              q_of_z_mul(p2, q1)),
            q_of_z_mul(p2, q3)),
          q_of_z_mul(p3, q1)),
        q_of_z_mul(p3, q2))
      +e_r2 = q_of_z_add_r(
        B.Z.add(B.Z.add(B.Z.sub(B.Z.sub(B.Z.add(m02, m20), m12), m13), m21), m23), m31,
        B.Q.add(B.Q.add(B.Q.sub(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)), B.Q.mul(qp2, qq1)), B.Q.mul(qp2, qq3)),
        B.Q.mul(qp3, qq1),
        q_of_z_add_r(
          B.Z.add(B.Z.sub(B.Z.sub(B.Z.add(m02, m20), m12), m13), m21), m23,
          B.Q.add(B.Q.sub(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)), B.Q.mul(qp2, qq1)),
          B.Q.mul(qp2, qq3),
          q_of_z_add_r(
            B.Z.sub(B.Z.sub(B.Z.add(m02, m20), m12), m13), m21,
            B.Q.sub(B.Q.sub(B.Q.add(B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0)), B.Q.mul(qp1, qq2)), B.Q.mul(qp1, qq3)),
            B.Q.mul(qp2, qq1),
            q_of_z_sub_r(
              B.Z.sub(B.Z.add(m02, m20), m12), m13,
              B.Q.sub(B.Q.add(B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0)), B.Q.mul(qp1, qq2)),
              B.Q.mul(qp1, qq3),
              q_of_z_sub_r(
                B.Z.add(m02, m20), m12,
                B.Q.add(B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0)),
                B.Q.mul(qp1, qq2),
                q_of_z_add_r(m02, m20, B.Q.mul(qp0, qq2), B.Q.mul(qp2, qq0), q_of_z_mul(p0, q2), q_of_z_mul(p2, q0)),
                q_of_z_mul(p1, q2)),
              q_of_z_mul(p1, q3)),
            q_of_z_mul(p2, q1)),
          q_of_z_mul(p2, q3)),
        q_of_z_mul(p3, q1))
      +e_r3 = q_of_z_add_r(
        B.Z.add(B.Z.sub(B.Z.sub(B.Z.sub(B.Z.add(B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13), z_double(m21)), m23), m31), m32), m33,
        B.Q.add(B.Q.sub(B.Q.sub(B.Q.sub(B.Q.add(B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))), B.Q.mul(qp1, qq3)), B.Q.add(B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1))), B.Q.mul(qp2, qq3)), B.Q.mul(qp3, qq1)), B.Q.mul(qp3, qq2)),
        B.Q.mul(qp3, qq3),
        q_of_z_add_r(
          B.Z.sub(B.Z.sub(B.Z.sub(B.Z.add(B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13), z_double(m21)), m23), m31), m32,
          B.Q.sub(B.Q.sub(B.Q.sub(B.Q.add(B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))), B.Q.mul(qp1, qq3)), B.Q.add(B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1))), B.Q.mul(qp2, qq3)), B.Q.mul(qp3, qq1)),
          B.Q.mul(qp3, qq2),
          q_of_z_sub_r(
            B.Z.sub(B.Z.sub(B.Z.add(B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13), z_double(m21)), m23), m31,
            B.Q.sub(B.Q.sub(B.Q.add(B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))), B.Q.mul(qp1, qq3)), B.Q.add(B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1))), B.Q.mul(qp2, qq3)),
            B.Q.mul(qp3, qq1),
            q_of_z_sub_r(
              B.Z.sub(B.Z.add(B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13), z_double(m21)), m23,
              B.Q.sub(B.Q.add(B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))), B.Q.mul(qp1, qq3)), B.Q.add(B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1))),
              B.Q.mul(qp2, qq3),
              q_of_z_sub_r(
                B.Z.add(B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13), z_double(m21),
                B.Q.add(B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))), B.Q.mul(qp1, qq3)),
                B.Q.add(B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1)),
                q_of_z_add_r(
                  B.Z.add(B.Z.add(m03, m30), z_double(m12)), m13,
                  B.Q.add(B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)), B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2))),
                  B.Q.mul(qp1, qq3),
                  q_of_z_add_r(
                    B.Z.add(m03, m30), z_double(m12),
                    B.Q.add(B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0)),
                    B.Q.add(B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2)),
                    q_of_z_add_r(m03, m30, B.Q.mul(qp0, qq3), B.Q.mul(qp3, qq0), q_of_z_mul(p0, q3), q_of_z_mul(p3, q0)),
                    q_of_z_add_r(m12, m12, B.Q.mul(qp1, qq2), B.Q.mul(qp1, qq2), q_of_z_mul(p1, q2), q_of_z_mul(p1, q2))),
                  q_of_z_mul(p1, q3)),
                q_of_z_add_r(m21, m21, B.Q.mul(qp2, qq1), B.Q.mul(qp2, qq1), q_of_z_mul(p2, q1), q_of_z_mul(p2, q1))),
              q_of_z_mul(p2, q3)),
            q_of_z_mul(p3, q1)),
          q_of_z_mul(p3, q2)),
        q_of_z_mul(p3, q3))
      +env = {Con{qp0, Con{qp1, Con{qp2, Con{qp3,
              Con{qq0, Con{qq1, Con{qq2, Con{qq3, Nil{}}}}}}}}} : R.QEnv()}
      +ep0 = R.QExpr.v(0)
      +ep1 = R.QExpr.v(1)
      +ep2 = R.QExpr.v(2)
      +ep3 = R.QExpr.v(3)
      +eq0 = R.QExpr.v(4)
      +eq1 = R.QExpr.v(5)
      +eq2 = R.QExpr.v(6)
      +eq3 = R.QExpr.v(7)
      +er0 = R.QExpr.sub(R.QExpr.sub(R.QExpr.sub(R.QExpr.add(R.QExpr.sub(R.QExpr.sub(R.QExpr.sub(R.QExpr.mul(ep0, eq0), R.QExpr.mul(ep1, eq1)), R.QExpr.mul(ep1, eq2)), R.QExpr.mul(ep1, eq3)), R.QExpr.mul(ep2, eq1)), R.QExpr.mul(ep2, eq2)), R.QExpr.mul(ep3, eq2)), R.QExpr.mul(ep3, eq3))
      +er1 = R.QExpr.sub(R.QExpr.add(R.QExpr.add(R.QExpr.add(R.QExpr.sub(R.QExpr.add(R.QExpr.mul(ep0, eq1), R.QExpr.mul(ep1, eq0)), R.QExpr.mul(ep1, eq2)), R.QExpr.mul(ep2, eq1)), R.QExpr.mul(ep2, eq3)), R.QExpr.mul(ep3, eq1)), R.QExpr.mul(ep3, eq2))
      +er2 = R.QExpr.add(R.QExpr.add(R.QExpr.add(R.QExpr.sub(R.QExpr.sub(R.QExpr.add(R.QExpr.mul(ep0, eq2), R.QExpr.mul(ep2, eq0)), R.QExpr.mul(ep1, eq2)), R.QExpr.mul(ep1, eq3)), R.QExpr.mul(ep2, eq1)), R.QExpr.mul(ep2, eq3)), R.QExpr.mul(ep3, eq1))
      +er3 = R.QExpr.add(R.QExpr.add(R.QExpr.sub(R.QExpr.sub(R.QExpr.sub(R.QExpr.add(R.QExpr.add(R.QExpr.add(R.QExpr.mul(ep0, eq3), R.QExpr.mul(ep3, eq0)), R.QExpr.add(R.QExpr.mul(ep1, eq2), R.QExpr.mul(ep1, eq2))), R.QExpr.mul(ep1, eq3)), R.QExpr.add(R.QExpr.mul(ep2, eq1), R.QExpr.mul(ep2, eq1))), R.QExpr.mul(ep2, eq3)), R.QExpr.mul(ep3, eq1)), R.QExpr.mul(ep3, eq2)), R.QExpr.mul(ep3, eq3))
      +elhs = hexpr_hurw(er0, er1, er2, er3)
      +erhs = R.HExpr.mul(hexpr_hurw(ep0, ep1, ep2, ep3), hexpr_hurw(eq0, eq1, eq2, eq3))
      +hpoly = R.Ring.h_eq(env, elhs, erhs, Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})
      +eh3 = B.Q.mul_congr_r(B.Q.half(), B.Q.of_z(hurw_k3(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3}))), R.evalQ(env, er3), e_r3)
      +hstep = {B.AndIntro{
        B.Q.add_congr(B.Q.of_z(hurw_k0(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3}))), R.evalQ(env, er0),
          B.Q.mul(B.Q.half(), B.Q.of_z(hurw_k3(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3})))), B.Q.mul(B.Q.half(), R.evalQ(env, er3)), e_r0, eh3),
      B.AndIntro{
        B.Q.add_congr(B.Q.of_z(hurw_k1(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3}))), R.evalQ(env, er1),
          B.Q.mul(B.Q.half(), B.Q.of_z(hurw_k3(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3})))), B.Q.mul(B.Q.half(), R.evalQ(env, er3)), e_r1, eh3),
      B.AndIntro{
        B.Q.add_congr(B.Q.of_z(hurw_k2(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3}))), R.evalQ(env, er2),
          B.Q.mul(B.Q.half(), B.Q.of_z(hurw_k3(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3})))), B.Q.mul(B.Q.half(), R.evalQ(env, er3)), e_r2, eh3),
        eh3}}} : B.HQ.eq(hurw_to_hq(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3})), R.evalH(env, elhs))}
      B.HQ.eq_trans(hurw_to_hq(hurw_mul(Hurw{p0, p1, p2, p3}, Hurw{q0, q1, q2, q3})), R.evalH(env, elhs), B.HQ.mul(hurw_to_hq(Hurw{p0, p1, p2, p3}), hurw_to_hq(Hurw{q0, q1, q2, q3})),
        hstep, hpoly)

def hurw_norm_z_eq_hq(+q: Hurw) -> B.Q.eq(B.Q.of_z(hurw_norm_z(q)), B.HQ.norm_sq(hurw_to_hq(q))):
  match q:
    case Hurw{+k0, +k1, +k2, +k3}:
      +qk0 = B.Q.of_z(k0)
      +qk1 = B.Q.of_z(k1)
      +qk2 = B.Q.of_z(k2)
      +qk3 = B.Q.of_z(k3)
      +e12 = q_of_z_add(k1, k2)
      +e012 = q_of_z_add_r(k0, B.Z.add(k1, k2), qk0, B.Q.add(qk1, qk2), B.Q.eq_refl(qk0), e12)
      +e3s = B.Q.eq_trans(B.Q.of_z(B.Z.mul(k3, B.Z.add(k0, B.Z.add(k1, k2)))),
        B.Q.mul(qk3, B.Q.of_z(B.Z.add(k0, B.Z.add(k1, k2)))),
        B.Q.mul(qk3, B.Q.add(qk0, B.Q.add(qk1, qk2))),
        q_of_z_mul(k3, B.Z.add(k0, B.Z.add(k1, k2))),
        B.Q.mul_congr_r(qk3, B.Q.of_z(B.Z.add(k0, B.Z.add(k1, k2))), B.Q.add(qk0, B.Q.add(qk1, qk2)), e012))
      +e_nz = q_of_z_add_r(
        B.Z.add(B.Z.mul(k0, k0), B.Z.mul(k1, k1)),
        B.Z.add(B.Z.add(B.Z.mul(k2, k2), B.Z.mul(k3, k3)), B.Z.mul(k3, B.Z.add(k0, B.Z.add(k1, k2)))),
        B.Q.add(B.Q.mul(qk0, qk0), B.Q.mul(qk1, qk1)),
        B.Q.add(B.Q.add(B.Q.mul(qk2, qk2), B.Q.mul(qk3, qk3)), B.Q.mul(qk3, B.Q.add(qk0, B.Q.add(qk1, qk2)))),
        q_of_z_add_r(B.Z.mul(k0, k0), B.Z.mul(k1, k1), B.Q.mul(qk0, qk0), B.Q.mul(qk1, qk1), q_of_z_mul(k0, k0), q_of_z_mul(k1, k1)),
        q_of_z_add_r(B.Z.add(B.Z.mul(k2, k2), B.Z.mul(k3, k3)), B.Z.mul(k3, B.Z.add(k0, B.Z.add(k1, k2))),
          B.Q.add(B.Q.mul(qk2, qk2), B.Q.mul(qk3, qk3)), B.Q.mul(qk3, B.Q.add(qk0, B.Q.add(qk1, qk2))),
          q_of_z_add_r(B.Z.mul(k2, k2), B.Z.mul(k3, k3), B.Q.mul(qk2, qk2), B.Q.mul(qk3, qk3), q_of_z_mul(k2, k2), q_of_z_mul(k3, k3)),
          e3s))
      +env = {Con{qk0, Con{qk1, Con{qk2, Con{qk3, Nil{}}}}} : R.QEnv()}
      +elhs = R.QExpr.add(
        R.QExpr.add(R.QExpr.mul(R.QExpr.v(0), R.QExpr.v(0)), R.QExpr.mul(R.QExpr.v(1), R.QExpr.v(1))),
        R.QExpr.add(R.QExpr.add(R.QExpr.mul(R.QExpr.v(2), R.QExpr.v(2)), R.QExpr.mul(R.QExpr.v(3), R.QExpr.v(3))),
          R.QExpr.mul(R.QExpr.v(3), R.QExpr.add(R.QExpr.v(0), R.QExpr.add(R.QExpr.v(1), R.QExpr.v(2))))))
      +erhs = R.HExpr.norm_sq(hexpr_hurw(R.QExpr.v(0), R.QExpr.v(1), R.QExpr.v(2), R.QExpr.v(3)))
      B.Q.eq_trans(B.Q.of_z(hurw_norm_z(Hurw{k0, k1, k2, k3})), R.evalQ(env, elhs), B.HQ.norm_sq(hurw_to_hq(Hurw{k0, k1, k2, k3})),
        e_nz, R.Ring.q_eq(env, elhs, erhs, {==}))

def hq_norm_sq_nonneg(+h: B.HQ) -> B.Q.nonneg(B.HQ.norm_sq(h)):
  match h:
    case B.HQ{+w, +x, +y, +z}:
      B.Q.add_nonneg(B.Q.add(B.Q.sq(w), B.Q.sq(x)), B.Q.add(B.Q.sq(y), B.Q.sq(z)),
        B.Q.add_nonneg(B.Q.sq(w), B.Q.sq(x), B.Q.sq_nonneg(w), B.Q.sq_nonneg(x)),
        B.Q.add_nonneg(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z)))

def hurw_norm_q(+q: Hurw) -> B.Q.eq(N.q_of_nat(hurw_norm(q)), B.HQ.norm_sq(hurw_to_hq(q))):
  +hzeq = hurw_norm_z_eq_hq(q)
  +hnn = B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.HQ.norm_sq(hurw_to_hq(q)), B.Q.of_z(hurw_norm_z(q)),
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.of_z(hurw_norm_z(q)), B.HQ.norm_sq(hurw_to_hq(q)), hzeq),
    hq_norm_sq_nonneg(hurw_to_hq(q)))
  B.Q.eq_trans(N.q_of_nat(hurw_norm(q)), B.Q.of_z(hurw_norm_z(q)), B.HQ.norm_sq(hurw_to_hq(q)),
    q_of_nat_z_to_nat(hurw_norm_z(q), hnn), hzeq)

# Core Algebraic & Norm Theorems on Hurwitz Quaternions H

def hq_norm_sq_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.Q.eq(B.HQ.norm_sq(a), B.HQ.norm_sq(b)):
  match a b h:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.AndIntro{+hw, B.AndIntro{+hx, B.AndIntro{+hy, +hz}}}:
      B.Q.add_congr(
        B.Q.add(B.Q.sq(aw), B.Q.sq(ax)), B.Q.add(B.Q.sq(bw), B.Q.sq(bx)),
        B.Q.add(B.Q.sq(ay), B.Q.sq(az)), B.Q.add(B.Q.sq(by), B.Q.sq(bz)),
        B.Q.add_congr(B.Q.sq(aw), B.Q.sq(bw), B.Q.sq(ax), B.Q.sq(bx), B.Q.mul_congr(aw, bw, aw, bw, hw, hw), B.Q.mul_congr(ax, bx, ax, bx, hx, hx)),
        B.Q.add_congr(B.Q.sq(ay), B.Q.sq(by), B.Q.sq(az), B.Q.sq(bz), B.Q.mul_congr(ay, by, ay, by, hy, hy), B.Q.mul_congr(az, bz, az, bz, hz, hz)))

def hq_norm_sq_mul(+a: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(a, b)), B.Q.mul(B.HQ.norm_sq(a), B.HQ.norm_sq(b))):
  match a b:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Nil{}}}}}}}}} : R.QEnv()}
      +ha = R.HExpr.vars(0, 1, 2, 3)
      +hb = R.HExpr.vars(4, 5, 6, 7)
      R.Ring.q_eq(env, R.HExpr.norm_sq(R.HExpr.mul(ha, hb)), R.QMul{R.HExpr.norm_sq(ha), R.HExpr.norm_sq(hb)}, {==})

# THEOREM 1A (EULER 4-SQUARE NORM MULTIPLICATIVITY ON H):
def hurw_norm_mul(+p: Hurw, +q: Hurw) -> {hurw_norm(hurw_mul(p, q)) == N.nat_mul(hurw_norm(p), hurw_norm(q)) : Nat}:
  +h1 = hurw_norm_q(hurw_mul(p, q))
  +h2 = hq_norm_sq_congr(hurw_to_hq(hurw_mul(p, q)), B.HQ.mul(hurw_to_hq(p), hurw_to_hq(q)), hurw_to_hq_mul(p, q))
  +h3 = hq_norm_sq_mul(hurw_to_hq(p), hurw_to_hq(q))
  +h4 = B.Q.mul_congr(B.HQ.norm_sq(hurw_to_hq(p)), N.q_of_nat(hurw_norm(p)),
    B.HQ.norm_sq(hurw_to_hq(q)), N.q_of_nat(hurw_norm(q)),
    B.Q.eq_sym(N.q_of_nat(hurw_norm(p)), B.HQ.norm_sq(hurw_to_hq(p)), hurw_norm_q(p)),
    B.Q.eq_sym(N.q_of_nat(hurw_norm(q)), B.HQ.norm_sq(hurw_to_hq(q)), hurw_norm_q(q)))
  +h5 = B.Q.eq_sym(N.q_of_nat(N.nat_mul(hurw_norm(p), hurw_norm(q))),
    B.Q.mul(N.q_of_nat(hurw_norm(p)), N.q_of_nat(hurw_norm(q))), N.q_of_nat_mul(hurw_norm(p), hurw_norm(q)))
  q_of_nat_inj(hurw_norm(hurw_mul(p, q)), N.nat_mul(hurw_norm(p), hurw_norm(q)),
    B.Q.eq_trans(N.q_of_nat(hurw_norm(hurw_mul(p, q))), B.HQ.norm_sq(hurw_to_hq(hurw_mul(p, q))), N.q_of_nat(N.nat_mul(hurw_norm(p), hurw_norm(q))), h1,
    B.Q.eq_trans(B.HQ.norm_sq(hurw_to_hq(hurw_mul(p, q))), B.HQ.norm_sq(B.HQ.mul(hurw_to_hq(p), hurw_to_hq(q))), N.q_of_nat(N.nat_mul(hurw_norm(p), hurw_norm(q))), h2,
    B.Q.eq_trans(B.HQ.norm_sq(B.HQ.mul(hurw_to_hq(p), hurw_to_hq(q))), B.Q.mul(B.HQ.norm_sq(hurw_to_hq(p)), B.HQ.norm_sq(hurw_to_hq(q))), N.q_of_nat(N.nat_mul(hurw_norm(p), hurw_norm(q))), h3,
    B.Q.eq_trans(B.Q.mul(B.HQ.norm_sq(hurw_to_hq(p)), B.HQ.norm_sq(hurw_to_hq(q))), B.Q.mul(N.q_of_nat(hurw_norm(p)), N.q_of_nat(hurw_norm(q))), N.q_of_nat(N.nat_mul(hurw_norm(p), hurw_norm(q))), h4, h5)))))

def hurw_norm_congr(+a: Hurw, +b: Hurw, h: hurw_eq(a, b)) -> {hurw_norm(a) == hurw_norm(b) : Nat}:
  q_of_nat_inj(hurw_norm(a), hurw_norm(b),
    B.Q.eq_trans(N.q_of_nat(hurw_norm(a)), B.HQ.norm_sq(hurw_to_hq(a)), N.q_of_nat(hurw_norm(b)), hurw_norm_q(a),
    B.Q.eq_trans(B.HQ.norm_sq(hurw_to_hq(a)), B.HQ.norm_sq(hurw_to_hq(b)), N.q_of_nat(hurw_norm(b)),
      hq_norm_sq_congr(hurw_to_hq(a), hurw_to_hq(b), hurw_eq_to_hq(a, b, h)),
      B.Q.eq_sym(N.q_of_nat(hurw_norm(b)), B.HQ.norm_sq(hurw_to_hq(b)), hurw_norm_q(b)))))

def hq_norm_sq_conj(+h: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.conj(h)), B.HQ.norm_sq(h)):
  match h:
    case B.HQ{+w, +x, +y, +z}:
      +env = {Con{w, Con{x, Con{y, Con{z, Nil{}}}}} : R.QEnv()}
      R.Ring.q_eq(env, R.HExpr.norm_sq(R.HExpr.conj(R.HExpr.vars(0, 1, 2, 3))), R.HExpr.norm_sq(R.HExpr.vars(0, 1, 2, 3)), {==})

def hurw_norm_conj(+q: Hurw) -> {hurw_norm(hurw_conj(q)) == hurw_norm(q) : Nat}:
  +hq = hurw_to_hq(q)
  +h1 = hurw_norm_q(hurw_conj(q))
  +h2 = hq_norm_sq_congr(hurw_to_hq(hurw_conj(q)), B.HQ.conj(hq), hurw_to_hq_conj(q))
  +h3 = hq_norm_sq_conj(hq)
  q_of_nat_inj(hurw_norm(hurw_conj(q)), hurw_norm(q),
    B.Q.eq_trans(N.q_of_nat(hurw_norm(hurw_conj(q))), B.HQ.norm_sq(hurw_to_hq(hurw_conj(q))), N.q_of_nat(hurw_norm(q)), h1,
    B.Q.eq_trans(B.HQ.norm_sq(hurw_to_hq(hurw_conj(q))), B.HQ.norm_sq(B.HQ.conj(hq)), N.q_of_nat(hurw_norm(q)), h2,
    B.Q.eq_trans(B.HQ.norm_sq(B.HQ.conj(hq)), B.HQ.norm_sq(hq), N.q_of_nat(hurw_norm(q)), h3,
      B.Q.eq_sym(N.q_of_nat(hurw_norm(q)), B.HQ.norm_sq(hq), hurw_norm_q(q))))))

def q_sq_eq_zero.go(+x: B.Q, hsq: B.Q.eq(B.Q.sq(x), B.Q.zero()),
  t: B.POr<&2, &2, B.Q.lt(B.Q.zero(), x), B.POr<&2, &2, B.Q.eq(B.Q.zero(), x), B.Q.lt(x, B.Q.zero())>>) -> B.Q.eq(x, B.Q.zero()):
  match t:
    case B.OrL{+hpos}:
      +hpos2 = B.Q.pos_mul_pos(x, x, hpos, hpos)
      B.Empty.elim(B.Q.eq(x, B.Q.zero()), B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), hpos2, B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hsq)))
    case B.OrR{B.OrL{heq}}: B.Q.eq_sym(B.Q.zero(), x, heq)
    case B.OrR{B.OrR{hneg}}:
      +hnpos = B.Q.pos_sub_of_lt(x, B.Q.zero(), hneg)
      +hn = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.zero(), x), B.Q.neg(x), B.Q.eq_refl(B.Q.zero()), B.Q.add_zero_l(B.Q.neg(x)), hnpos)
      +hpos2 = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.neg(x), B.Q.neg(x)), B.Q.sq(x), B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(x, x), B.Q.pos_mul_pos(B.Q.neg(x), B.Q.neg(x), hn, hn))
      B.Empty.elim(B.Q.eq(x, B.Q.zero()), B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), hpos2, B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hsq)))

def q_sq_eq_zero(+x: B.Q, hsq: B.Q.eq(B.Q.sq(x), B.Q.zero())) -> B.Q.eq(x, B.Q.zero()):
  q_sq_eq_zero.go(x, hsq, B.Q.tri(B.Q.zero(), x))

def hq_norm_zero_imp_zero(+h: B.HQ, +h0: B.Q.eq(B.HQ.norm_sq(h), B.Q.zero())) -> B.HQ.eq(h, B.HQ.zero()):
  match h h0:
    case B.HQ{+w, +x, +y, +z} +h0:
      +hwx_nn = B.Q.add_nonneg(B.Q.sq(w), B.Q.sq(x), B.Q.sq_nonneg(w), B.Q.sq_nonneg(x))
      +hyz_nn = B.Q.add_nonneg(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z))
      +hwx0 = B.Q.add_nonneg_eq_zero_left(B.Q.add(B.Q.sq(w), B.Q.sq(x)), B.Q.add(B.Q.sq(y), B.Q.sq(z)), hwx_nn, hyz_nn, h0)
      +hyz0 = B.Q.add_nonneg_eq_zero_right(B.Q.add(B.Q.sq(w), B.Q.sq(x)), B.Q.add(B.Q.sq(y), B.Q.sq(z)), hwx_nn, hyz_nn, h0)
      +hw0 = q_sq_eq_zero(w, B.Q.add_nonneg_eq_zero_left(B.Q.sq(w), B.Q.sq(x), B.Q.sq_nonneg(w), B.Q.sq_nonneg(x), hwx0))
      +hx0 = q_sq_eq_zero(x, B.Q.add_nonneg_eq_zero_right(B.Q.sq(w), B.Q.sq(x), B.Q.sq_nonneg(w), B.Q.sq_nonneg(x), hwx0))
      +hy0 = q_sq_eq_zero(y, B.Q.add_nonneg_eq_zero_left(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z), hyz0))
      +hz0 = q_sq_eq_zero(z, B.Q.add_nonneg_eq_zero_right(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z), hyz0))
      B.AndIntro{hw0, B.AndIntro{hx0, B.AndIntro{hy0, hz0}}}

def hurw_to_hq_zero() -> B.HQ.eq(B.HQ.zero(), hurw_to_hq(hurw_zero())):
  R.Ring.h_eq(Nil{}, R.HExpr.zero(),
    hexpr_hurw(R.QExpr.c(B.Q.zero()), R.QExpr.c(B.Q.zero()), R.QExpr.c(B.Q.zero()), R.QExpr.c(B.Q.zero())),
    Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

# THEOREM 1B (NORM ZERO IFF ZERO):
def hurw_norm_zero_imp_eq(+q: Hurw, h0: {hurw_norm(q) == 0n : Nat}) -> hurw_eq(q, hurw_zero()):
  +hq0 = B.Q.eq_trans(B.HQ.norm_sq(hurw_to_hq(q)), N.q_of_nat(hurw_norm(q)), B.Q.zero(),
    B.Q.eq_sym(N.q_of_nat(hurw_norm(q)), B.HQ.norm_sq(hurw_to_hq(q)), hurw_norm_q(q)),
    N.q_of_nat_congr(hurw_norm(q), 0n, h0))
  hq_eq_to_hurw(q, hurw_zero(), B.HQ.eq_trans(hurw_to_hq(q), B.HQ.zero(), hurw_to_hq(hurw_zero()),
    hq_norm_zero_imp_zero(hurw_to_hq(q), hq0), hurw_to_hq_zero()))

def hurw_eq_zero_imp_norm_zero(+q: Hurw, hz: hurw_eq(q, hurw_zero())) -> {hurw_norm(q) == 0n : Nat}:
  hurw_norm_congr(q, hurw_zero(), hz)

def hurw_norm_zero_iff(+q: Hurw) -> B.PAnd<&0, &0, {hurw_norm(q) == 0n : Nat} -> hurw_eq(q, hurw_zero()), hurw_eq(q, hurw_zero()) -> {hurw_norm(q) == 0n : Nat}>:
  B.AndIntro{h0 => hurw_norm_zero_imp_eq(q, h0), hz => hurw_eq_zero_imp_norm_zero(q, hz)}

# THEOREM 1C (NON-COMMUTATIVITY OF H):
def hurw_ij_eq_k() -> hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_k()):
  hurw_eq_bool_sound(hurw_mul(hurw_i(), hurw_j()), hurw_k(), {==})

def hurw_ji_eq_neg_k() -> hurw_eq(hurw_mul(hurw_j(), hurw_i()), hurw_neg(hurw_k())):
  hurw_eq_bool_sound(hurw_mul(hurw_j(), hurw_i()), hurw_neg(hurw_k()), {==})

def hurw_ij_ne_ji(h: hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_mul(hurw_j(), hurw_i()))) -> Empty:
  B.Bool.true_ne_false(
    Equal.sym(Bool, False{}, True{}, hurw_eq_bool_complete(hurw_mul(hurw_i(), hurw_j()), hurw_mul(hurw_j(), hurw_i()), h)))

def hurw_non_commutative() ->
  B.PAnd<&2, &0, hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_k()),
  B.PAnd<&2, &0, hurw_eq(hurw_mul(hurw_j(), hurw_i()), hurw_neg(hurw_k())),
                 B.Not(hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_mul(hurw_j(), hurw_i())))>>:
  B.AndIntro{hurw_ij_eq_k(), B.AndIntro{hurw_ji_eq_neg_k(), h => hurw_ij_ne_ji(h)}}

# THEOREM 1D (24-CELL HALF-INTEGER UNIT `w = (1+i+j+k)/2`):
def hurw_half_norm_one() -> {hurw_norm(hurw_half()) == 1n : Nat}:
  {==}

def hurw_half_mul_conj_one() -> hurw_eq(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one()):
  hurw_eq_bool_sound(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one(), {==})

def hurw_half_is_unit() ->
  B.PAnd<&2, &2, {hurw_norm(hurw_half()) == 1n : Nat}, hurw_eq(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one())>:
  B.AndIntro{hurw_half_norm_one(), hurw_half_mul_conj_one()}

# Ring Laws on H via `hurw_to_hq` + `R.Ring.h_eq`
def hq_mul_congr(+a1: B.HQ, +a2: B.HQ, +b1: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a1, a2), hb: B.HQ.eq(b1, b2)) ->
  B.HQ.eq(B.HQ.mul(a1, b1), B.HQ.mul(a2, b2)):
  match a1 a2 b1 b2 ha hb:
    case B.HQ{+aw1, +ax1, +ay1, +az1} B.HQ{+aw2, +ax2, +ay2, +az2} B.HQ{+bw1, +bx1, +by1, +bz1} B.HQ{+bw2, +bx2, +by2, +bz2}
         B.AndIntro{+haw, B.AndIntro{+hax, B.AndIntro{+hay, +haz}}} B.AndIntro{+hbw, B.AndIntro{+hbx, B.AndIntro{+hby, +hbz}}}:
      +env = {Con{aw1, Con{ax1, Con{ay1, Con{az1, Con{aw2, Con{ax2, Con{ay2, Con{az2,
              Con{bw1, Con{bx1, Con{by1, Con{bz1, Con{bw2, Con{bx2, Con{by2, Con{bz2, Nil{}}}}}}}}}}}}}}}}} : R.QEnv()}
      +e1 = R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(8, 9, 10, 11))
      +e2 = R.HExpr.mul(R.HExpr.vars(4, 5, 6, 7), R.HExpr.vars(12, 13, 14, 15))
      +hsw = {Con{R.EqHyp{R.QV{8}, R.QV{0}, R.QV{4}, haw}, Con{R.EqHyp{R.QV{4}, R.QV{8}, R.QV{12}, hbw},
             Con{R.EqHyp{R.QNeg{R.QV{9}}, R.QV{1}, R.QV{5}, hax}, Con{R.EqHyp{R.QNeg{R.QV{5}}, R.QV{9}, R.QV{13}, hbx},
             Con{R.EqHyp{R.QNeg{R.QV{10}}, R.QV{2}, R.QV{6}, hay}, Con{R.EqHyp{R.QNeg{R.QV{6}}, R.QV{10}, R.QV{14}, hby},
             Con{R.EqHyp{R.QNeg{R.QV{11}}, R.QV{3}, R.QV{7}, haz}, Con{R.EqHyp{R.QNeg{R.QV{7}}, R.QV{11}, R.QV{15}, hbz}, Nil{}}}}}}}}} : List<&2, R.EqHyp<env>>}
      +hsx = {Con{R.EqHyp{R.QV{9}, R.QV{0}, R.QV{4}, haw}, Con{R.EqHyp{R.QV{4}, R.QV{9}, R.QV{13}, hbx},
             Con{R.EqHyp{R.QV{8}, R.QV{1}, R.QV{5}, hax}, Con{R.EqHyp{R.QV{5}, R.QV{8}, R.QV{12}, hbw},
             Con{R.EqHyp{R.QV{11}, R.QV{2}, R.QV{6}, hay}, Con{R.EqHyp{R.QV{6}, R.QV{11}, R.QV{15}, hbz},
             Con{R.EqHyp{R.QNeg{R.QV{10}}, R.QV{3}, R.QV{7}, haz}, Con{R.EqHyp{R.QNeg{R.QV{7}}, R.QV{10}, R.QV{14}, hby}, Nil{}}}}}}}}} : List<&2, R.EqHyp<env>>}
      +hsy = {Con{R.EqHyp{R.QV{10}, R.QV{0}, R.QV{4}, haw}, Con{R.EqHyp{R.QV{4}, R.QV{10}, R.QV{14}, hby},
             Con{R.EqHyp{R.QV{8}, R.QV{2}, R.QV{6}, hay}, Con{R.EqHyp{R.QV{6}, R.QV{8}, R.QV{12}, hbw},
             Con{R.EqHyp{R.QNeg{R.QV{11}}, R.QV{1}, R.QV{5}, hax}, Con{R.EqHyp{R.QNeg{R.QV{5}}, R.QV{11}, R.QV{15}, hbz},
             Con{R.EqHyp{R.QV{9}, R.QV{3}, R.QV{7}, haz}, Con{R.EqHyp{R.QV{7}, R.QV{9}, R.QV{13}, hbx}, Nil{}}}}}}}}} : List<&2, R.EqHyp<env>>}
      +hsz = {Con{R.EqHyp{R.QV{11}, R.QV{0}, R.QV{4}, haw}, Con{R.EqHyp{R.QV{4}, R.QV{11}, R.QV{15}, hbz},
             Con{R.EqHyp{R.QV{8}, R.QV{3}, R.QV{7}, haz}, Con{R.EqHyp{R.QV{7}, R.QV{8}, R.QV{12}, hbw},
             Con{R.EqHyp{R.QV{10}, R.QV{1}, R.QV{5}, hax}, Con{R.EqHyp{R.QV{5}, R.QV{10}, R.QV{14}, hby},
             Con{R.EqHyp{R.QNeg{R.QV{9}}, R.QV{2}, R.QV{6}, hay}, Con{R.EqHyp{R.QNeg{R.QV{6}}, R.QV{9}, R.QV{13}, hbx}, Nil{}}}}}}}}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, e1, e2, hsw, hsx, hsy, hsz, {==}, {==}, {==}, {==})

def hurw_add_congr(+a1: Hurw, +a2: Hurw, +b1: Hurw, +b2: Hurw, ha: hurw_eq(a1, a2), hb: hurw_eq(b1, b2)) ->
  hurw_eq(hurw_add(a1, b1), hurw_add(a2, b2)):
  hq_eq_to_hurw(hurw_add(a1, b1), hurw_add(a2, b2),
    B.HQ.eq_trans(hurw_to_hq(hurw_add(a1, b1)), B.HQ.add(hurw_to_hq(a1), hurw_to_hq(b1)), hurw_to_hq(hurw_add(a2, b2)),
      hurw_to_hq_add(a1, b1),
      B.HQ.eq_trans(B.HQ.add(hurw_to_hq(a1), hurw_to_hq(b1)), B.HQ.add(hurw_to_hq(a2), hurw_to_hq(b2)), hurw_to_hq(hurw_add(a2, b2)),
        hq_add_congr(hurw_to_hq(a1), hurw_to_hq(a2), hurw_to_hq(b1), hurw_to_hq(b2), hurw_eq_to_hq(a1, a2, ha), hurw_eq_to_hq(b1, b2, hb)),
        B.HQ.eq_sym(hurw_to_hq(hurw_add(a2, b2)), B.HQ.add(hurw_to_hq(a2), hurw_to_hq(b2)), hurw_to_hq_add(a2, b2)))))

def hurw_mul_congr(+a1: Hurw, +a2: Hurw, +b1: Hurw, +b2: Hurw, ha: hurw_eq(a1, a2), hb: hurw_eq(b1, b2)) ->
  hurw_eq(hurw_mul(a1, b1), hurw_mul(a2, b2)):
  hq_eq_to_hurw(hurw_mul(a1, b1), hurw_mul(a2, b2),
    B.HQ.eq_trans(hurw_to_hq(hurw_mul(a1, b1)), B.HQ.mul(hurw_to_hq(a1), hurw_to_hq(b1)), hurw_to_hq(hurw_mul(a2, b2)),
      hurw_to_hq_mul(a1, b1),
      B.HQ.eq_trans(B.HQ.mul(hurw_to_hq(a1), hurw_to_hq(b1)), B.HQ.mul(hurw_to_hq(a2), hurw_to_hq(b2)), hurw_to_hq(hurw_mul(a2, b2)),
        hq_mul_congr(hurw_to_hq(a1), hurw_to_hq(a2), hurw_to_hq(b1), hurw_to_hq(b2), hurw_eq_to_hq(a1, a2, ha), hurw_eq_to_hq(b1, b2, hb)),
        B.HQ.eq_sym(hurw_to_hq(hurw_mul(a2, b2)), B.HQ.mul(hurw_to_hq(a2), hurw_to_hq(b2)), hurw_to_hq_mul(a2, b2)))))

def hq_mul_assoc(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.mul(a, b), c), B.HQ.mul(a, B.HQ.mul(b, c))):
  match a b c:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.HQ{+cw, +cx, +cy, +cz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Con{cw, Con{cx, Con{cy, Con{cz, Nil{}}}}}}}}}}}}} : R.QEnv()}
      R.Ring.h_eq(env,
        R.HExpr.mul(R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7)), R.HExpr.vars(8, 9, 10, 11)),
        R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.mul(R.HExpr.vars(4, 5, 6, 7), R.HExpr.vars(8, 9, 10, 11))),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_mul_one_r(+a: B.HQ) -> B.HQ.eq(B.HQ.mul(a, B.HQ.one()), a):
  match a:
    case B.HQ{+aw, +ax, +ay, +az}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Nil{}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.one()), R.HExpr.vars(0, 1, 2, 3),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_mul_one_l(+a: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.one(), a), a):
  match a:
    case B.HQ{+aw, +ax, +ay, +az}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Nil{}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.mul(R.HExpr.one(), R.HExpr.vars(0, 1, 2, 3)), R.HExpr.vars(0, 1, 2, 3),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_conj_conj(+a: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.conj(a)), a):
  match a:
    case B.HQ{+aw, +ax, +ay, +az}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Nil{}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.conj(R.HExpr.conj(R.HExpr.vars(0, 1, 2, 3))), R.HExpr.vars(0, 1, 2, 3),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_conj_mul(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.mul(a, b)), B.HQ.mul(B.HQ.conj(b), B.HQ.conj(a))):
  match a b:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Nil{}}}}}}}}} : R.QEnv()}
      R.Ring.h_eq(env,
        R.HExpr.conj(R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7))),
        R.HExpr.mul(R.HExpr.conj(R.HExpr.vars(4, 5, 6, 7)), R.HExpr.conj(R.HExpr.vars(0, 1, 2, 3))),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_conj_add(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.add(a, b)), B.HQ.add(B.HQ.conj(a), B.HQ.conj(b))):
  match a b:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Nil{}}}}}}}}} : R.QEnv()}
      R.Ring.h_eq(env,
        R.HExpr.conj(R.HExpr.add(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7))),
        R.HExpr.add(R.HExpr.conj(R.HExpr.vars(0, 1, 2, 3)), R.HExpr.conj(R.HExpr.vars(4, 5, 6, 7))),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hurw_mul_assoc(+a: Hurw, +b: Hurw, +c: Hurw) -> hurw_eq(hurw_mul(hurw_mul(a, b), c), hurw_mul(a, hurw_mul(b, c))):
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +hc = hurw_to_hq(c)
  +hL = B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_mul(a, b), c)), B.HQ.mul(hurw_to_hq(hurw_mul(a, b)), hc), B.HQ.mul(B.HQ.mul(ha, hb), hc),
    hurw_to_hq_mul(hurw_mul(a, b), c), hq_mul_congr(hurw_to_hq(hurw_mul(a, b)), B.HQ.mul(ha, hb), hc, hc, hurw_to_hq_mul(a, b), B.HQ.eq_refl(hc)))
  +hR = B.HQ.eq_trans(hurw_to_hq(hurw_mul(a, hurw_mul(b, c))), B.HQ.mul(ha, hurw_to_hq(hurw_mul(b, c))), B.HQ.mul(ha, B.HQ.mul(hb, hc)),
    hurw_to_hq_mul(a, hurw_mul(b, c)), hq_mul_congr(ha, ha, hurw_to_hq(hurw_mul(b, c)), B.HQ.mul(hb, hc), B.HQ.eq_refl(ha), hurw_to_hq_mul(b, c)))
  hq_eq_to_hurw(hurw_mul(hurw_mul(a, b), c), hurw_mul(a, hurw_mul(b, c)),
    B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_mul(a, b), c)), B.HQ.mul(B.HQ.mul(ha, hb), hc), hurw_to_hq(hurw_mul(a, hurw_mul(b, c))), hL,
    B.HQ.eq_trans(B.HQ.mul(B.HQ.mul(ha, hb), hc), B.HQ.mul(ha, B.HQ.mul(hb, hc)), hurw_to_hq(hurw_mul(a, hurw_mul(b, c))), hq_mul_assoc(ha, hb, hc),
      B.HQ.eq_sym(hurw_to_hq(hurw_mul(a, hurw_mul(b, c))), B.HQ.mul(ha, B.HQ.mul(hb, hc)), hR))))

def hurw_to_hq_one() -> B.HQ.eq(hurw_to_hq(hurw_one()), B.HQ.one()):
  R.Ring.h_eq(Nil{}, hexpr_hurw(R.QExpr.c(B.Q.one()), R.QExpr.c(B.Q.zero()), R.QExpr.c(B.Q.zero()), R.QExpr.c(B.Q.zero())),
    R.HExpr.one(), Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hurw_mul_one_r(+a: Hurw) -> hurw_eq(hurw_mul(a, hurw_one()), a):
  +ha = hurw_to_hq(a)
  hq_eq_to_hurw(hurw_mul(a, hurw_one()), a,
    B.HQ.eq_trans(hurw_to_hq(hurw_mul(a, hurw_one())), B.HQ.mul(ha, B.HQ.one()), ha,
      B.HQ.eq_trans(hurw_to_hq(hurw_mul(a, hurw_one())), B.HQ.mul(ha, hurw_to_hq(hurw_one())), B.HQ.mul(ha, B.HQ.one()),
        hurw_to_hq_mul(a, hurw_one()),
        hq_mul_congr(ha, ha, hurw_to_hq(hurw_one()), B.HQ.one(), B.HQ.eq_refl(ha), hurw_to_hq_one())),
      hq_mul_one_r(ha)))

def hurw_mul_one_l(+a: Hurw) -> hurw_eq(hurw_mul(hurw_one(), a), a):
  +ha = hurw_to_hq(a)
  hq_eq_to_hurw(hurw_mul(hurw_one(), a), a,
    B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_one(), a)), B.HQ.mul(B.HQ.one(), ha), ha,
      B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_one(), a)), B.HQ.mul(hurw_to_hq(hurw_one()), ha), B.HQ.mul(B.HQ.one(), ha),
        hurw_to_hq_mul(hurw_one(), a),
        hq_mul_congr(hurw_to_hq(hurw_one()), B.HQ.one(), ha, ha, hurw_to_hq_one(), B.HQ.eq_refl(ha))),
      hq_mul_one_l(ha)))

def hurw_conj_conj(+a: Hurw) -> hurw_eq(hurw_conj(hurw_conj(a)), a):
  +ha = hurw_to_hq(a)
  hq_eq_to_hurw(hurw_conj(hurw_conj(a)), a,
    B.HQ.eq_trans(hurw_to_hq(hurw_conj(hurw_conj(a))), B.HQ.conj(hurw_to_hq(hurw_conj(a))), ha,
      hurw_to_hq_conj(hurw_conj(a)),
      B.HQ.eq_trans(B.HQ.conj(hurw_to_hq(hurw_conj(a))), B.HQ.conj(B.HQ.conj(ha)), ha,
        hq_conj_congr(hurw_to_hq(hurw_conj(a)), B.HQ.conj(ha), hurw_to_hq_conj(a)),
        hq_conj_conj(ha))))

def hurw_conj_mul(+a: Hurw, +b: Hurw) -> hurw_eq(hurw_conj(hurw_mul(a, b)), hurw_mul(hurw_conj(b), hurw_conj(a))):
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +h1 = B.HQ.eq_trans(hurw_to_hq(hurw_conj(hurw_mul(a, b))), B.HQ.conj(hurw_to_hq(hurw_mul(a, b))), B.HQ.conj(B.HQ.mul(ha, hb)),
    hurw_to_hq_conj(hurw_mul(a, b)), hq_conj_congr(hurw_to_hq(hurw_mul(a, b)), B.HQ.mul(ha, hb), hurw_to_hq_mul(a, b)))
  +h3 = B.HQ.eq_trans(B.HQ.mul(B.HQ.conj(hb), B.HQ.conj(ha)),
    B.HQ.mul(hurw_to_hq(hurw_conj(b)), hurw_to_hq(hurw_conj(a))),
    hurw_to_hq(hurw_mul(hurw_conj(b), hurw_conj(a))),
    hq_mul_congr(B.HQ.conj(hb), hurw_to_hq(hurw_conj(b)), B.HQ.conj(ha), hurw_to_hq(hurw_conj(a)),
      B.HQ.eq_sym(hurw_to_hq(hurw_conj(b)), B.HQ.conj(hb), hurw_to_hq_conj(b)),
      B.HQ.eq_sym(hurw_to_hq(hurw_conj(a)), B.HQ.conj(ha), hurw_to_hq_conj(a))),
    B.HQ.eq_sym(hurw_to_hq(hurw_mul(hurw_conj(b), hurw_conj(a))),
      B.HQ.mul(hurw_to_hq(hurw_conj(b)), hurw_to_hq(hurw_conj(a))), hurw_to_hq_mul(hurw_conj(b), hurw_conj(a))))
  hq_eq_to_hurw(hurw_conj(hurw_mul(a, b)), hurw_mul(hurw_conj(b), hurw_conj(a)),
    B.HQ.eq_trans(hurw_to_hq(hurw_conj(hurw_mul(a, b))), B.HQ.conj(B.HQ.mul(ha, hb)), hurw_to_hq(hurw_mul(hurw_conj(b), hurw_conj(a))), h1,
    B.HQ.eq_trans(B.HQ.conj(B.HQ.mul(ha, hb)), B.HQ.mul(B.HQ.conj(hb), B.HQ.conj(ha)), hurw_to_hq(hurw_mul(hurw_conj(b), hurw_conj(a))), hq_conj_mul(ha, hb), h3)))

def hurw_conj_add(+a: Hurw, +b: Hurw) -> hurw_eq(hurw_conj(hurw_add(a, b)), hurw_add(hurw_conj(a), hurw_conj(b))):
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +h1 = B.HQ.eq_trans(hurw_to_hq(hurw_conj(hurw_add(a, b))), B.HQ.conj(hurw_to_hq(hurw_add(a, b))), B.HQ.conj(B.HQ.add(ha, hb)),
    hurw_to_hq_conj(hurw_add(a, b)), hq_conj_congr(hurw_to_hq(hurw_add(a, b)), B.HQ.add(ha, hb), hurw_to_hq_add(a, b)))
  +h3 = B.HQ.eq_trans(B.HQ.add(B.HQ.conj(ha), B.HQ.conj(hb)),
    B.HQ.add(hurw_to_hq(hurw_conj(a)), hurw_to_hq(hurw_conj(b))),
    hurw_to_hq(hurw_add(hurw_conj(a), hurw_conj(b))),
    hq_add_congr(B.HQ.conj(ha), hurw_to_hq(hurw_conj(a)), B.HQ.conj(hb), hurw_to_hq(hurw_conj(b)),
      B.HQ.eq_sym(hurw_to_hq(hurw_conj(a)), B.HQ.conj(ha), hurw_to_hq_conj(a)),
      B.HQ.eq_sym(hurw_to_hq(hurw_conj(b)), B.HQ.conj(hb), hurw_to_hq_conj(b))),
    B.HQ.eq_sym(hurw_to_hq(hurw_add(hurw_conj(a), hurw_conj(b))),
      B.HQ.add(hurw_to_hq(hurw_conj(a)), hurw_to_hq(hurw_conj(b))), hurw_to_hq_add(hurw_conj(a), hurw_conj(b))))
  hq_eq_to_hurw(hurw_conj(hurw_add(a, b)), hurw_add(hurw_conj(a), hurw_conj(b)),
    B.HQ.eq_trans(hurw_to_hq(hurw_conj(hurw_add(a, b))), B.HQ.conj(B.HQ.add(ha, hb)), hurw_to_hq(hurw_add(hurw_conj(a), hurw_conj(b))), h1,
    B.HQ.eq_trans(B.HQ.conj(B.HQ.add(ha, hb)), B.HQ.add(B.HQ.conj(ha), B.HQ.conj(hb)), hurw_to_hq(hurw_add(hurw_conj(a), hurw_conj(b))), hq_conj_add(ha, hb), h3)))

# ----------------------------------------------------------------------------
# 2. Constructive Signed Euclidean Division, 24-Cell Voronoi Rounding,
#    and Left & Right Euclidean Division on H (`hurw_right_div`, `hurw_left_div`)
# ----------------------------------------------------------------------------

type ZDivRem<-A: B.Z, -D: Nat> is Data:
  MkZDivRem{
    u: B.Z,
    s: Nat,
    heq: B.Q.eq(B.Q.of_z(A), B.Q.add(B.Q.mul(N.q_of_nat(D), B.Q.of_z(u)), N.q_of_nat(s))),
    hlt: N.NatLt(s, D)
  }

def z_div_rem.pos(+A: B.Z, +d0: Nat, +pa: Nat, +na: Nat,
  hdiff: B.Q.eq(B.Q.of_z(A), B.Q.sub(N.q_of_nat(pa), N.q_of_nat(na))),
  hle: N.NatLe(na, pa), dr: N.DivRem<1n+d0, N.nat_sub(pa, na)>) -> ZDivRem<A, 1n+d0>:
  match dr:
    case N.DR{+q0, +r0, hlt, hmul}:
      +k = N.nat_sub(pa, na)
      +hadd_k = N.nat_add_sub_of_le(na, pa, hle)
      +hq_k = B.Q.eq_trans(N.q_of_nat(pa), N.q_of_nat(Nat.add(na, k)), B.Q.add(N.q_of_nat(na), N.q_of_nat(k)),
        N.q_of_nat_congr(pa, Nat.add(na, k), Equal.sym(Nat, Nat.add(na, k), pa, hadd_k)),
        N.q_of_nat_add(na, k))
      +hq_mul = B.Q.eq_trans(N.q_of_nat(k), N.q_of_nat(Nat.add(N.nat_mul(1n+d0, q0), r0)),
        B.Q.add(B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)), N.q_of_nat(r0)),
        N.q_of_nat_congr(k, Nat.add(N.nat_mul(1n+d0, q0), r0), Equal.sym(Nat, Nat.add(N.nat_mul(1n+d0, q0), r0), k, hmul)),
        B.Q.eq_trans(N.q_of_nat(Nat.add(N.nat_mul(1n+d0, q0), r0)),
          B.Q.add(N.q_of_nat(N.nat_mul(1n+d0, q0)), N.q_of_nat(r0)),
          B.Q.add(B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)), N.q_of_nat(r0)),
          N.q_of_nat_add(N.nat_mul(1n+d0, q0), r0),
          B.Q.add_congr(N.q_of_nat(N.nat_mul(1n+d0, q0)), B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)),
            N.q_of_nat(r0), N.q_of_nat(r0), N.q_of_nat_mul(1n+d0, q0), B.Q.eq_refl(N.q_of_nat(r0)))))
      +env = {Con{B.Q.of_z(A), Con{N.q_of_nat(pa), Con{N.q_of_nat(na), Con{N.q_of_nat(k),
              Con{N.q_of_nat(1n+d0), Con{N.q_of_nat(q0), Con{N.q_of_nat(r0), Con{B.Q.of_z(z_of_nat(q0)), Nil{}}}}}}}}} : R.QEnv()}
      +heq = R.Ring.q_eq_ideal(env, R.QV{0}, R.QAdd{R.QMul{R.QV{4}, R.QV{7}}, R.QV{6}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hdiff},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}, hq_k},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.QAdd{R.QMul{R.QV{4}, R.QV{5}}, R.QV{6}}, hq_mul},
        Con{R.EqHyp{R.QNeg{R.QV{4}}, R.QV{7}, R.QV{5}, q_of_nat_z_of_nat(q0)}, Nil{}}}}}, {==})
      MkZDivRem{z_of_nat(q0), r0, heq, hlt}

def z_div_rem.neg_r(+A: B.Z, +d0: Nat, +pa: Nat, +na: Nat, +k: Nat, +q0: Nat, +r0: Nat,
  hdiff: B.Q.eq(B.Q.of_z(A), B.Q.sub(N.q_of_nat(pa), N.q_of_nat(na))),
  hq_k: B.Q.eq(N.q_of_nat(na), B.Q.add(N.q_of_nat(pa), N.q_of_nat(k))),
  hlt: N.NatLt(r0, 1n+d0),
  hq_mul: B.Q.eq(N.q_of_nat(k), B.Q.add(B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)), N.q_of_nat(r0)))) -> ZDivRem<A, 1n+d0>:
  match r0 hlt hq_mul:
    case 0n _ hqm0:
      +u = B.Z.neg(z_of_nat(q0))
      +hu_q = B.Q.eq_trans(B.Q.of_z(u), B.Q.neg(B.Q.of_z(z_of_nat(q0))), B.Q.neg(N.q_of_nat(q0)),
        q_of_z_neg(z_of_nat(q0)), B.Q.neg_congr(B.Q.of_z(z_of_nat(q0)), N.q_of_nat(q0), q_of_nat_z_of_nat(q0)))
      +env = {Con{B.Q.of_z(A), Con{N.q_of_nat(pa), Con{N.q_of_nat(na), Con{N.q_of_nat(k),
              Con{N.q_of_nat(1n+d0), Con{N.q_of_nat(q0), Con{B.Q.of_z(u), Nil{}}}}}}}} : R.QEnv()}
      +heq = R.Ring.q_eq_ideal(env, R.QV{0}, R.QAdd{R.QMul{R.QV{4}, R.QV{6}}, R.QC{B.Q.zero()}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hdiff},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{2}, R.QAdd{R.QV{1}, R.QV{3}}, hq_k},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{3}, R.QAdd{R.QMul{R.QV{4}, R.QV{5}}, R.QC{B.Q.zero()}}, hqm0},
        Con{R.EqHyp{R.QNeg{R.QV{4}}, R.QV{6}, R.QNeg{R.QV{5}}, hu_q}, Nil{}}}}}, {==})
      MkZDivRem{u, 0n, heq, B.ExIntro{d0, {==}}}
    case 1n+r1 hlt1 hqm1:
      +s = N.nat_sub(1n+d0, 1n+r1)
      +hs_add = N.nat_add_sub_of_le(1n+r1, 1n+d0, N.nat_le_of_lt(1n+r1, 1n+d0, hlt1))
      +hs_lt = {B.ExIntro{r1, Equal.trans(Nat, 1n+Nat.add(s, r1), Nat.add(1n+r1, s), 1n+d0,
        Equal.trans(Nat, 1n+Nat.add(s, r1), Nat.add(s, 1n+r1), Nat.add(1n+r1, s),
          Equal.sym(Nat, Nat.add(s, 1n+r1), 1n+Nat.add(s, r1), N.nat_add_succ_r(s, r1)),
          N.nat_add_comm(s, 1n+r1)), hs_add)} : N.NatLt(s, 1n+d0)}
      +hq_s = B.Q.eq_trans(N.q_of_nat(1n+d0), N.q_of_nat(Nat.add(1n+r1, s)), B.Q.add(N.q_of_nat(1n+r1), N.q_of_nat(s)),
        N.q_of_nat_congr(1n+d0, Nat.add(1n+r1, s), Equal.sym(Nat, Nat.add(1n+r1, s), 1n+d0, hs_add)),
        N.q_of_nat_add(1n+r1, s))
      +u = B.Z.neg(z_of_nat(1n+q0))
      +hu_q = B.Q.eq_trans(B.Q.of_z(u), B.Q.neg(B.Q.of_z(z_of_nat(1n+q0))), B.Q.neg(B.Q.add(B.Q.one(), N.q_of_nat(q0))),
        q_of_z_neg(z_of_nat(1n+q0)),
        B.Q.neg_congr(B.Q.of_z(z_of_nat(1n+q0)), B.Q.add(B.Q.one(), N.q_of_nat(q0)),
          B.Q.eq_trans(B.Q.of_z(z_of_nat(1n+q0)), N.q_of_nat(1n+q0), B.Q.add(B.Q.one(), N.q_of_nat(q0)),
            q_of_nat_z_of_nat(1n+q0), N.q_of_nat_succ_eq(q0))))
      +env = {Con{B.Q.of_z(A), Con{N.q_of_nat(pa), Con{N.q_of_nat(na), Con{N.q_of_nat(k),
              Con{N.q_of_nat(1n+d0), Con{N.q_of_nat(q0), Con{N.q_of_nat(1n+r1), Con{N.q_of_nat(s), Con{B.Q.of_z(u), Nil{}}}}}}}}}} : R.QEnv()}
      +heq = R.Ring.q_eq_ideal(env, R.QV{0}, R.QAdd{R.QMul{R.QV{4}, R.QV{8}}, R.QV{7}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hdiff},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{2}, R.QAdd{R.QV{1}, R.QV{3}}, hq_k},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{3}, R.QAdd{R.QMul{R.QV{4}, R.QV{5}}, R.QV{6}}, hqm1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QAdd{R.QV{6}, R.QV{7}}, hq_s},
        Con{R.EqHyp{R.QNeg{R.QV{4}}, R.QV{8}, R.QNeg{R.QAdd{R.QC{B.Q.one()}, R.QV{5}}}, hu_q}, Nil{}}}}}}, {==})
      MkZDivRem{u, s, heq, hs_lt}

def z_div_rem.neg(+A: B.Z, +d0: Nat, +pa: Nat, +na: Nat,
  hdiff: B.Q.eq(B.Q.of_z(A), B.Q.sub(N.q_of_nat(pa), N.q_of_nat(na))),
  hle: N.NatLe(pa, na), dr: N.DivRem<1n+d0, N.nat_sub(na, pa)>) -> ZDivRem<A, 1n+d0>:
  match dr:
    case N.DR{+q0, +r0, hlt, hmul}:
      +k = N.nat_sub(na, pa)
      +hadd_k = N.nat_add_sub_of_le(pa, na, hle)
      +hq_k = B.Q.eq_trans(N.q_of_nat(na), N.q_of_nat(Nat.add(pa, k)), B.Q.add(N.q_of_nat(pa), N.q_of_nat(k)),
        N.q_of_nat_congr(na, Nat.add(pa, k), Equal.sym(Nat, Nat.add(pa, k), na, hadd_k)),
        N.q_of_nat_add(pa, k))
      +hq_mul = B.Q.eq_trans(N.q_of_nat(k), N.q_of_nat(Nat.add(N.nat_mul(1n+d0, q0), r0)),
        B.Q.add(B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)), N.q_of_nat(r0)),
        N.q_of_nat_congr(k, Nat.add(N.nat_mul(1n+d0, q0), r0), Equal.sym(Nat, Nat.add(N.nat_mul(1n+d0, q0), r0), k, hmul)),
        B.Q.eq_trans(N.q_of_nat(Nat.add(N.nat_mul(1n+d0, q0), r0)),
          B.Q.add(N.q_of_nat(N.nat_mul(1n+d0, q0)), N.q_of_nat(r0)),
          B.Q.add(B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)), N.q_of_nat(r0)),
          N.q_of_nat_add(N.nat_mul(1n+d0, q0), r0),
          B.Q.add_congr(N.q_of_nat(N.nat_mul(1n+d0, q0)), B.Q.mul(N.q_of_nat(1n+d0), N.q_of_nat(q0)),
            N.q_of_nat(r0), N.q_of_nat(r0), N.q_of_nat_mul(1n+d0, q0), B.Q.eq_refl(N.q_of_nat(r0)))))
      z_div_rem.neg_r(A, d0, pa, na, k, q0, r0, hdiff, hq_k, hlt, hq_mul)

def z_div_rem.go(+A: B.Z, +d0: Nat, +pa: Nat, +na: Nat,
  hdiff: B.Q.eq(B.Q.of_z(A), B.Q.sub(N.q_of_nat(pa), N.q_of_nat(na))),
  cmp: B.POr<&2, &2, N.NatLe(na, pa), N.NatLe(pa, na)>) -> ZDivRem<A, 1n+d0>:
  match cmp:
    case B.OrL{hle}: z_div_rem.pos(A, d0, pa, na, hdiff, hle, N.nat_div_rem(d0, N.nat_sub(pa, na)))
    case B.OrR{hle}: z_div_rem.neg(A, d0, pa, na, hdiff, hle, N.nat_div_rem(d0, N.nat_sub(na, pa)))

def z_div_rem(+A: B.Z, +d0: Nat) -> ZDivRem<A, 1n+d0>:
  +pa = bnat_to_nat(B.Z.p(A))
  +na = bnat_to_nat(B.Z.n(A))
  z_div_rem.go(A, d0, pa, na, q_of_z_eq_diff(A), N.nat_le_total(na, pa))

# 1D Voronoi Pairing Lemma: for every integer A and d >= 1, choose (me, mo) so
# (A - 2*d*me)^2 + (A - (2*d*mo + d))^2 <= d^2 !
type Voronoi1D<-A: B.Z, -d: Nat> is Data:
  MkVoronoi1D{
    me: B.Z,
    mo: B.Z,
    hbound: B.Q.le(
      B.Q.add(
        B.Q.sq(B.Q.sub(B.Q.of_z(A), B.Q.mul(B.Q.mul(B.Q.two(), N.q_of_nat(d)), B.Q.of_z(me)))),
        B.Q.sq(B.Q.sub(B.Q.of_z(A), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), N.q_of_nat(d)), B.Q.of_z(mo)), N.q_of_nat(d))))),
      B.Q.sq(N.q_of_nat(d)))
  }

def voronoi_1d.split(+A: B.Z, +d1: Nat, +u: B.Z, +s: Nat,
  q2d: B.Q.eq(N.q_of_nat(Nat.add(1n+d1, 1n+d1)), B.Q.mul(B.Q.two(), N.q_of_nat(1n+d1))),
  heq2: B.Q.eq(B.Q.of_z(A), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), N.q_of_nat(1n+d1)), B.Q.of_z(u)), N.q_of_nat(s))),
  hlt: N.NatLt(s, Nat.add(1n+d1, 1n+d1)),
  cmp: B.POr<&2, &2, N.NatLe(s, 1n+d1), N.NatLe(1n+d1, s)>) -> Voronoi1D<A, 1n+d1>:
  match cmp:
    case B.OrL{hs_le_d}:
      +d = {1n+d1 : Nat}
      +qd = N.q_of_nat(d)
      +qs = N.q_of_nat(s)
      +env = {Con{B.Q.of_z(A), Con{qd, Con{B.Q.of_z(u), Con{qs, Nil{}}}}} : R.QEnv()}
      +elhs = R.QExpr.add(
        R.QExpr.sq(R.QExpr.sub(R.QExpr.v(0), R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(2)))),
        R.QExpr.sq(R.QExpr.sub(R.QExpr.v(0), R.QExpr.add(R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(2)), R.QExpr.v(1)))))
      +erhs = R.QExpr.sq(R.QExpr.v(1))
      +hprod = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), qs), B.Q.sub(qd, qs),
        B.Q.mul_nonneg(B.Q.two(), qs, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), N.q_of_nat_nonneg(s)),
        B.Q.nonneg_sub_of_le(qs, qd, N.q_of_nat_mono(s, d, hs_le_d)))
      +hs_eq = R.Ring.q_eq_ideal(env, R.QSub{erhs, elhs}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{3}}, R.QSub{R.QV{1}, R.QV{3}}},
        Con{R.EqHyp{R.QSub{R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}},
          R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{3}}, R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{1}, R.QV{2}}}}},
          R.QV{0}, R.QAdd{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QV{3}}, heq2}, Nil{}}, {==})
      +hbound = B.Q.le_of_nonneg_sub(R.evalQ(env, elhs), R.evalQ(env, erhs),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(B.Q.two(), qs), B.Q.sub(qd, qs)),
          B.Q.sub(R.evalQ(env, erhs), R.evalQ(env, elhs)),
          B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(R.evalQ(env, erhs), R.evalQ(env, elhs)), B.Q.mul(B.Q.mul(B.Q.two(), qs), B.Q.sub(qd, qs)), hs_eq),
          hprod))
      MkVoronoi1D{u, u, hbound}
    case B.OrR{hd_le_s}:
      +d = {1n+d1 : Nat}
      +qd = N.q_of_nat(d)
      +qs = N.q_of_nat(s)
      +me = B.Z.add(u, B.Z.one())
      +hme_q = q_of_z_add(u, B.Z.one())
      +env = {Con{B.Q.of_z(A), Con{qd, Con{B.Q.of_z(u), Con{qs, Con{B.Q.of_z(me), Nil{}}}}}} : R.QEnv()}
      +elhs = R.QExpr.add(
        R.QExpr.sq(R.QExpr.sub(R.QExpr.v(0), R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(4)))),
        R.QExpr.sq(R.QExpr.sub(R.QExpr.v(0), R.QExpr.add(R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(2)), R.QExpr.v(1)))))
      +erhs = R.QExpr.sq(R.QExpr.v(1))
      +hs_le_2d = B.Q.le_rw(qs, qs, N.q_of_nat(Nat.add(d, d)), B.Q.mul(B.Q.two(), qd),
        B.Q.eq_refl(qs), q2d, N.q_of_nat_mono(s, Nat.add(d, d), N.nat_le_of_lt(s, Nat.add(d, d), hlt)))
      +hprod = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), B.Q.sub(B.Q.mul(B.Q.two(), qd), qs)), B.Q.sub(qs, qd),
        B.Q.mul_nonneg(B.Q.two(), B.Q.sub(B.Q.mul(B.Q.two(), qd), qs), B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()),
          B.Q.nonneg_sub_of_le(qs, B.Q.mul(B.Q.two(), qd), hs_le_2d)),
        B.Q.nonneg_sub_of_le(qd, qs, N.q_of_nat_mono(d, s, hd_le_s)))
      +eX0 = R.QExpr.sub(R.QExpr.v(3), R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)))
      +eX = R.QExpr.sub(R.QExpr.v(0), R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(4)))
      +eY0 = R.QExpr.sub(R.QExpr.v(3), R.QExpr.v(1))
      +eY = R.QExpr.sub(R.QExpr.v(0), R.QExpr.add(R.QExpr.mul(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(2)), R.QExpr.v(1)))
      +hs_eq = R.Ring.q_eq_ideal(env, R.QSub{erhs, elhs},
        R.QMul{R.QMul{R.QC{B.Q.two()}, R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{3}}}, R.QSub{R.QV{3}, R.QV{1}}},
        Con{R.EqHyp{R.QNeg{R.QAdd{R.QAdd{eX0, eX}, R.QAdd{eY0, eY}}},
          R.QV{0}, R.QAdd{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QV{3}}, heq2},
        Con{R.EqHyp{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QAdd{eX0, eX}},
          R.QV{4}, R.QAdd{R.QV{2}, R.QC{B.Q.one()}}, hme_q}, Nil{}}}, {==})
      +hbound = B.Q.le_of_nonneg_sub(R.evalQ(env, elhs), R.evalQ(env, erhs),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(),
          B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sub(B.Q.mul(B.Q.two(), qd), qs)), B.Q.sub(qs, qd)),
          B.Q.sub(R.evalQ(env, erhs), R.evalQ(env, elhs)),
          B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(R.evalQ(env, erhs), R.evalQ(env, elhs)),
            B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sub(B.Q.mul(B.Q.two(), qd), qs)), B.Q.sub(qs, qd)), hs_eq),
          hprod))
      MkVoronoi1D{me, u, hbound}

def voronoi_1d.go(+A: B.Z, +d1: Nat, zdr: ZDivRem<A, Nat.add(1n+d1, 1n+d1)>) -> Voronoi1D<A, 1n+d1>:
  match zdr:
    case MkZDivRem{+u, +s, heq, hlt}:
      +d = {1n+d1 : Nat}
      +qd = N.q_of_nat(d)
      +qs = N.q_of_nat(s)
      +q2d = B.Q.eq_trans(N.q_of_nat(Nat.add(d, d)), B.Q.add(qd, qd), B.Q.mul(B.Q.two(), qd),
        N.q_of_nat_add(d, d),
        R.Ring.q_eq({Con{qd, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==}))
      +heq2 = B.Q.eq_trans(B.Q.of_z(A), B.Q.add(B.Q.mul(N.q_of_nat(Nat.add(d, d)), B.Q.of_z(u)), qs),
        B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(u)), qs),
        heq,
        B.Q.add_congr(B.Q.mul(N.q_of_nat(Nat.add(d, d)), B.Q.of_z(u)), B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(u)),
          qs, qs, B.Q.mul_congr(N.q_of_nat(Nat.add(d, d)), B.Q.mul(B.Q.two(), qd), B.Q.of_z(u), B.Q.of_z(u), q2d, B.Q.eq_refl(B.Q.of_z(u))), B.Q.eq_refl(qs)))
      voronoi_1d.split(A, d1, u, s, q2d, heq2, hlt, N.nat_le_total(s, d))

def voronoi_1d(+A: B.Z, +d1: Nat) -> Voronoi1D<A, 1n+d1>:
  +e2d = Equal.cong(Nat, Nat, t => 1n+t, Nat.add(d1, 1n+d1), 1n+Nat.add(d1, d1), N.nat_add_succ_r(d1, d1))
  voronoi_1d.go(A, d1, B.Eq.subst(Nat, t => ZDivRem<A, t>, 1n+(1n+Nat.add(d1, d1)), Nat.add(1n+d1, 1n+d1),
    Equal.sym(Nat, Nat.add(1n+d1, 1n+d1), 1n+(1n+Nat.add(d1, d1)), e2d), z_div_rem(A, 1n+Nat.add(d1, d1))))

# Algebraic identity: (a - q*b)*conj(b) = a*conj(b) - norm_sq(b)*q in HQ
def hq_sub_mul_conj(+ha: B.HQ, +hb: B.HQ, +hq: B.HQ) ->
  B.HQ.eq(B.HQ.mul(B.HQ.sub(ha, B.HQ.mul(hq, hb)), B.HQ.conj(hb)),
          B.HQ.sub(B.HQ.mul(ha, B.HQ.conj(hb)), B.HQ.scale(B.HQ.norm_sq(hb), hq))):
  match ha hb hq:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.HQ{+qw, +qx, +qy, +qz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Con{qw, Con{qx, Con{qy, Con{qz, Nil{}}}}}}}}}}}}} : R.QEnv()}
      +ea = R.HExpr.vars(0, 1, 2, 3)
      +eb = R.HExpr.vars(4, 5, 6, 7)
      +eq = R.HExpr.vars(8, 9, 10, 11)
      R.Ring.h_eq(env,
        R.HExpr.mul(R.HExpr.sub(ea, R.HExpr.mul(eq, eb)), R.HExpr.conj(eb)),
        R.HExpr.sub(R.HExpr.mul(ea, R.HExpr.conj(eb)), R.HExpr.scale(R.HExpr.norm_sq(eb), eq)),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_scale_congr(+s1: B.Q, +s2: B.Q, +h1: B.HQ, +h2: B.HQ, +hs: B.Q.eq(s1, s2), hh: B.HQ.eq(h1, h2)) ->
  B.HQ.eq(B.HQ.scale(s1, h1), B.HQ.scale(s2, h2)):
  match h1 h2 hh:
    case B.HQ{+w1, +x1, +y1, +z1} B.HQ{+w2, +x2, +y2, +z2} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}:
      B.AndIntro{B.Q.mul_congr(s1, s2, w1, w2, hs, hw),
      B.AndIntro{B.Q.mul_congr(s1, s2, x1, x2, hs, hx),
      B.AndIntro{B.Q.mul_congr(s1, s2, y1, y2, hs, hy),
                 B.Q.mul_congr(s1, s2, z1, z2, hs, hz)}}}

def hq_sub_congr(+a1: B.HQ, +a2: B.HQ, +b1: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a1, a2), hb: B.HQ.eq(b1, b2)) ->
  B.HQ.eq(B.HQ.sub(a1, b1), B.HQ.sub(a2, b2)):
  match a1 a2 b1 b2 ha hb:
    case B.HQ{+aw1, +ax1, +ay1, +az1} B.HQ{+aw2, +ax2, +ay2, +az2} B.HQ{+bw1, +bx1, +by1, +bz1} B.HQ{+bw2, +bx2, +by2, +bz2}
         B.AndIntro{haw, B.AndIntro{hax, B.AndIntro{hay, haz}}} B.AndIntro{hbw, B.AndIntro{hbx, B.AndIntro{hby, hbz}}}:
      B.AndIntro{B.Q.sub_congr(aw1, aw2, bw1, bw2, haw, hbw),
      B.AndIntro{B.Q.sub_congr(ax1, ax2, bx1, bx2, hax, hbx),
      B.AndIntro{B.Q.sub_congr(ay1, ay2, by1, by2, hay, hby),
                 B.Q.sub_congr(az1, az2, bz1, bz2, haz, hbz)}}}

def hurw_rem_mul_norm_eq(+a: Hurw, +b: Hurw, +q: Hurw) ->
  B.Q.eq(B.Q.mul(N.q_of_nat(hurw_norm(hurw_sub(a, hurw_mul(q, b)))), N.q_of_nat(hurw_norm(b))),
         B.HQ.norm_sq(B.HQ.sub(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(q))))):
  +r = hurw_sub(a, hurw_mul(q, b))
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +hq = hurw_to_hq(q)
  +hr = hurw_to_hq(r)
  +hr_eq = B.HQ.eq_trans(hr, B.HQ.sub(ha, hurw_to_hq(hurw_mul(q, b))), B.HQ.sub(ha, B.HQ.mul(hq, hb)),
    hurw_to_hq_sub(a, hurw_mul(q, b)),
    hq_sub_congr(ha, ha, hurw_to_hq(hurw_mul(q, b)), B.HQ.mul(hq, hb), B.HQ.eq_refl(ha), hurw_to_hq_mul(q, b)))
  +hx_eq = B.HQ.eq_trans(B.HQ.mul(ha, B.HQ.conj(hb)), B.HQ.mul(ha, hurw_to_hq(hurw_conj(b))), hurw_to_hq(hurw_mul(a, hurw_conj(b))),
    hq_mul_congr(ha, ha, B.HQ.conj(hb), hurw_to_hq(hurw_conj(b)), B.HQ.eq_refl(ha),
      B.HQ.eq_sym(hurw_to_hq(hurw_conj(b)), B.HQ.conj(hb), hurw_to_hq_conj(b))),
    B.HQ.eq_sym(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.mul(ha, hurw_to_hq(hurw_conj(b))), hurw_to_hq_mul(a, hurw_conj(b))))
  +hprod_hq = B.HQ.eq_trans(
    B.HQ.mul(hr, B.HQ.conj(hb)),
    B.HQ.mul(B.HQ.sub(ha, B.HQ.mul(hq, hb)), B.HQ.conj(hb)),
    B.HQ.sub(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hq)),
    hq_mul_congr(hr, B.HQ.sub(ha, B.HQ.mul(hq, hb)), B.HQ.conj(hb), B.HQ.conj(hb), hr_eq, B.HQ.eq_refl(B.HQ.conj(hb))),
    B.HQ.eq_trans(
      B.HQ.mul(B.HQ.sub(ha, B.HQ.mul(hq, hb)), B.HQ.conj(hb)),
      B.HQ.sub(B.HQ.mul(ha, B.HQ.conj(hb)), B.HQ.scale(B.HQ.norm_sq(hb), hq)),
      B.HQ.sub(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hq)),
      hq_sub_mul_conj(ha, hb, hq),
      hq_sub_congr(B.HQ.mul(ha, B.HQ.conj(hb)), hurw_to_hq(hurw_mul(a, hurw_conj(b))),
        B.HQ.scale(B.HQ.norm_sq(hb), hq), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hq),
        hx_eq, hq_scale_congr(B.HQ.norm_sq(hb), N.q_of_nat(hurw_norm(b)), hq, hq,
          B.Q.eq_sym(N.q_of_nat(hurw_norm(b)), B.HQ.norm_sq(hb), hurw_norm_q(b)), B.HQ.eq_refl(hq)))))
  +hlhs = B.Q.eq_trans(
    B.Q.mul(N.q_of_nat(hurw_norm(r)), N.q_of_nat(hurw_norm(b))),
    B.Q.mul(B.HQ.norm_sq(hr), B.HQ.norm_sq(B.HQ.conj(hb))),
    B.HQ.norm_sq(B.HQ.mul(hr, B.HQ.conj(hb))),
    B.Q.mul_congr(N.q_of_nat(hurw_norm(r)), B.HQ.norm_sq(hr), N.q_of_nat(hurw_norm(b)), B.HQ.norm_sq(B.HQ.conj(hb)),
      hurw_norm_q(r),
      B.Q.eq_trans(N.q_of_nat(hurw_norm(b)), B.HQ.norm_sq(hb), B.HQ.norm_sq(B.HQ.conj(hb)),
        hurw_norm_q(b), B.Q.eq_sym(B.HQ.norm_sq(B.HQ.conj(hb)), B.HQ.norm_sq(hb), hq_norm_sq_conj(hb)))),
    B.Q.eq_sym(B.HQ.norm_sq(B.HQ.mul(hr, B.HQ.conj(hb))), B.Q.mul(B.HQ.norm_sq(hr), B.HQ.norm_sq(B.HQ.conj(hb))),
      hq_norm_sq_mul(hr, B.HQ.conj(hb))))
  B.Q.eq_trans(
    B.Q.mul(N.q_of_nat(hurw_norm(r)), N.q_of_nat(hurw_norm(b))),
    B.HQ.norm_sq(B.HQ.mul(hr, B.HQ.conj(hb))),
    B.HQ.norm_sq(B.HQ.sub(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hq))),
    hlhs,
    hq_norm_sq_congr(B.HQ.mul(hr, B.HQ.conj(hb)),
      B.HQ.sub(hurw_to_hq(hurw_mul(a, hurw_conj(b))), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hq)), hprod_hq))

# Exact Lipschitz & Half-Integer lattice points from integer 4-tuples
def hurw_even_pt(m0: B.Z, m1: B.Z, m2: B.Z, +m3: B.Z) -> Hurw:
  Hurw{B.Z.sub(m0, m3), B.Z.sub(m1, m3), B.Z.sub(m2, m3), z_double(m3)}

def hurw_odd_pt(m0: B.Z, m1: B.Z, m2: B.Z, +m3: B.Z) -> Hurw:
  Hurw{B.Z.sub(m0, m3), B.Z.sub(m1, m3), B.Z.sub(m2, m3), B.Z.add(z_double(m3), B.Z.one())}

def hurw_even_pt_hq(+m0: B.Z, +m1: B.Z, +m2: B.Z, +m3: B.Z) ->
  B.HQ.eq(hurw_to_hq(hurw_even_pt(m0, m1, m2, m3)), B.HQ{B.Q.of_z(m0), B.Q.of_z(m1), B.Q.of_z(m2), B.Q.of_z(m3)}):
  +env = {Con{B.Q.of_z(m0), Con{B.Q.of_z(m1), Con{B.Q.of_z(m2), Con{B.Q.of_z(m3),
          Con{B.Q.of_z(B.Z.sub(m0, m3)), Con{B.Q.of_z(B.Z.sub(m1, m3)),
          Con{B.Q.of_z(B.Z.sub(m2, m3)), Con{B.Q.of_z(z_double(m3)), Nil{}}}}}}}}} : R.QEnv()}
  +e0 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QSub{R.QV{0}, R.QV{3}}, q_of_z_sub(m0, m3)} : R.EqHyp<env>}
  +e1 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QSub{R.QV{1}, R.QV{3}}, q_of_z_sub(m1, m3)} : R.EqHyp<env>}
  +e2 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{6}, R.QSub{R.QV{2}, R.QV{3}}, q_of_z_sub(m2, m3)} : R.EqHyp<env>}
  +e3 = {R.EqHyp{R.QC{B.Q.half()}, R.QV{7}, R.QAdd{R.QV{3}, R.QV{3}}, q_of_z_double(m3)} : R.EqHyp<env>}
  R.Ring.h_eq(env, hexpr_hurw(R.QExpr.v(4), R.QExpr.v(5), R.QExpr.v(6), R.QExpr.v(7)), R.HExpr.vars(0, 1, 2, 3),
    Con{e0, Con{e3, Nil{}}}, Con{e1, Con{e3, Nil{}}}, Con{e2, Con{e3, Nil{}}}, Con{e3, Nil{}}, {==}, {==}, {==}, {==})

def hurw_odd_pt_hq(+m0: B.Z, +m1: B.Z, +m2: B.Z, +m3: B.Z) ->
  B.HQ.eq(hurw_to_hq(hurw_odd_pt(m0, m1, m2, m3)),
    B.HQ{B.Q.add(B.Q.of_z(m0), B.Q.half()), B.Q.add(B.Q.of_z(m1), B.Q.half()),
         B.Q.add(B.Q.of_z(m2), B.Q.half()), B.Q.add(B.Q.of_z(m3), B.Q.half())}):
  +env = {Con{B.Q.of_z(m0), Con{B.Q.of_z(m1), Con{B.Q.of_z(m2), Con{B.Q.of_z(m3),
          Con{B.Q.of_z(B.Z.sub(m0, m3)), Con{B.Q.of_z(B.Z.sub(m1, m3)),
          Con{B.Q.of_z(B.Z.sub(m2, m3)), Con{B.Q.of_z(B.Z.add(z_double(m3), B.Z.one())), Nil{}}}}}}}}} : R.QEnv()}
  +e0 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QSub{R.QV{0}, R.QV{3}}, q_of_z_sub(m0, m3)} : R.EqHyp<env>}
  +e1 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{5}, R.QSub{R.QV{1}, R.QV{3}}, q_of_z_sub(m1, m3)} : R.EqHyp<env>}
  +e2 = {R.EqHyp{R.QC{B.Q.one()}, R.QV{6}, R.QSub{R.QV{2}, R.QV{3}}, q_of_z_sub(m2, m3)} : R.EqHyp<env>}
  +e3q = q_of_z_add_r(z_double(m3), B.Z.one(), B.Q.add(B.Q.of_z(m3), B.Q.of_z(m3)), B.Q.one(), q_of_z_double(m3), B.Q.eq_refl(B.Q.one()))
  +e3 = {R.EqHyp{R.QC{B.Q.half()}, R.QV{7}, R.QAdd{R.QAdd{R.QV{3}, R.QV{3}}, R.QC{B.Q.one()}}, e3q} : R.EqHyp<env>}
  +erhs = {R.HExpr{R.QAdd{R.QV{0}, R.QC{B.Q.half()}}, R.QAdd{R.QV{1}, R.QC{B.Q.half()}},
                  R.QAdd{R.QV{2}, R.QC{B.Q.half()}}, R.QAdd{R.QV{3}, R.QC{B.Q.half()}}} : R.HExpr}
  R.Ring.h_eq(env, hexpr_hurw(R.QExpr.v(4), R.QExpr.v(5), R.QExpr.v(6), R.QExpr.v(7)), erhs,
    Con{e0, Con{e3, Nil{}}}, Con{e1, Con{e3, Nil{}}}, Con{e2, Con{e3, Nil{}}}, Con{e3, Nil{}}, {==}, {==}, {==}, {==})

# 4 * (x_t - d * m_t)^2 = (A_t - 2*d*m_t)^2 when 2 * x_t = A_t
def four_sq_even(+x: B.Q, +A: B.Q, +qd: B.Q, +qm: B.Q, h2x: B.Q.eq(B.Q.mul(B.Q.two(), x), A)) ->
  B.Q.eq(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(x, B.Q.mul(qd, qm)))),
         B.Q.sq(B.Q.sub(A, B.Q.mul(B.Q.mul(B.Q.two(), qd), qm)))):
  +env = {Con{x, Con{A, Con{qd, Con{qm, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QSub{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}})},
    R.QExpr.sq(R.QSub{R.QV{1}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}}}),
    Con{R.EqHyp{R.QSub{R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{2}, R.QV{3}}}},
      R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}, h2x}, Nil{}}, {==})

# 4 * (x_t - d * (m_t + 1/2))^2 = (A_t - (2*d*m_t + d))^2 when 2 * x_t = A_t
def four_sq_odd(+x: B.Q, +A: B.Q, +qd: B.Q, +qm: B.Q, h2x: B.Q.eq(B.Q.mul(B.Q.two(), x), A)) ->
  B.Q.eq(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(x, B.Q.mul(qd, B.Q.add(qm, B.Q.half()))))),
         B.Q.sq(B.Q.sub(A, B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), qm), qd)))):
  +env = {Con{x, Con{A, Con{qd, Con{qm, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env,
    R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QSub{R.QV{0}, R.QMul{R.QV{2}, R.QAdd{R.QV{3}, R.QC{B.Q.half()}}}})},
    R.QExpr.sq(R.QSub{R.QV{1}, R.QAdd{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}}, R.QV{2}}}),
    Con{R.EqHyp{R.QSub{R.QAdd{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}},
      R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{2}, R.QV{3}}}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}}},
      R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}, h2x}, Nil{}}, {==})

def q_double_hurw_coord(+k: B.Z, +k3: B.Z) ->
  B.Q.eq(B.Q.mul(B.Q.two(), B.Q.add(B.Q.of_z(k), B.Q.mul(B.Q.half(), B.Q.of_z(k3)))),
         B.Q.of_z(B.Z.add(z_double(k), k3))):
  +e1 = q_of_z_add_r(z_double(k), k3, B.Q.add(B.Q.of_z(k), B.Q.of_z(k)), B.Q.of_z(k3), q_of_z_double(k), B.Q.eq_refl(B.Q.of_z(k3)))
  +env = {Con{B.Q.of_z(k), Con{B.Q.of_z(k3), Con{B.Q.of_z(B.Z.add(z_double(k), k3)), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QV{0}, R.QMul{R.QC{B.Q.half()}, R.QV{1}}}}, R.QV{2},
    Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{2}, R.QAdd{R.QAdd{R.QV{0}, R.QV{0}}, R.QV{1}}, e1}, Nil{}}, {==})

def q_double_hurw_z(+k3: B.Z) ->
  B.Q.eq(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.half(), B.Q.of_z(k3))), B.Q.of_z(k3)):
  R.Ring.q_eq({Con{B.Q.of_z(k3), Nil{}} : R.QEnv()}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.half()}, R.QV{0}}}, R.QV{0}, {==})

def four_norm_sq_dist(+w: B.Q, +x: B.Q, +y: B.Q, +z: B.Q) ->
  B.Q.eq(B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ{w, x, y, z})),
         B.Q.add(B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(w)), B.Q.mul(B.Q.four(), B.Q.sq(x))),
                 B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(y)), B.Q.mul(B.Q.four(), B.Q.sq(z))))):
  +env = {Con{w, Con{x, Con{y, Con{z, Nil{}}}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q.four()}, R.HExpr.norm_sq(R.HExpr.vars(0, 1, 2, 3))},
    R.QAdd{R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{1})}},
           R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{2})}, R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{3})}}}, {==})

# Right Euclidean Division Record & Theorem: `a = q*b + r` with `N(r) < N(b)` (and sharp `2*N(r) <= N(b)`)
type HurwRightDiv<-a: Hurw, -b: Hurw> is Data:
  MkHurwRightDiv{
    q: Hurw,
    r: Hurw,
    heq: hurw_eq(a, hurw_add(hurw_mul(q, b), r)),
    hlt: N.NatLt(hurw_norm(r), hurw_norm(b))
  }

def hq_add_sub_cancel(+ha: B.HQ, +ht: B.HQ) -> B.HQ.eq(ha, B.HQ.add(ht, B.HQ.sub(ha, ht))):
  match ha ht:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+tw, +tx, +ty, +tz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{tw, Con{tx, Con{ty, Con{tz, Nil{}}}}}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.vars(0, 1, 2, 3), R.HExpr.add(R.HExpr.vars(4, 5, 6, 7), R.HExpr.sub(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7))),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hurw_add_sub_cancel(+a: Hurw, +t: Hurw) -> hurw_eq(a, hurw_add(t, hurw_sub(a, t))):
  +ha = hurw_to_hq(a)
  +ht = hurw_to_hq(t)
  +h1 = B.HQ.eq_trans(hurw_to_hq(hurw_add(t, hurw_sub(a, t))), B.HQ.add(ht, hurw_to_hq(hurw_sub(a, t))), B.HQ.add(ht, B.HQ.sub(ha, ht)),
    hurw_to_hq_add(t, hurw_sub(a, t)), hq_add_congr(ht, ht, hurw_to_hq(hurw_sub(a, t)), B.HQ.sub(ha, ht), B.HQ.eq_refl(ht), hurw_to_hq_sub(a, t)))
  hq_eq_to_hurw(a, hurw_add(t, hurw_sub(a, t)),
    B.HQ.eq_trans(ha, B.HQ.add(ht, B.HQ.sub(ha, ht)), hurw_to_hq(hurw_add(t, hurw_sub(a, t))),
      hq_add_sub_cancel(ha, ht), B.HQ.eq_sym(hurw_to_hq(hurw_add(t, hurw_sub(a, t))), B.HQ.add(ht, B.HQ.sub(ha, ht)), h1)))

def nat_lt_of_4nd_sum(+nr: Nat, +ns: Nat, +d1: Nat,
  hle_nr: N.NatLe(nr, ns),
  hsum: B.Q.le(B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(nr), N.q_of_nat(1n+d1))),
                       B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(ns), N.q_of_nat(1n+d1)))),
               B.Q.mul(B.Q.four(), B.Q.sq(N.q_of_nat(1n+d1))))) -> N.NatLt(nr, 1n+d1):
  +d = {1n+d1 : Nat}
  +qd = N.q_of_nat(d)
  +qnr = N.q_of_nat(nr)
  +qns = N.q_of_nat(ns)
  +hd_pos = N.q_of_nat_succ_pos(d1)
  +h4d_pos = B.Q.pos_mul_pos(B.Q.four(), qd, B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}), hd_pos)
  +h8d_pos = B.Q.pos_mul_pos(B.Q.two(), B.Q.mul(B.Q.four(), qd), B.Q.pos_two(), h4d_pos)
  +hd2_pos = B.Q.pos_mul_pos(qd, qd, hd_pos, hd_pos)
  +h4d2_pos = B.Q.pos_mul_pos(B.Q.four(), B.Q.sq(qd), B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}), hd2_pos)
  +env = {Con{qnr, Con{qns, Con{qd, Nil{}}}} : R.QEnv()}
  +hl1 = {R.LeHyp{R.QMul{R.QC{B.Q.four()}, R.QV{2}}, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(B.Q.four(), qd), h4d_pos),
    R.QV{0}, R.QV{1}, N.q_of_nat_mono(nr, ns, hle_nr)} : R.LeHyp<env>}
  +hl2 = {R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(),
    R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{0}, R.QV{2}}}, R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{1}, R.QV{2}}}},
    R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{2})}, hsum} : R.LeHyp<env>}
  +hlt_pos = R.LtHyp.pos_expr(env, R.QMul{R.QC{B.Q.four()}, R.QExpr.sq(R.QV{2})}, h4d2_pos)
  +hlt_scaled = R.Ring.q_lt_farkas(env,
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}}, R.QV{0}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}}, R.QV{2}},
    hlt_pos, B.Q.zero(), B.Q.nonneg_zero(), Con{hl1, Con{hl2, Nil{}}}, Nil{}, Nil{}, {==})
  +hdiff_pos = B.Q.pos_sub_of_lt(
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), qnr),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), qd), hlt_scaled)
  +hfact = R.Ring.q_eq(env,
    R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}}, R.QV{2}},
           R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}}, R.QV{0}}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}}, R.QSub{R.QV{2}, R.QV{0}}}, {==})
  +hmp = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.sub(B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), qd), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), qnr)),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), B.Q.sub(qd, qnr)),
    B.Q.eq_refl(B.Q.zero()), hfact, hdiff_pos)
  +h8d_eq = B.Q.eq_trans(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), N.q_of_nat(N.nat_mul(8n, d)), N.q_of_nat(N.nat_mul(8n, d)),
    B.Q.eq_trans(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), B.Q.mul(N.q_of_nat(8n), qd), N.q_of_nat(N.nat_mul(8n, d)),
      R.Ring.q_eq({Con{qd, Nil{}} : R.QEnv()}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}, R.QMul{R.QC{N.q_of_nat(8n)}, R.QV{0}}, {==}),
      B.Q.eq_sym(N.q_of_nat(N.nat_mul(8n, d)), B.Q.mul(N.q_of_nat(8n), qd), N.q_of_nat_mul(8n, d))),
    B.Q.eq_refl(N.q_of_nat(N.nat_mul(8n, d))))
  +h8d_ge1 = N.nat_mul_ge1(8n, d, B.ExIntro{7n, {==}}, B.ExIntro{d1, {==}})
  +hinv_pos = N.q_inv_nat_pos(N.nat_mul(8n, d), h8d_ge1)
  +hinv_mul = N.q_of_nat_mul_inv(N.nat_mul(8n, d), h8d_ge1)
  +hsub_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(N.q_inv_nat(N.nat_mul(8n, d)), B.Q.mul(N.q_of_nat(N.nat_mul(8n, d)), B.Q.sub(qd, qnr))),
    B.Q.sub(qd, qnr), B.Q.eq_refl(B.Q.zero()),
    R.Ring.q_eq_ideal({Con{N.q_of_nat(N.nat_mul(8n, d)), Con{N.q_inv_nat(N.nat_mul(8n, d)), Con{B.Q.sub(qd, qnr), Nil{}}}} : R.QEnv()},
      R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QV{2}}}, R.QV{2},
      Con{R.EqHyp{R.QV{2}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, hinv_mul}, Nil{}}, {==}),
    B.Q.pos_mul_pos(N.q_inv_nat(N.nat_mul(8n, d)), B.Q.mul(N.q_of_nat(N.nat_mul(8n, d)), B.Q.sub(qd, qnr)), hinv_pos,
      B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), B.Q.sub(qd, qnr)),
        B.Q.mul(N.q_of_nat(N.nat_mul(8n, d)), B.Q.sub(qd, qnr)), B.Q.eq_refl(B.Q.zero()),
        B.Q.mul_congr(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.four(), qd)), N.q_of_nat(N.nat_mul(8n, d)), B.Q.sub(qd, qnr), B.Q.sub(qd, qnr), h8d_eq, B.Q.eq_refl(B.Q.sub(qd, qnr))), hmp)))
  q_of_nat_lt_reflect(nr, d, B.Q.lt_of_pos_sub(qnr, qd, hsub_pos))

def hurw_right_div.pick(+a: Hurw, +b: Hurw, +d1: Nat, +qe: Hurw, +qo: Hurw,
  hdb: {hurw_norm(b) == 1n+d1 : Nat},
  hsum_eo: B.Q.le(
    B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(hurw_sub(a, hurw_mul(qe, b)))), N.q_of_nat(1n+d1))),
            B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(hurw_sub(a, hurw_mul(qo, b)))), N.q_of_nat(1n+d1)))),
    B.Q.mul(B.Q.four(), B.Q.sq(N.q_of_nat(1n+d1)))),
  cmp: B.POr<&2, &2, N.NatLe(hurw_norm(hurw_sub(a, hurw_mul(qe, b))), hurw_norm(hurw_sub(a, hurw_mul(qo, b)))),
                     N.NatLe(hurw_norm(hurw_sub(a, hurw_mul(qo, b))), hurw_norm(hurw_sub(a, hurw_mul(qe, b))))>) -> HurwRightDiv<a, b>:
  match cmp:
    case B.OrL{hle_eo}:
      +re = hurw_sub(a, hurw_mul(qe, b))
      +ro = hurw_sub(a, hurw_mul(qo, b))
      +hlt_d = nat_lt_of_4nd_sum(hurw_norm(re), hurw_norm(ro), d1, hle_eo, hsum_eo)
      MkHurwRightDiv{qe, re, hurw_add_sub_cancel(a, hurw_mul(qe, b)),
        N.nat_lt_rew_r(hurw_norm(re), 1n+d1, hurw_norm(b), Equal.sym(Nat, hurw_norm(b), 1n+d1, hdb), hlt_d)}
    case B.OrR{hle_oe}:
      +d = {1n+d1 : Nat}
      +qd = N.q_of_nat(d)
      +re = hurw_sub(a, hurw_mul(qe, b))
      +ro = hurw_sub(a, hurw_mul(qo, b))
      +hsum_oe = B.Q.le_rw(
        B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd))),
        B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd))),
        B.Q.mul(B.Q.four(), B.Q.sq(qd)), B.Q.mul(B.Q.four(), B.Q.sq(qd)),
        B.Q.add_comm(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd))),
        B.Q.eq_refl(B.Q.mul(B.Q.four(), B.Q.sq(qd))), hsum_eo)
      +hlt_d = nat_lt_of_4nd_sum(hurw_norm(ro), hurw_norm(re), d1, hle_oe, hsum_oe)
      MkHurwRightDiv{qo, ro, hurw_add_sub_cancel(a, hurw_mul(qo, b)),
        N.nat_lt_rew_r(hurw_norm(ro), d, hurw_norm(b), Equal.sym(Nat, hurw_norm(b), d, hdb), hlt_d)}

def hurw_right_div.unpack(+a: Hurw, +b: Hurw, +d1: Nat,
  +x0: B.Z, +x1: B.Z, +x2: B.Z, +x3: B.Z,
  +hx_eq: {hurw_mul(a, hurw_conj(b)) == Hurw{x0, x1, x2, x3} : Hurw},
  +hdb: {hurw_norm(b) == 1n+d1 : Nat},
  v0: Voronoi1D<B.Z.add(z_double(x0), x3), 1n+d1>,
  v1: Voronoi1D<B.Z.add(z_double(x1), x3), 1n+d1>,
  v2: Voronoi1D<B.Z.add(z_double(x2), x3), 1n+d1>,
  v3: Voronoi1D<x3, 1n+d1>) -> HurwRightDiv<a, b>:
  match v0 v1 v2 v3:
    case MkVoronoi1D{+me0, +mo0, hb0} MkVoronoi1D{+me1, +mo1, hb1} MkVoronoi1D{+me2, +mo2, hb2} MkVoronoi1D{+me3, +mo3, hb3}:
      +d = {1n+d1 : Nat}
      +qd = N.q_of_nat(d)
      +x = {Hurw{x0, x1, x2, x3} : Hurw}
      +A0 = B.Z.add(z_double(x0), x3)
      +A1 = B.Z.add(z_double(x1), x3)
      +A2 = B.Z.add(z_double(x2), x3)
      +A3 = x3
      +qe = hurw_even_pt(me0, me1, me2, me3)
      +qo = hurw_odd_pt(mo0, mo1, mo2, mo3)
      +re = hurw_sub(a, hurw_mul(qe, b))
      +ro = hurw_sub(a, hurw_mul(qo, b))
      +hx = hurw_to_hq(x)
      +xw = B.HQ.w(hx)
      +xx = B.HQ.x(hx)
      +xy = B.HQ.y(hx)
      +xz = B.HQ.z(hx)
      +h2x0 = q_double_hurw_coord(x0, x3)
      +h2x1 = q_double_hurw_coord(x1, x3)
      +h2x2 = q_double_hurw_coord(x2, x3)
      +h2x3 = q_double_hurw_z(x3)
      +hrem_e = B.Eq.subst(Hurw, t => B.Q.eq(B.Q.mul(N.q_of_nat(hurw_norm(re)), N.q_of_nat(hurw_norm(b))),
        B.HQ.norm_sq(B.HQ.sub(hurw_to_hq(t), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qe))))),
        hurw_mul(a, hurw_conj(b)), x, hx_eq, hurw_rem_mul_norm_eq(a, b, qe))
      +hrem_o = B.Eq.subst(Hurw, t => B.Q.eq(B.Q.mul(N.q_of_nat(hurw_norm(ro)), N.q_of_nat(hurw_norm(b))),
        B.HQ.norm_sq(B.HQ.sub(hurw_to_hq(t), B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qo))))),
        hurw_mul(a, hurw_conj(b)), x, hx_eq, hurw_rem_mul_norm_eq(a, b, qo))
      # Connect 4 * N(re) * d to sum_t (A_t - 2*d*me_t)^2
      +hqe_diff = hq_sub_congr(hx, hx,
        B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qe)),
        B.HQ.scale(qd, B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)}),
        B.HQ.eq_refl(hx),
        hq_scale_congr(N.q_of_nat(hurw_norm(b)), qd, hurw_to_hq(qe), B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)},
          N.q_of_nat_congr(hurw_norm(b), d, hdb), hurw_even_pt_hq(me0, me1, me2, me3)))
      +h4e_step = B.Q.eq_trans(
        B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)),
        B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), N.q_of_nat(hurw_norm(b)))),
        B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)})))),
        B.Q.mul_congr_r(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd), B.Q.mul(N.q_of_nat(hurw_norm(re)), N.q_of_nat(hurw_norm(b))),
          B.Q.mul_congr_r(N.q_of_nat(hurw_norm(re)), qd, N.q_of_nat(hurw_norm(b)), B.Q.eq_sym(N.q_of_nat(hurw_norm(b)), qd, N.q_of_nat_congr(hurw_norm(b), d, hdb)))),
        B.Q.mul_congr_r(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), N.q_of_nat(hurw_norm(b))),
          B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)}))),
          B.Q.eq_trans(B.Q.mul(N.q_of_nat(hurw_norm(re)), N.q_of_nat(hurw_norm(b))),
            B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qe)))),
            B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)}))),
            hrem_e,
            hq_norm_sq_congr(B.HQ.sub(hx, B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qe))),
              B.HQ.sub(hx, B.HQ.scale(qd, B.HQ{B.Q.of_z(me0), B.Q.of_z(me1), B.Q.of_z(me2), B.Q.of_z(me3)})), hqe_diff))))
      +e0 = B.Q.sq(B.Q.sub(B.Q.of_z(A0), B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(me0))))
      +e1 = B.Q.sq(B.Q.sub(B.Q.of_z(A1), B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(me1))))
      +e2 = B.Q.sq(B.Q.sub(B.Q.of_z(A2), B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(me2))))
      +e3 = B.Q.sq(B.Q.sub(B.Q.of_z(A3), B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(me3))))
      +h4e = B.Q.eq_trans(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)),
        B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ{B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))), B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1))),
          B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))), B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3)))})),
        B.Q.add(B.Q.add(e0, e1), B.Q.add(e2, e3)),
        h4e_step,
        B.Q.eq_trans(
          B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ{B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))), B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1))),
            B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))), B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3)))})),
          B.Q.add(B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))))),
                          B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1)))))),
                  B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))))),
                          B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3))))))),
          B.Q.add(B.Q.add(e0, e1), B.Q.add(e2, e3)),
          four_norm_sq_dist(B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))), B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1))),
            B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))), B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3)))),
          B.Q.add_congr(
            B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))))), B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1)))))),
            B.Q.add(e0, e1),
            B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))))), B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3)))))),
            B.Q.add(e2, e3),
            B.Q.add_congr(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.of_z(me0))))), e0,
              B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.of_z(me1))))), e1,
              four_sq_even(xw, B.Q.of_z(A0), qd, B.Q.of_z(me0), h2x0), four_sq_even(xx, B.Q.of_z(A1), qd, B.Q.of_z(me1), h2x1)),
            B.Q.add_congr(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.of_z(me2))))), e2,
              B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.of_z(me3))))), e3,
              four_sq_even(xy, B.Q.of_z(A2), qd, B.Q.of_z(me2), h2x2), four_sq_even(xz, B.Q.of_z(A3), qd, B.Q.of_z(me3), h2x3)))))
      # Connect 4 * N(ro) * d to sum_t (A_t - (2*d*mo_t + d))^2
      +hqo_rhs = {B.HQ{B.Q.add(B.Q.of_z(mo0), B.Q.half()), B.Q.add(B.Q.of_z(mo1), B.Q.half()),
                      B.Q.add(B.Q.of_z(mo2), B.Q.half()), B.Q.add(B.Q.of_z(mo3), B.Q.half())} : B.HQ}
      +hqo_diff = hq_sub_congr(hx, hx,
        B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qo)), B.HQ.scale(qd, hqo_rhs),
        B.HQ.eq_refl(hx),
        hq_scale_congr(N.q_of_nat(hurw_norm(b)), qd, hurw_to_hq(qo), hqo_rhs,
          N.q_of_nat_congr(hurw_norm(b), d, hdb), hurw_odd_pt_hq(mo0, mo1, mo2, mo3)))
      +h4o_step = B.Q.eq_trans(
        B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd)),
        B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), N.q_of_nat(hurw_norm(b)))),
        B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, hqo_rhs)))),
        B.Q.mul_congr_r(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd), B.Q.mul(N.q_of_nat(hurw_norm(ro)), N.q_of_nat(hurw_norm(b))),
          B.Q.mul_congr_r(N.q_of_nat(hurw_norm(ro)), qd, N.q_of_nat(hurw_norm(b)), B.Q.eq_sym(N.q_of_nat(hurw_norm(b)), qd, N.q_of_nat_congr(hurw_norm(b), d, hdb)))),
        B.Q.mul_congr_r(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), N.q_of_nat(hurw_norm(b))),
          B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, hqo_rhs))),
          B.Q.eq_trans(B.Q.mul(N.q_of_nat(hurw_norm(ro)), N.q_of_nat(hurw_norm(b))),
            B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qo)))),
            B.HQ.norm_sq(B.HQ.sub(hx, B.HQ.scale(qd, hqo_rhs))),
            hrem_o,
            hq_norm_sq_congr(B.HQ.sub(hx, B.HQ.scale(N.q_of_nat(hurw_norm(b)), hurw_to_hq(qo))),
              B.HQ.sub(hx, B.HQ.scale(qd, hqo_rhs)), hqo_diff))))
      +o0 = B.Q.sq(B.Q.sub(B.Q.of_z(A0), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(mo0)), qd)))
      +o1 = B.Q.sq(B.Q.sub(B.Q.of_z(A1), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(mo1)), qd)))
      +o2 = B.Q.sq(B.Q.sub(B.Q.of_z(A2), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(mo2)), qd)))
      +o3 = B.Q.sq(B.Q.sub(B.Q.of_z(A3), B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), qd), B.Q.of_z(mo3)), qd)))
      +h4o = B.Q.eq_trans(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd)),
        B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ{B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))),
          B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half()))),
          B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))),
          B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half())))})),
        B.Q.add(B.Q.add(o0, o1), B.Q.add(o2, o3)),
        h4o_step,
        B.Q.eq_trans(
          B.Q.mul(B.Q.four(), B.HQ.norm_sq(B.HQ{B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))),
            B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half()))),
            B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))),
            B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half())))})),
          B.Q.add(B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))))),
                          B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half())))))),
                  B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))))),
                          B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half()))))))),
          B.Q.add(B.Q.add(o0, o1), B.Q.add(o2, o3)),
          four_norm_sq_dist(B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))),
            B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half()))),
            B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))),
            B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half())))),
          B.Q.add_congr(
            B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))))),
                    B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half())))))),
            B.Q.add(o0, o1),
            B.Q.add(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))))),
                    B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half())))))),
            B.Q.add(o2, o3),
            B.Q.add_congr(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xw, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo0), B.Q.half()))))), o0,
              B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xx, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo1), B.Q.half()))))), o1,
              four_sq_odd(xw, B.Q.of_z(A0), qd, B.Q.of_z(mo0), h2x0), four_sq_odd(xx, B.Q.of_z(A1), qd, B.Q.of_z(mo1), h2x1)),
            B.Q.add_congr(B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xy, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo2), B.Q.half()))))), o2,
              B.Q.mul(B.Q.four(), B.Q.sq(B.Q.sub(xz, B.Q.mul(qd, B.Q.add(B.Q.of_z(mo3), B.Q.half()))))), o3,
              four_sq_odd(xy, B.Q.of_z(A2), qd, B.Q.of_z(mo2), h2x2), four_sq_odd(xz, B.Q.of_z(A3), qd, B.Q.of_z(mo3), h2x3)))))
      # Sum the four Voronoi inequalities: 4*N(re)*d + 4*N(ro)*d <= 4*d^2
      +hsum_raw = B.Q.le_add_le(B.Q.add(B.Q.add(e0, o0), B.Q.add(e1, o1)), B.Q.add(B.Q.sq(qd), B.Q.sq(qd)),
        B.Q.add(B.Q.add(e2, o2), B.Q.add(e3, o3)), B.Q.add(B.Q.sq(qd), B.Q.sq(qd)),
        B.Q.le_add_le(B.Q.add(e0, o0), B.Q.sq(qd), B.Q.add(e1, o1), B.Q.sq(qd), hb0, hb1),
        B.Q.le_add_le(B.Q.add(e2, o2), B.Q.sq(qd), B.Q.add(e3, o3), B.Q.sq(qd), hb2, hb3))
      +senv = {Con{e0, Con{e1, Con{e2, Con{e3, Con{o0, Con{o1, Con{o2, Con{o3, Con{B.Q.sq(qd), Nil{}}}}}}}}}} : R.QEnv()}
      +hlhs_rearr = R.Ring.q_eq(senv,
        R.QAdd{R.QAdd{R.QAdd{R.QV{0}, R.QV{4}}, R.QAdd{R.QV{1}, R.QV{5}}}, R.QAdd{R.QAdd{R.QV{2}, R.QV{6}}, R.QAdd{R.QV{3}, R.QV{7}}}},
        R.QAdd{R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}}, R.QAdd{R.QAdd{R.QV{4}, R.QV{5}}, R.QAdd{R.QV{6}, R.QV{7}}}}, {==})
      +hrhs_rearr = R.Ring.q_eq(senv,
        R.QAdd{R.QAdd{R.QV{8}, R.QV{8}}, R.QAdd{R.QV{8}, R.QV{8}}},
        R.QMul{R.QC{B.Q.four()}, R.QV{8}}, {==})
      +hsum_eo = B.Q.le_rw(
        B.Q.add(B.Q.add(B.Q.add(e0, o0), B.Q.add(e1, o1)), B.Q.add(B.Q.add(e2, o2), B.Q.add(e3, o3))),
        B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd))),
        B.Q.add(B.Q.add(B.Q.sq(qd), B.Q.sq(qd)), B.Q.add(B.Q.sq(qd), B.Q.sq(qd))),
        B.Q.mul(B.Q.four(), B.Q.sq(qd)),
        B.Q.eq_trans(
          B.Q.add(B.Q.add(B.Q.add(e0, o0), B.Q.add(e1, o1)), B.Q.add(B.Q.add(e2, o2), B.Q.add(e3, o3))),
          B.Q.add(B.Q.add(B.Q.add(e0, e1), B.Q.add(e2, e3)), B.Q.add(B.Q.add(o0, o1), B.Q.add(o2, o3))),
          B.Q.add(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd))),
          hlhs_rearr,
          B.Q.add_congr(B.Q.add(B.Q.add(e0, e1), B.Q.add(e2, e3)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)),
            B.Q.add(B.Q.add(o0, o1), B.Q.add(o2, o3)), B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd)),
            B.Q.eq_sym(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(re)), qd)), B.Q.add(B.Q.add(e0, e1), B.Q.add(e2, e3)), h4e),
            B.Q.eq_sym(B.Q.mul(B.Q.four(), B.Q.mul(N.q_of_nat(hurw_norm(ro)), qd)), B.Q.add(B.Q.add(o0, o1), B.Q.add(o2, o3)), h4o))),
        hrhs_rearr, hsum_raw)
      hurw_right_div.pick(a, b, d1, qe, qo, hdb, hsum_eo, N.nat_le_total(hurw_norm(re), hurw_norm(ro)))

def hurw_right_div.split_x(+a: Hurw, +b: Hurw, +d1: Nat, x: Hurw,
  hx_eq: {hurw_mul(a, hurw_conj(b)) == x : Hurw}, hdb: {hurw_norm(b) == 1n+d1 : Nat}) -> HurwRightDiv<a, b>:
  match x hx_eq:
    case Hurw{+x0, +x1, +x2, +x3} hx_eq:
      hurw_right_div.unpack(a, b, d1, x0, x1, x2, x3, hx_eq, hdb,
        voronoi_1d(B.Z.add(z_double(x0), x3), d1),
        voronoi_1d(B.Z.add(z_double(x1), x3), d1),
        voronoi_1d(B.Z.add(z_double(x2), x3), d1),
        voronoi_1d(x3, d1))

def hurw_right_div.core(+a: Hurw, +b: Hurw, +d1: Nat, hdb: {hurw_norm(b) == 1n+d1 : Nat}) -> HurwRightDiv<a, b>:
  hurw_right_div.split_x(a, b, d1, hurw_mul(a, hurw_conj(b)), {==}, hdb)

def hurw_right_div.go(+a: Hurw, +b: Hurw, +nb: Nat, hnb: {hurw_norm(b) == nb : Nat}, hpos: N.NatLe(1n, nb)) -> HurwRightDiv<a, b>:
  match nb hnb hpos:
    case 0n _ h0: B.Empty.elim(HurwRightDiv<a, b>, N.nat_ge1_zero_elim(h0))
    case 1n+d1 hd _: hurw_right_div.core(a, b, d1, hd)

# THEOREM 2A (CONSTRUCTIVE RIGHT EUCLIDEAN DIVISION ON H):
def hurw_right_div(+a: Hurw, +b: Hurw, hpos: N.NatLe(1n, hurw_norm(b))) -> HurwRightDiv<a, b>:
  hurw_right_div.go(a, b, hurw_norm(b), {==}, hpos)

# Left Euclidean Division Record & Theorem: `a = b*q + r` with `N(r) < N(b)` (via conjugation!)
type HurwLeftDiv<-a: Hurw, -b: Hurw> is Data:
  MkHurwLeftDiv{
    q: Hurw,
    r: Hurw,
    heq: hurw_eq(a, hurw_add(hurw_mul(b, q), r)),
    hlt: N.NatLt(hurw_norm(r), hurw_norm(b))
  }

def hurw_conj_congr(+a: Hurw, +b: Hurw, h: hurw_eq(a, b)) -> hurw_eq(hurw_conj(a), hurw_conj(b)):
  hq_eq_to_hurw(hurw_conj(a), hurw_conj(b),
    B.HQ.eq_trans(hurw_to_hq(hurw_conj(a)), B.HQ.conj(hurw_to_hq(a)), hurw_to_hq(hurw_conj(b)),
      hurw_to_hq_conj(a),
      B.HQ.eq_trans(B.HQ.conj(hurw_to_hq(a)), B.HQ.conj(hurw_to_hq(b)), hurw_to_hq(hurw_conj(b)),
        hq_conj_congr(hurw_to_hq(a), hurw_to_hq(b), hurw_eq_to_hq(a, b, h)),
        B.HQ.eq_sym(hurw_to_hq(hurw_conj(b)), B.HQ.conj(hurw_to_hq(b)), hurw_to_hq_conj(b)))))

def hurw_left_div.of_right(+a: Hurw, +b: Hurw, rd: HurwRightDiv<hurw_conj(a), hurw_conj(b)>) -> HurwLeftDiv<a, b>:
  match rd:
    case MkHurwRightDiv{+q1, +r1, heq1, hlt1}:
      +q = hurw_conj(q1)
      +r = hurw_conj(r1)
      +hc = hurw_conj_congr(hurw_conj(a), hurw_add(hurw_mul(q1, hurw_conj(b)), r1), heq1)
      +hstep1 = hurw_eq_trans(a, hurw_conj(hurw_conj(a)), hurw_conj(hurw_add(hurw_mul(q1, hurw_conj(b)), r1)),
        hurw_eq_sym(hurw_conj(hurw_conj(a)), a, hurw_conj_conj(a)), hc)
      +hstep2 = hurw_eq_trans(hurw_conj(hurw_add(hurw_mul(q1, hurw_conj(b)), r1)),
        hurw_add(hurw_conj(hurw_mul(q1, hurw_conj(b))), r),
        hurw_add(hurw_mul(b, q), r),
        hurw_conj_add(hurw_mul(q1, hurw_conj(b)), r1),
        hurw_add_congr(hurw_conj(hurw_mul(q1, hurw_conj(b))), hurw_mul(b, q), r, r,
          hurw_eq_trans(hurw_conj(hurw_mul(q1, hurw_conj(b))), hurw_mul(hurw_conj(hurw_conj(b)), q), hurw_mul(b, q),
            hurw_conj_mul(q1, hurw_conj(b)),
            hurw_mul_congr(hurw_conj(hurw_conj(b)), b, q, q, hurw_conj_conj(b), hurw_eq_refl(q))),
          hurw_eq_refl(r)))
      +hlt = B.Eq.subst(Nat, t => N.NatLt(t, hurw_norm(b)), hurw_norm(r1), hurw_norm(r),
        Equal.sym(Nat, hurw_norm(r), hurw_norm(r1), hurw_norm_conj(r1)),
        N.nat_lt_rew_r(hurw_norm(r1), hurw_norm(hurw_conj(b)), hurw_norm(b), hurw_norm_conj(b), hlt1))
      MkHurwLeftDiv{q, r, hurw_eq_trans(a, hurw_conj(hurw_add(hurw_mul(q1, hurw_conj(b)), r1)), hurw_add(hurw_mul(b, q), r), hstep1, hstep2), hlt}

# THEOREM 2B (CONSTRUCTIVE LEFT EUCLIDEAN DIVISION ON H):
def hurw_left_div(+a: Hurw, +b: Hurw, hpos: N.NatLe(1n, hurw_norm(b))) -> HurwLeftDiv<a, b>:
  +hpos_c = N.nat_le_rew_r(1n, hurw_norm(b), hurw_norm(hurw_conj(b)),
    Equal.sym(Nat, hurw_norm(hurw_conj(b)), hurw_norm(b), hurw_norm_conj(b)), hpos)
  hurw_left_div.of_right(a, b, hurw_right_div(hurw_conj(a), hurw_conj(b), hpos_c))

# ----------------------------------------------------------------------------
# 3. Constructive Right Euclidean Bezout GCD (`hurw_right_gcd`)
# ----------------------------------------------------------------------------

type HurwRightGcd<-a: Hurw, -b: Hurw> is Data:
  MkHurwRightGcd{
    g: Hurw,
    u: Hurw,
    v: Hurw,
    qa: Hurw,
    qb: Hurw,
    hbezout: hurw_eq(g, hurw_add(hurw_mul(u, a), hurw_mul(v, b))),
    hdiv_a: hurw_eq(a, hurw_mul(qa, g)),
    hdiv_b: hurw_eq(b, hurw_mul(qb, g))
  }

def hq_add_zero_r(+ha: B.HQ) -> B.HQ.eq(B.HQ.add(ha, B.HQ.zero()), ha):
  match ha:
    case B.HQ{+aw, +ax, +ay, +az}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Nil{}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.add(R.HExpr.vars(0, 1, 2, 3), R.HExpr.zero()), R.HExpr.vars(0, 1, 2, 3),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hq_mul_zero_l(+ha: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.zero(), ha), B.HQ.zero()):
  match ha:
    case B.HQ{+aw, +ax, +ay, +az}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Nil{}}}}} : R.QEnv()}
      R.Ring.h_eq(env, R.HExpr.mul(R.HExpr.zero(), R.HExpr.vars(0, 1, 2, 3)), R.HExpr.zero(),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hurw_add_zero_r(+a: Hurw) -> hurw_eq(hurw_add(a, hurw_zero()), a):
  +ha = hurw_to_hq(a)
  +h1 = B.HQ.eq_trans(hurw_to_hq(hurw_add(a, hurw_zero())), B.HQ.add(ha, hurw_to_hq(hurw_zero())), B.HQ.add(ha, B.HQ.zero()),
    hurw_to_hq_add(a, hurw_zero()), hq_add_congr(ha, ha, hurw_to_hq(hurw_zero()), B.HQ.zero(), B.HQ.eq_refl(ha),
      B.HQ.eq_sym(B.HQ.zero(), hurw_to_hq(hurw_zero()), hurw_to_hq_zero())))
  hq_eq_to_hurw(hurw_add(a, hurw_zero()), a, B.HQ.eq_trans(hurw_to_hq(hurw_add(a, hurw_zero())), B.HQ.add(ha, B.HQ.zero()), ha, h1, hq_add_zero_r(ha)))

def hurw_mul_zero_l(+a: Hurw) -> hurw_eq(hurw_mul(hurw_zero(), a), hurw_zero()):
  +ha = hurw_to_hq(a)
  +h1 = B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_zero(), a)), B.HQ.mul(hurw_to_hq(hurw_zero()), ha), B.HQ.mul(B.HQ.zero(), ha),
    hurw_to_hq_mul(hurw_zero(), a), hq_mul_congr(hurw_to_hq(hurw_zero()), B.HQ.zero(), ha, ha,
      B.HQ.eq_sym(B.HQ.zero(), hurw_to_hq(hurw_zero()), hurw_to_hq_zero()), B.HQ.eq_refl(ha)))
  hq_eq_to_hurw(hurw_mul(hurw_zero(), a), hurw_zero(),
    B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_zero(), a)), B.HQ.mul(B.HQ.zero(), ha), hurw_to_hq(hurw_zero()), h1,
      B.HQ.eq_trans(B.HQ.mul(B.HQ.zero(), ha), B.HQ.zero(), hurw_to_hq(hurw_zero()), hq_mul_zero_l(ha), hurw_to_hq_zero())))

def hq_bezout_step(+ha: B.HQ, +hb: B.HQ, +hq: B.HQ, +hr: B.HQ, +hu: B.HQ, +hv: B.HQ,
  hdiv: B.HQ.eq(ha, B.HQ.add(B.HQ.mul(hq, hb), hr))) ->
  B.HQ.eq(B.HQ.add(B.HQ.mul(hu, hb), B.HQ.mul(hv, hr)),
          B.HQ.add(B.HQ.mul(hv, ha), B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb))):
  match ha hb hq hr hu hv hdiv:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.HQ{+qw, +qx, +qy, +qz}
         B.HQ{+rw, +rx, +ry, +rz} B.HQ{+uw, +ux, +uy, +uz} B.HQ{+vw, +vx, +vy, +vz}
         B.AndIntro{+hdw, B.AndIntro{+hdx, B.AndIntro{+hdy, +hdz}}}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz,
              Con{qw, Con{qx, Con{qy, Con{qz, Con{rw, Con{rx, Con{ry, Con{rz,
              Con{uw, Con{ux, Con{uy, Con{uz, Con{vw, Con{vx, Con{vy, Con{vz, Nil{}}}}}}}}}}}}}}}}}}}}}}}}} : R.QEnv()}
      +ea = R.HExpr.vars(0, 1, 2, 3)
      +eb = R.HExpr.vars(4, 5, 6, 7)
      +eq = R.HExpr.vars(8, 9, 10, 11)
      +er = R.HExpr.vars(12, 13, 14, 15)
      +eu = R.HExpr.vars(16, 17, 18, 19)
      +ev = R.HExpr.vars(20, 21, 22, 23)
      +erhs_div = R.HExpr.add(R.HExpr.mul(eq, eb), er)
      +hsw = {Con{R.EqHyp{R.QNeg{R.QV{20}}, R.QV{0}, R.HExpr.w(erhs_div), hdw},
              Con{R.EqHyp{R.QV{21}, R.QV{1}, R.HExpr.x(erhs_div), hdx},
              Con{R.EqHyp{R.QV{22}, R.QV{2}, R.HExpr.y(erhs_div), hdy},
              Con{R.EqHyp{R.QV{23}, R.QV{3}, R.HExpr.z(erhs_div), hdz}, Nil{}}}}} : List<&2, R.EqHyp<env>>}
      +hsx = {Con{R.EqHyp{R.QNeg{R.QV{21}}, R.QV{0}, R.HExpr.w(erhs_div), hdw},
              Con{R.EqHyp{R.QNeg{R.QV{20}}, R.QV{1}, R.HExpr.x(erhs_div), hdx},
              Con{R.EqHyp{R.QV{23}, R.QV{2}, R.HExpr.y(erhs_div), hdy},
              Con{R.EqHyp{R.QNeg{R.QV{22}}, R.QV{3}, R.HExpr.z(erhs_div), hdz}, Nil{}}}}} : List<&2, R.EqHyp<env>>}
      +hsy = {Con{R.EqHyp{R.QNeg{R.QV{22}}, R.QV{0}, R.HExpr.w(erhs_div), hdw},
              Con{R.EqHyp{R.QNeg{R.QV{23}}, R.QV{1}, R.HExpr.x(erhs_div), hdx},
              Con{R.EqHyp{R.QNeg{R.QV{20}}, R.QV{2}, R.HExpr.y(erhs_div), hdy},
              Con{R.EqHyp{R.QV{21}, R.QV{3}, R.HExpr.z(erhs_div), hdz}, Nil{}}}}} : List<&2, R.EqHyp<env>>}
      +hsz = {Con{R.EqHyp{R.QNeg{R.QV{23}}, R.QV{0}, R.HExpr.w(erhs_div), hdw},
              Con{R.EqHyp{R.QV{22}, R.QV{1}, R.HExpr.x(erhs_div), hdx},
              Con{R.EqHyp{R.QNeg{R.QV{21}}, R.QV{2}, R.HExpr.y(erhs_div), hdy},
              Con{R.EqHyp{R.QNeg{R.QV{20}}, R.QV{3}, R.HExpr.z(erhs_div), hdz}, Nil{}}}}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env,
        R.HExpr.add(R.HExpr.mul(eu, eb), R.HExpr.mul(ev, er)),
        R.HExpr.add(R.HExpr.mul(ev, ea), R.HExpr.mul(R.HExpr.sub(eu, R.HExpr.mul(ev, eq)), eb)),
        hsw, hsx, hsy, hsz, {==}, {==}, {==}, {==})

def hq_mul_add_r(+ha: B.HQ, +hb: B.HQ, +hc: B.HQ) ->
  B.HQ.eq(B.HQ.add(B.HQ.mul(ha, hc), B.HQ.mul(hb, hc)), B.HQ.mul(B.HQ.add(ha, hb), hc)):
  match ha hb hc:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+bw, +bx, +by, +bz} B.HQ{+cw, +cx, +cy, +cz}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Con{cw, Con{cx, Con{cy, Con{cz, Nil{}}}}}}}}}}}}} : R.QEnv()}
      R.Ring.h_eq(env,
        R.HExpr.add(R.HExpr.mul(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(8, 9, 10, 11)), R.HExpr.mul(R.HExpr.vars(4, 5, 6, 7), R.HExpr.vars(8, 9, 10, 11))),
        R.HExpr.mul(R.HExpr.add(R.HExpr.vars(0, 1, 2, 3), R.HExpr.vars(4, 5, 6, 7)), R.HExpr.vars(8, 9, 10, 11)),
        Nil{}, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hurw_mul_add_r(+a: Hurw, +b: Hurw, +c: Hurw) ->
  hurw_eq(hurw_add(hurw_mul(a, c), hurw_mul(b, c)), hurw_mul(hurw_add(a, b), c)):
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +hc = hurw_to_hq(c)
  +hL = B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(a, c), hurw_mul(b, c))),
    B.HQ.add(hurw_to_hq(hurw_mul(a, c)), hurw_to_hq(hurw_mul(b, c))),
    B.HQ.add(B.HQ.mul(ha, hc), B.HQ.mul(hb, hc)),
    hurw_to_hq_add(hurw_mul(a, c), hurw_mul(b, c)),
    hq_add_congr(hurw_to_hq(hurw_mul(a, c)), B.HQ.mul(ha, hc), hurw_to_hq(hurw_mul(b, c)), B.HQ.mul(hb, hc), hurw_to_hq_mul(a, c), hurw_to_hq_mul(b, c)))
  +hR = B.HQ.eq_trans(B.HQ.mul(B.HQ.add(ha, hb), hc), B.HQ.mul(hurw_to_hq(hurw_add(a, b)), hc), hurw_to_hq(hurw_mul(hurw_add(a, b), c)),
    hq_mul_congr(B.HQ.add(ha, hb), hurw_to_hq(hurw_add(a, b)), hc, hc, B.HQ.eq_sym(hurw_to_hq(hurw_add(a, b)), B.HQ.add(ha, hb), hurw_to_hq_add(a, b)), B.HQ.eq_refl(hc)),
    B.HQ.eq_sym(hurw_to_hq(hurw_mul(hurw_add(a, b), c)), B.HQ.mul(hurw_to_hq(hurw_add(a, b)), hc), hurw_to_hq_mul(hurw_add(a, b), c)))
  hq_eq_to_hurw(hurw_add(hurw_mul(a, c), hurw_mul(b, c)), hurw_mul(hurw_add(a, b), c),
    B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(a, c), hurw_mul(b, c))), B.HQ.add(B.HQ.mul(ha, hc), B.HQ.mul(hb, hc)), hurw_to_hq(hurw_mul(hurw_add(a, b), c)), hL,
    B.HQ.eq_trans(B.HQ.add(B.HQ.mul(ha, hc), B.HQ.mul(hb, hc)), B.HQ.mul(B.HQ.add(ha, hb), hc), hurw_to_hq(hurw_mul(hurw_add(a, b), c)), hq_mul_add_r(ha, hb, hc), hR)))

def hurw_bezout_lift(+a: Hurw, +b: Hurw, +q: Hurw, +r: Hurw, +u: Hurw, +v: Hurw,
  hdiv: hurw_eq(a, hurw_add(hurw_mul(q, b), r))) ->
  hurw_eq(hurw_add(hurw_mul(u, b), hurw_mul(v, r)), hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))):
  +ha = hurw_to_hq(a)
  +hb = hurw_to_hq(b)
  +hq = hurw_to_hq(q)
  +hr = hurw_to_hq(r)
  +hu = hurw_to_hq(u)
  +hv = hurw_to_hq(v)
  +hdiv_hq = B.HQ.eq_trans(ha, hurw_to_hq(hurw_add(hurw_mul(q, b), r)), B.HQ.add(B.HQ.mul(hq, hb), hr),
    hurw_eq_to_hq(a, hurw_add(hurw_mul(q, b), r), hdiv),
    B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(q, b), r)), B.HQ.add(hurw_to_hq(hurw_mul(q, b)), hr), B.HQ.add(B.HQ.mul(hq, hb), hr),
      hurw_to_hq_add(hurw_mul(q, b), r), hq_add_congr(hurw_to_hq(hurw_mul(q, b)), B.HQ.mul(hq, hb), hr, hr, hurw_to_hq_mul(q, b), B.HQ.eq_refl(hr))))
  +hL = B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(u, b), hurw_mul(v, r))),
    B.HQ.add(hurw_to_hq(hurw_mul(u, b)), hurw_to_hq(hurw_mul(v, r))), B.HQ.add(B.HQ.mul(hu, hb), B.HQ.mul(hv, hr)),
    hurw_to_hq_add(hurw_mul(u, b), hurw_mul(v, r)),
    hq_add_congr(hurw_to_hq(hurw_mul(u, b)), B.HQ.mul(hu, hb), hurw_to_hq(hurw_mul(v, r)), B.HQ.mul(hv, hr), hurw_to_hq_mul(u, b), hurw_to_hq_mul(v, r)))
  +hsub = B.HQ.eq_trans(hurw_to_hq(hurw_sub(u, hurw_mul(v, q))), B.HQ.sub(hu, hurw_to_hq(hurw_mul(v, q))), B.HQ.sub(hu, B.HQ.mul(hv, hq)),
    hurw_to_hq_sub(u, hurw_mul(v, q)), hq_sub_congr(hu, hu, hurw_to_hq(hurw_mul(v, q)), B.HQ.mul(hv, hq), B.HQ.eq_refl(hu), hurw_to_hq_mul(v, q)))
  +hR = B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))),
    B.HQ.add(hurw_to_hq(hurw_mul(v, a)), hurw_to_hq(hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))),
    B.HQ.add(B.HQ.mul(hv, ha), B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb)),
    hurw_to_hq_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b)),
    hq_add_congr(hurw_to_hq(hurw_mul(v, a)), B.HQ.mul(hv, ha),
      hurw_to_hq(hurw_mul(hurw_sub(u, hurw_mul(v, q)), b)), B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb),
      hurw_to_hq_mul(v, a),
      B.HQ.eq_trans(hurw_to_hq(hurw_mul(hurw_sub(u, hurw_mul(v, q)), b)), B.HQ.mul(hurw_to_hq(hurw_sub(u, hurw_mul(v, q))), hb),
        B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb), hurw_to_hq_mul(hurw_sub(u, hurw_mul(v, q)), b),
        hq_mul_congr(hurw_to_hq(hurw_sub(u, hurw_mul(v, q))), B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb, hb, hsub, B.HQ.eq_refl(hb)))))
  hq_eq_to_hurw(hurw_add(hurw_mul(u, b), hurw_mul(v, r)), hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b)),
    B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(u, b), hurw_mul(v, r))), B.HQ.add(B.HQ.mul(hu, hb), B.HQ.mul(hv, hr)),
      hurw_to_hq(hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))), hL,
    B.HQ.eq_trans(B.HQ.add(B.HQ.mul(hu, hb), B.HQ.mul(hv, hr)), B.HQ.add(B.HQ.mul(hv, ha), B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb)),
      hurw_to_hq(hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))), hq_bezout_step(ha, hb, hq, hr, hu, hv, hdiv_hq),
      B.HQ.eq_sym(hurw_to_hq(hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b))),
        B.HQ.add(B.HQ.mul(hv, ha), B.HQ.mul(B.HQ.sub(hu, B.HQ.mul(hv, hq)), hb)), hR))))

def hurw_right_gcd.lift(+a: Hurw, +b: Hurw, +q: Hurw, +r: Hurw,
  +hdiv: hurw_eq(a, hurw_add(hurw_mul(q, b), r)), rec: HurwRightGcd<b, r>) -> HurwRightGcd<a, b>:
  match rec:
    case MkHurwRightGcd{+g, +u, +v, +qb, +qr, hbez, +hdb, hdr}:
      +qa = hurw_add(hurw_mul(q, qb), qr)
      +hbez_a = hurw_eq_trans(g, hurw_add(hurw_mul(u, b), hurw_mul(v, r)),
        hurw_add(hurw_mul(v, a), hurw_mul(hurw_sub(u, hurw_mul(v, q)), b)),
        hbez, hurw_bezout_lift(a, b, q, r, u, v, hdiv))
      +hdiv_a = hurw_eq_trans(a, hurw_add(hurw_mul(q, b), r), hurw_mul(qa, g), hdiv,
        hurw_eq_trans(hurw_add(hurw_mul(q, b), r), hurw_add(hurw_mul(hurw_mul(q, qb), g), hurw_mul(qr, g)), hurw_mul(qa, g),
          hurw_add_congr(hurw_mul(q, b), hurw_mul(hurw_mul(q, qb), g), r, hurw_mul(qr, g),
            hurw_eq_trans(hurw_mul(q, b), hurw_mul(q, hurw_mul(qb, g)), hurw_mul(hurw_mul(q, qb), g),
              hurw_mul_congr(q, q, b, hurw_mul(qb, g), hurw_eq_refl(q), hdb),
              hurw_eq_sym(hurw_mul(hurw_mul(q, qb), g), hurw_mul(q, hurw_mul(qb, g)), hurw_mul_assoc(q, qb, g))), hdr),
          hurw_mul_add_r(hurw_mul(q, qb), qr, g)))
      MkHurwRightGcd{g, v, hurw_sub(u, hurw_mul(v, q)), qa, qb, hbez_a, hdiv_a, hdb}

def hurw_right_gcd.step_div(+f1: Nat, +a: Hurw, +b: Hurw, +d1: Nat,
  hd: {hurw_norm(b) == 1n+d1 : Nat}, hle1: N.NatLe(1n+d1, 1n+f1),
  rec_fn: @+a1: Hurw -> @+b1: Hurw -> N.NatLe(hurw_norm(b1), f1) -> HurwRightGcd<a1, b1>,
  rd: HurwRightDiv<a, b>) -> HurwRightGcd<a, b>:
  match rd:
    case MkHurwRightDiv{+q, +r, hdiv, hlt}:
      +hlt_n = N.nat_lt_rew_r(hurw_norm(r), hurw_norm(b), 1n+d1, hd, hlt)
      +hle_r = N.nat_le_of_lt_le_succ(hurw_norm(r), 1n+d1, f1, hlt_n, hle1)
      hurw_right_gcd.lift(a, b, q, r, hdiv, rec_fn(b, r, hle_r))

def hurw_right_gcd.step(+f1: Nat, +a: Hurw, +b: Hurw, +nb: Nat, hnb: {hurw_norm(b) == nb : Nat},
  hle: N.NatLe(nb, 1n+f1),
  rec_fn: @+a1: Hurw -> @+b1: Hurw -> N.NatLe(hurw_norm(b1), f1) -> HurwRightGcd<a1, b1>) -> HurwRightGcd<a, b>:
  match nb hnb hle:
    case 0n h0 _:
      +hb0 = hurw_norm_zero_imp_eq(b, h0)
      +hbez = hurw_eq_sym(hurw_add(hurw_mul(hurw_one(), a), hurw_mul(hurw_zero(), b)), a,
        hurw_eq_trans(hurw_add(hurw_mul(hurw_one(), a), hurw_mul(hurw_zero(), b)), hurw_add(a, hurw_zero()), a,
          hurw_add_congr(hurw_mul(hurw_one(), a), a, hurw_mul(hurw_zero(), b), hurw_zero(), hurw_mul_one_l(a), hurw_mul_zero_l(b)),
          hurw_add_zero_r(a)))
      MkHurwRightGcd{a, hurw_one(), hurw_zero(), hurw_one(), hurw_zero(), hbez,
        hurw_eq_sym(hurw_mul(hurw_one(), a), a, hurw_mul_one_l(a)),
        hurw_eq_trans(b, hurw_zero(), hurw_mul(hurw_zero(), a), hb0, hurw_eq_sym(hurw_mul(hurw_zero(), a), hurw_zero(), hurw_mul_zero_l(a)))}
    case 1n+d1 +hd hle1:
      +hpos = N.nat_le_rew_r(1n, 1n+d1, hurw_norm(b), Equal.sym(Nat, hurw_norm(b), 1n+d1, hd), B.ExIntro{d1, {==}})
      hurw_right_gcd.step_div(f1, a, b, d1, hd, hle1, rec_fn, hurw_right_div(a, b, hpos))

def hurw_right_gcd.go(+fuel: Nat, +a: Hurw, +b: Hurw, hle: N.NatLe(hurw_norm(b), fuel)) -> HurwRightGcd<a, b>:
  match fuel hle:
    case 0n hle0:
      +hb0 = hurw_norm_zero_imp_eq(b, N.nat_le_zero_eq(hurw_norm(b), hle0))
      +hbez = hurw_eq_sym(hurw_add(hurw_mul(hurw_one(), a), hurw_mul(hurw_zero(), b)), a,
        hurw_eq_trans(hurw_add(hurw_mul(hurw_one(), a), hurw_mul(hurw_zero(), b)), hurw_add(a, hurw_zero()), a,
          hurw_add_congr(hurw_mul(hurw_one(), a), a, hurw_mul(hurw_zero(), b), hurw_zero(), hurw_mul_one_l(a), hurw_mul_zero_l(b)),
          hurw_add_zero_r(a)))
      MkHurwRightGcd{a, hurw_one(), hurw_zero(), hurw_one(), hurw_zero(), hbez,
        hurw_eq_sym(hurw_mul(hurw_one(), a), a, hurw_mul_one_l(a)),
        hurw_eq_trans(b, hurw_zero(), hurw_mul(hurw_zero(), a), hb0, hurw_eq_sym(hurw_mul(hurw_zero(), a), hurw_zero(), hurw_mul_zero_l(a)))}
    case 1n+f1 hle1:
      hurw_right_gcd.step(f1, a, b, hurw_norm(b), {==}, hle1, +a1 => +b1 => h1 => hurw_right_gcd.go(f1, a1, b1, h1))

def hurw_right_gcd(+a: Hurw, +b: Hurw) -> HurwRightGcd<a, b>:
  hurw_right_gcd.go(hurw_norm(b), a, b, N.nat_le_refl(hurw_norm(b)))

# ----------------------------------------------------------------------------
# 4. Hurwitz Units, Irreducibles, Decidable Left Divisibility, 4D Lattice
#    Ball Search & Constructive Hurwitz Prime Factorization (`hurw_factorize`)
# ----------------------------------------------------------------------------

def IsHurwUnit(u: Hurw) -> Data:
  {hurw_norm(u) == 1n : Nat}

def IsHurwIrreducible(p: Hurw) -> Type:
  B.PAnd<&2, &0, N.NatLe(2n, hurw_norm(p)),
    @+u: Hurw -> @+v: Hurw -> hurw_eq(p, hurw_mul(u, v)) -> B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>>

def hurw_prime_norm_irreducible.go(+p: Hurw, +hp: N.IsPrime(hurw_norm(p)), +u: Hurw, +v: Hurw,
  hnorm: {N.nat_mul(hurw_norm(u), hurw_norm(v)) == hurw_norm(p) : Nat},
  r: B.POr<&2, &2, {hurw_norm(u) == 1n : Nat}, {hurw_norm(u) == hurw_norm(p) : Nat}>) ->
  B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>:
  match r:
    case B.OrL{hu1}: B.OrL{hu1}
    case B.OrR{hup}:
      +hmul1 = Equal.trans(Nat, N.nat_mul(hurw_norm(p), hurw_norm(v)), N.nat_mul(hurw_norm(u), hurw_norm(v)),
        N.nat_mul(hurw_norm(p), 1n),
        Equal.cong(Nat, Nat, t => N.nat_mul(t, hurw_norm(v)), hurw_norm(p), hurw_norm(u), Equal.sym(Nat, hurw_norm(u), hurw_norm(p), hup)),
        Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(p), N.nat_mul(hurw_norm(p), 1n),
          hnorm, Equal.sym(Nat, N.nat_mul(hurw_norm(p), 1n), hurw_norm(p), N.nat_mul_one_r(hurw_norm(p)))))
      B.OrR{N.nat_mul_cancel_ge2(hurw_norm(p), hurw_norm(v), 1n, N.prime_ge2(hurw_norm(p), hp), hmul1)}

def hurw_prime_norm_irreducible(+p: Hurw, +hp: N.IsPrime(hurw_norm(p))) -> IsHurwIrreducible(p):
  B.AndIntro{N.prime_ge2(hurw_norm(p), hp),
    +u => +v => huv =>
      (+hnorm = Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(hurw_mul(u, v)), hurw_norm(p),
         Equal.sym(Nat, hurw_norm(hurw_mul(u, v)), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm_mul(u, v)),
         hurw_norm_congr(hurw_mul(u, v), p, hurw_eq_sym(p, hurw_mul(u, v), huv)))
       hurw_prime_norm_irreducible.go(p, hp, u, v, hnorm, N.prime_divisors(hurw_norm(p), hp, hurw_norm(u), B.ExIntro{hurw_norm(v), hnorm})))}

# Concrete Hurwitz Prime Irreducibles (norms 2, 3, 5)
def hurw_prime_2() -> Hurw: Hurw{B.Z.one(), B.Z.one(), B.Z.zero(), B.Z.zero()}
def hurw_prime_3() -> Hurw: Hurw{B.Z.one(), B.Z.one(), B.Z.one(), B.Z.zero()}
def hurw_prime_5() -> Hurw: Hurw{z_two(), B.Z.one(), B.Z.zero(), B.Z.zero()}

def hurw_prime_2_irreducible() -> IsHurwIrreducible(hurw_prime_2()):
  hurw_prime_norm_irreducible(hurw_prime_2(), {==})

def hurw_prime_3_irreducible() -> IsHurwIrreducible(hurw_prime_3()):
  hurw_prime_norm_irreducible(hurw_prime_3(), {==})

def hurw_prime_5_irreducible() -> IsHurwIrreducible(hurw_prime_5()):
  hurw_prime_norm_irreducible(hurw_prime_5(), {==})

# Constructive Decidable Left Divisibility via `hurw_left_div`
def HurwLeftDivides(u: Hurw, a: Hurw) -> Data:
  B.PEx<&2, &2, Hurw, v => hurw_eq(a, hurw_mul(u, v))>

def hq_rem_eq_mul_diff(+ha: B.HQ, +hu: B.HQ, +hq: B.HQ, +hr: B.HQ, +hv: B.HQ,
  h1: B.HQ.eq(ha, B.HQ.add(B.HQ.mul(hu, hq), hr)),
  h2: B.HQ.eq(ha, B.HQ.mul(hu, hv))) -> B.HQ.eq(hr, B.HQ.mul(hu, B.HQ.sub(hv, hq))):
  match ha hu hq hr hv h1 h2:
    case B.HQ{+aw, +ax, +ay, +az} B.HQ{+uw, +ux, +uy, +uz} B.HQ{+qw, +qx, +qy, +qz}
         B.HQ{+rw, +rx, +ry, +rz} B.HQ{+vw, +vx, +vy, +vz}
         B.AndIntro{h1w, B.AndIntro{h1x, B.AndIntro{h1y, h1z}}}
         B.AndIntro{h2w, B.AndIntro{h2x, B.AndIntro{h2y, h2z}}}:
      +env = {Con{aw, Con{ax, Con{ay, Con{az, Con{uw, Con{ux, Con{uy, Con{uz,
              Con{qw, Con{qx, Con{qy, Con{qz, Con{rw, Con{rx, Con{ry, Con{rz,
              Con{vw, Con{vx, Con{vy, Con{vz, Nil{}}}}}}}}}}}}}}}}}}}}} : R.QEnv()}
      +ea = R.HExpr.vars(0, 1, 2, 3)
      +eu = R.HExpr.vars(4, 5, 6, 7)
      +eq = R.HExpr.vars(8, 9, 10, 11)
      +er = R.HExpr.vars(12, 13, 14, 15)
      +ev = R.HExpr.vars(16, 17, 18, 19)
      +e1 = R.HExpr.add(R.HExpr.mul(eu, eq), er)
      +e2 = R.HExpr.mul(eu, ev)
      +hsw = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{0}, R.HExpr.w(e1), h1w}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.HExpr.w(e2), h2w}, Nil{}}} : List<&2, R.EqHyp<env>>}
      +hsx = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{1}, R.HExpr.x(e1), h1x}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.HExpr.x(e2), h2x}, Nil{}}} : List<&2, R.EqHyp<env>>}
      +hsy = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{2}, R.HExpr.y(e1), h1y}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.HExpr.y(e2), h2y}, Nil{}}} : List<&2, R.EqHyp<env>>}
      +hsz = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{3}, R.HExpr.z(e1), h1z}, Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{3}, R.HExpr.z(e2), h2z}, Nil{}}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, er, R.HExpr.mul(eu, R.HExpr.sub(ev, eq)), hsw, hsx, hsy, hsz, {==}, {==}, {==}, {==})

def hurw_rem_eq_mul_diff(+a: Hurw, +u: Hurw, +q: Hurw, +r: Hurw, +v: Hurw,
  h1: hurw_eq(a, hurw_add(hurw_mul(u, q), r)), h2: hurw_eq(a, hurw_mul(u, v))) ->
  hurw_eq(r, hurw_mul(u, hurw_sub(v, q))):
  +ha = hurw_to_hq(a)
  +hu = hurw_to_hq(u)
  +hq = hurw_to_hq(q)
  +hr = hurw_to_hq(r)
  +hv = hurw_to_hq(v)
  +h1q = B.HQ.eq_trans(ha, hurw_to_hq(hurw_add(hurw_mul(u, q), r)), B.HQ.add(B.HQ.mul(hu, hq), hr),
    hurw_eq_to_hq(a, hurw_add(hurw_mul(u, q), r), h1),
    B.HQ.eq_trans(hurw_to_hq(hurw_add(hurw_mul(u, q), r)), B.HQ.add(hurw_to_hq(hurw_mul(u, q)), hr), B.HQ.add(B.HQ.mul(hu, hq), hr),
      hurw_to_hq_add(hurw_mul(u, q), r), hq_add_congr(hurw_to_hq(hurw_mul(u, q)), B.HQ.mul(hu, hq), hr, hr, hurw_to_hq_mul(u, q), B.HQ.eq_refl(hr))))
  +h2q = B.HQ.eq_trans(ha, hurw_to_hq(hurw_mul(u, v)), B.HQ.mul(hu, hv),
    hurw_eq_to_hq(a, hurw_mul(u, v), h2), hurw_to_hq_mul(u, v))
  +hR = B.HQ.eq_trans(B.HQ.mul(hu, B.HQ.sub(hv, hq)), B.HQ.mul(hu, hurw_to_hq(hurw_sub(v, q))), hurw_to_hq(hurw_mul(u, hurw_sub(v, q))),
    hq_mul_congr(hu, hu, B.HQ.sub(hv, hq), hurw_to_hq(hurw_sub(v, q)), B.HQ.eq_refl(hu),
      B.HQ.eq_sym(hurw_to_hq(hurw_sub(v, q)), B.HQ.sub(hv, hq), hurw_to_hq_sub(v, q))),
    B.HQ.eq_sym(hurw_to_hq(hurw_mul(u, hurw_sub(v, q))), B.HQ.mul(hu, hurw_to_hq(hurw_sub(v, q))), hurw_to_hq_mul(u, hurw_sub(v, q))))
  hq_eq_to_hurw(r, hurw_mul(u, hurw_sub(v, q)),
    B.HQ.eq_trans(hr, B.HQ.mul(hu, B.HQ.sub(hv, hq)), hurw_to_hq(hurw_mul(u, hurw_sub(v, q))),
      hq_rem_eq_mul_diff(ha, hu, hq, hr, hv, h1q, h2q), hR))

def hurw_left_div_dec.contra_m(+nr: Nat, +nu: Nat, +nw: Nat, +r1: Nat,
  hr1: {nr == 1n+r1 : Nat}, hlt: N.NatLt(nr, nu), hprod: {nr == N.nat_mul(nu, nw) : Nat}) -> Empty:
  match nw hprod:
    case 0n h0:
      N.nat_succ_ne_zero(r1, Equal.trans(Nat, 1n+r1, nr, 0n, Equal.sym(Nat, nr, 1n+r1, hr1),
        Equal.trans(Nat, nr, N.nat_mul(nu, 0n), 0n, h0, N.nat_mul_zero_r(nu))))
    case 1n+w1 hw:
      +hle = N.nat_le_rew_r(nu, N.nat_mul(nu, 1n+w1), nr, Equal.sym(Nat, nr, N.nat_mul(nu, 1n+w1), hw),
        B.ExIntro{N.nat_mul(nu, w1), Equal.sym(Nat, N.nat_mul(nu, 1n+w1), Nat.add(nu, N.nat_mul(nu, w1)), N.nat_mul_succ_r(nu, w1))})
      N.nat_lt_not_le(nr, nu, hlt, hle)

def hurw_left_div_dec.contra(+u: Hurw, +a: Hurw, +q: Hurw, +r: Hurw, +r1: Nat,
  heq: hurw_eq(a, hurw_add(hurw_mul(u, q), r)), hlt: N.NatLt(hurw_norm(r), hurw_norm(u)),
  hr1: {hurw_norm(r) == 1n+r1 : Nat}, ex: HurwLeftDivides(u, a)) -> Empty:
  match ex:
    case B.ExIntro{+v, hav}:
      +hdiff = hurw_rem_eq_mul_diff(a, u, q, r, v, heq, hav)
      +hprod = Equal.trans(Nat, hurw_norm(r), hurw_norm(hurw_mul(u, hurw_sub(v, q))),
        N.nat_mul(hurw_norm(u), hurw_norm(hurw_sub(v, q))),
        hurw_norm_congr(r, hurw_mul(u, hurw_sub(v, q)), hdiff), hurw_norm_mul(u, hurw_sub(v, q)))
      hurw_left_div_dec.contra_m(hurw_norm(r), hurw_norm(u), hurw_norm(hurw_sub(v, q)), r1, hr1, hlt, hprod)

def hurw_left_div_dec.check(+u: Hurw, +a: Hurw, +q: Hurw, +r: Hurw,
  heq: hurw_eq(a, hurw_add(hurw_mul(u, q), r)), hlt: N.NatLt(hurw_norm(r), hurw_norm(u)),
  +nr: Nat, hnr: {hurw_norm(r) == nr : Nat}) -> B.POr<&2, &0, HurwLeftDivides(u, a), B.Not(HurwLeftDivides(u, a))>:
  match nr hnr:
    case 0n hr0:
      +hrz = hurw_norm_zero_imp_eq(r, hr0)
      +hdiv = hurw_eq_trans(a, hurw_add(hurw_mul(u, q), r), hurw_mul(u, q), heq,
        hurw_eq_trans(hurw_add(hurw_mul(u, q), r), hurw_add(hurw_mul(u, q), hurw_zero()), hurw_mul(u, q),
          hurw_add_congr(hurw_mul(u, q), hurw_mul(u, q), r, hurw_zero(), hurw_eq_refl(hurw_mul(u, q)), hrz),
          hurw_add_zero_r(hurw_mul(u, q))))
      B.OrL{B.ExIntro{q, hdiv}}
    case 1n+r1 hr1:
      B.OrR{ex => hurw_left_div_dec.contra(u, a, q, r, r1, heq, hlt, hr1, ex)}

def hurw_left_div_dec.go(+u: Hurw, +a: Hurw, ld: HurwLeftDiv<a, u>) -> B.POr<&2, &0, HurwLeftDivides(u, a), B.Not(HurwLeftDivides(u, a))>:
  match ld:
    case MkHurwLeftDiv{+q, +r, heq, hlt}:
      hurw_left_div_dec.check(u, a, q, r, heq, hlt, hurw_norm(r), {==})

def hurw_left_div_dec(+u: Hurw, hu: N.NatLe(1n, hurw_norm(u)), +a: Hurw) ->
  B.POr<&2, &0, HurwLeftDivides(u, a), B.Not(HurwLeftDivides(u, a))>:
  hurw_left_div_dec.go(u, a, hurw_left_div(a, u, hu))

# Canonical Integer Representation & 4D Coordinate Norm Bound (`mag(k_t) <= 4*N(u)`)
def z_signed(neg: Bool, mag: Nat) -> B.Z:
  match neg:
    case False{}: z_of_nat(mag)
    case True{}: B.Z.neg(z_of_nat(mag))

type ZCanon<-z: B.Z> is Data:
  MkZCanon{neg: Bool, mag: Nat, heq: B.Z.eq(z, z_signed(neg, mag))}

def z_canon.go(+z: B.Z, +pa: Nat, +na: Nat,
  hdiff: B.Q.eq(B.Q.of_z(z), B.Q.sub(N.q_of_nat(pa), N.q_of_nat(na))),
  cmp: B.POr<&2, &2, N.NatLe(na, pa), N.NatLe(pa, na)>) -> ZCanon<z>:
  match cmp:
    case B.OrL{hle}:
      +m = N.nat_sub(pa, na)
      +hadd = B.Q.eq_trans(N.q_of_nat(pa), N.q_of_nat(Nat.add(na, m)), B.Q.add(N.q_of_nat(na), N.q_of_nat(m)),
        N.q_of_nat_congr(pa, Nat.add(na, m), Equal.sym(Nat, Nat.add(na, m), pa, N.nat_add_sub_of_le(na, pa, hle))),
        N.q_of_nat_add(na, m))
      +env = {Con{B.Q.of_z(z), Con{N.q_of_nat(pa), Con{N.q_of_nat(na), Con{N.q_of_nat(m), Con{B.Q.of_z(z_of_nat(m)), Nil{}}}}}} : R.QEnv()}
      +hq = R.Ring.q_eq_ideal(env, R.QV{0}, R.QV{4},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hdiff},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QV{2}, R.QV{3}}, hadd},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{4}, R.QV{3}, q_of_nat_z_of_nat(m)}, Nil{}}}}, {==})
      MkZCanon{False{}, m, z_eq_of_q_of_z_eq(z, z_of_nat(m), hq)}
    case B.OrR{hle}:
      +m = N.nat_sub(na, pa)
      +hadd = B.Q.eq_trans(N.q_of_nat(na), N.q_of_nat(Nat.add(pa, m)), B.Q.add(N.q_of_nat(pa), N.q_of_nat(m)),
        N.q_of_nat_congr(na, Nat.add(pa, m), Equal.sym(Nat, Nat.add(pa, m), na, N.nat_add_sub_of_le(pa, na, hle))),
        N.q_of_nat_add(pa, m))
      +hneg = B.Q.eq_trans(B.Q.of_z(B.Z.neg(z_of_nat(m))), B.Q.neg(B.Q.of_z(z_of_nat(m))), B.Q.neg(N.q_of_nat(m)),
        q_of_z_neg(z_of_nat(m)), B.Q.neg_congr(B.Q.of_z(z_of_nat(m)), N.q_of_nat(m), q_of_nat_z_of_nat(m)))
      +env = {Con{B.Q.of_z(z), Con{N.q_of_nat(pa), Con{N.q_of_nat(na), Con{N.q_of_nat(m), Con{B.Q.of_z(B.Z.neg(z_of_nat(m))), Nil{}}}}}} : R.QEnv()}
      +hq = R.Ring.q_eq_ideal(env, R.QV{0}, R.QV{4},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}, hdiff},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{2}, R.QAdd{R.QV{1}, R.QV{3}}, hadd},
        Con{R.EqHyp{R.QC{B.Q.neg(B.Q.one())}, R.QV{4}, R.QNeg{R.QV{3}}, hneg}, Nil{}}}}, {==})
      MkZCanon{True{}, m, z_eq_of_q_of_z_eq(z, B.Z.neg(z_of_nat(m)), hq)}

def z_canon(+z: B.Z) -> ZCanon<z>:
  +pa = bnat_to_nat(B.Z.p(z))
  +na = bnat_to_nat(B.Z.n(z))
  z_canon.go(z, pa, na, q_of_z_eq_diff(z), N.nat_le_total(na, pa))

def nat_le_sq(+m: Nat) -> N.NatLe(m, N.nat_mul(m, m)):
  match m:
    case 0n: B.ExIntro{0n, {==}}
    case 1n+p: B.ExIntro{N.nat_mul(p, 1n+p), {==}}

def q_mag_le_sq_signed(+neg: Bool, +m: Nat) -> B.Q.le(N.q_of_nat(m), B.Q.sq(B.Q.of_z(z_signed(neg, m)))):
  match neg:
    case False{}:
      +hm_sq = B.Q.le_rw(N.q_of_nat(m), N.q_of_nat(m), N.q_of_nat(N.nat_mul(m, m)), B.Q.sq(N.q_of_nat(m)),
        B.Q.eq_refl(N.q_of_nat(m)), N.q_of_nat_mul(m, m), N.q_of_nat_mono(m, N.nat_mul(m, m), nat_le_sq(m)))
      +hq = q_of_nat_z_of_nat(m)
      B.Q.le_rw(N.q_of_nat(m), N.q_of_nat(m), B.Q.sq(N.q_of_nat(m)), B.Q.sq(B.Q.of_z(z_of_nat(m))),
        B.Q.eq_refl(N.q_of_nat(m)), B.Q.mul_congr(N.q_of_nat(m), B.Q.of_z(z_of_nat(m)), N.q_of_nat(m), B.Q.of_z(z_of_nat(m)),
          B.Q.eq_sym(B.Q.of_z(z_of_nat(m)), N.q_of_nat(m), hq), B.Q.eq_sym(B.Q.of_z(z_of_nat(m)), N.q_of_nat(m), hq)), hm_sq)
    case True{}:
      +hm_sq = B.Q.le_rw(N.q_of_nat(m), N.q_of_nat(m), N.q_of_nat(N.nat_mul(m, m)), B.Q.sq(N.q_of_nat(m)),
        B.Q.eq_refl(N.q_of_nat(m)), N.q_of_nat_mul(m, m), N.q_of_nat_mono(m, N.nat_mul(m, m), nat_le_sq(m)))
      +hneg = B.Q.eq_trans(B.Q.of_z(B.Z.neg(z_of_nat(m))), B.Q.neg(B.Q.of_z(z_of_nat(m))), B.Q.neg(N.q_of_nat(m)),
        q_of_z_neg(z_of_nat(m)), B.Q.neg_congr(B.Q.of_z(z_of_nat(m)), N.q_of_nat(m), q_of_nat_z_of_nat(m)))
      +hsq = B.Q.eq_trans(B.Q.sq(N.q_of_nat(m)), B.Q.sq(B.Q.neg(N.q_of_nat(m))), B.Q.sq(B.Q.of_z(B.Z.neg(z_of_nat(m)))),
        B.Q.eq_sym(B.Q.sq(B.Q.neg(N.q_of_nat(m))), B.Q.sq(N.q_of_nat(m)), B.Q.mul_neg_neg(N.q_of_nat(m), N.q_of_nat(m))),
        B.Q.mul_congr(B.Q.neg(N.q_of_nat(m)), B.Q.of_z(B.Z.neg(z_of_nat(m))), B.Q.neg(N.q_of_nat(m)), B.Q.of_z(B.Z.neg(z_of_nat(m))),
          B.Q.eq_sym(B.Q.of_z(B.Z.neg(z_of_nat(m))), B.Q.neg(N.q_of_nat(m)), hneg),
          B.Q.eq_sym(B.Q.of_z(B.Z.neg(z_of_nat(m))), B.Q.neg(N.q_of_nat(m)), hneg)))
      B.Q.le_rw(N.q_of_nat(m), N.q_of_nat(m), B.Q.sq(N.q_of_nat(m)), B.Q.sq(B.Q.of_z(B.Z.neg(z_of_nat(m)))),
        B.Q.eq_refl(N.q_of_nat(m)), hsq, hm_sq)

# Sum-of-squares coordinate bounds: `k_t^2 <= 4 * N(u)` for t = 0, 1, 2, 3!
def hurw_coord_sq_bounds(+u: Hurw) ->
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(hurw_k0(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u)))),
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(hurw_k1(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u)))),
  B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(hurw_k2(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u)))),
                 B.Q.le(B.Q.sq(B.Q.of_z(hurw_k3(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))))>>>:
  match u:
    case Hurw{+k0, +k1, +k2, +k3}:
      +q0 = B.Q.of_z(k0)
      +q1 = B.Q.of_z(k1)
      +q2 = B.Q.of_z(k2)
      +q3 = B.Q.of_z(k3)
      +qn = N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))
      +hnq = hurw_norm_q(Hurw{k0, k1, k2, k3})
      +env = {Con{q0, Con{q1, Con{q2, Con{q3, Con{qn, Nil{}}}}}} : R.QEnv()}
      +e_norm = R.HExpr.norm_sq(hexpr_hurw(R.QExpr.v(0), R.QExpr.v(1), R.QExpr.v(2), R.QExpr.v(3)))
      +en = {R.EqHyp{R.QC{B.Q.four()}, R.QV{4}, e_norm, hnq} : R.EqHyp<env>}
      +e20 = R.QExpr.add(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(0)), R.QExpr.v(3))
      +e21 = R.QExpr.add(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(1)), R.QExpr.v(3))
      +e22 = R.QExpr.add(R.QExpr.mul(R.QExpr.c(B.Q.two()), R.QExpr.v(2)), R.QExpr.v(3))
      +b0 = R.Ring.q_le_farkas(env, R.QExpr.sq(R.QExpr.v(0)), R.QMul{R.QC{B.Q.four()}, R.QV{4}},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Con{en, Nil{}},
        Con{R.QAdd{R.QV{0}, R.QV{3}}, Con{R.QAdd{R.QV{0}, R.QV{3}}, Con{R.QV{0}, Con{e21, Con{e22, Nil{}}}}}}, {==})
      +b1 = R.Ring.q_le_farkas(env, R.QExpr.sq(R.QExpr.v(1)), R.QMul{R.QC{B.Q.four()}, R.QV{4}},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Con{en, Nil{}},
        Con{R.QAdd{R.QV{1}, R.QV{3}}, Con{R.QAdd{R.QV{1}, R.QV{3}}, Con{R.QV{1}, Con{e20, Con{e22, Nil{}}}}}}, {==})
      +b2 = R.Ring.q_le_farkas(env, R.QExpr.sq(R.QExpr.v(2)), R.QMul{R.QC{B.Q.four()}, R.QV{4}},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Con{en, Nil{}},
        Con{R.QAdd{R.QV{2}, R.QV{3}}, Con{R.QAdd{R.QV{2}, R.QV{3}}, Con{R.QV{2}, Con{e20, Con{e21, Nil{}}}}}}, {==})
      +b3 = R.Ring.q_le_farkas(env, R.QExpr.sq(R.QExpr.v(3)), R.QMul{R.QC{B.Q.four()}, R.QV{4}},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Con{en, Nil{}},
        Con{e20, Con{e21, Con{e22, Nil{}}}}, {==})
      B.AndIntro{b0, B.AndIntro{b1, B.AndIntro{b2, b3}}}

def mag_le_4m(+z: B.Z, +neg: Bool, +mag: Nat, +m: Nat,
  heq: B.Z.eq(z, z_signed(neg, mag)),
  hsq: B.Q.le(B.Q.sq(B.Q.of_z(z)), B.Q.mul(B.Q.four(), N.q_of_nat(m)))) -> N.NatLe(mag, N.nat_mul(4n, m)):
  +hqz = q_of_z_eq_of_z_eq(z, z_signed(neg, mag), heq)
  +hsq2 = B.Q.le_rw(B.Q.sq(B.Q.of_z(z)), B.Q.sq(B.Q.of_z(z_signed(neg, mag))),
    B.Q.mul(B.Q.four(), N.q_of_nat(m)), N.q_of_nat(N.nat_mul(4n, m)),
    B.Q.mul_congr(B.Q.of_z(z), B.Q.of_z(z_signed(neg, mag)), B.Q.of_z(z), B.Q.of_z(z_signed(neg, mag)), hqz, hqz),
    B.Q.eq_sym(N.q_of_nat(N.nat_mul(4n, m)), B.Q.mul(B.Q.four(), N.q_of_nat(m)), N.q_of_nat_mul(4n, m)), hsq)
  q_of_nat_le_reflect(mag, N.nat_mul(4n, m),
    B.Q.le_trans(N.q_of_nat(mag), B.Q.sq(B.Q.of_z(z_signed(neg, mag))), N.q_of_nat(N.nat_mul(4n, m)),
      q_mag_le_sq_signed(neg, mag), hsq2))

# Generic Constructive Bounded Search (`search_nat`, `search_z`, `search_hurw_ball`)
def nat_le_succ_split(+k: Nat, +b1: Nat, hle: N.NatLe(k, 1n+b1)) -> B.POr<&2, &2, {k == 1n+b1 : Nat}, N.NatLe(k, b1)>:
  match hle:
    case B.ExIntro{+d, hd}:
      match d hd:
        case 0n h0: B.OrL{Equal.trans(Nat, k, Nat.add(k, 0n), 1n+b1, Equal.sym(Nat, Nat.add(k, 0n), k, N.nat_add_zero_r(k)), h0)}
        case 1n+d1 h1:
          B.OrR{B.ExIntro{d1, N.nat_succ_inj(Nat.add(k, d1), b1,
            Equal.trans(Nat, 1n+Nat.add(k, d1), Nat.add(k, 1n+d1), 1n+b1,
              Equal.sym(Nat, Nat.add(k, 1n+d1), 1n+Nat.add(k, d1), N.nat_add_succ_r(k, d1)), h1))}}

def search_nat.step0(~Ctx: Data, ~P: @+c: Ctx -> @+n: Nat -> Type, +c: Ctx, d0: B.POr<&0, &0, P(c, 0n), B.Not(P(c, 0n))>) ->
  B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, 0n), P(c, k)>>, @+k: Nat -> N.NatLe(k, 0n) -> B.Not(P(c, k))>:
  match d0:
    case B.OrL{p0}: B.OrL{B.ExIntro{0n, B.AndIntro{N.nat_le_refl(0n), p0}}}
    case B.OrR{np0}:
      B.OrR{+k => hle => pk => np0(B.Eq.subst(Nat, x => P(c, x), k, 0n, N.nat_le_zero_eq(k, hle), pk))}

def search_nat.stepS.contra(~Ctx: Data, ~P: @+c: Ctx -> @+n: Nat -> Type, +c: Ctx, +b1: Nat, +k: Nat,
  np: B.Not(P(c, 1n+b1)), hall: @+j: Nat -> N.NatLe(j, b1) -> B.Not(P(c, j)), pk: P(c, k),
  sp: B.POr<&2, &2, {k == 1n+b1 : Nat}, N.NatLe(k, b1)>) -> Empty:
  match sp:
    case B.OrL{heq}: np(B.Eq.subst(Nat, x => P(c, x), k, 1n+b1, heq, pk))
    case B.OrR{hle1}: hall(k, hle1, pk)

def search_nat.stepS.rec(~Ctx: Data, ~P: @+c: Ctx -> @+n: Nat -> Type, +c: Ctx, +b1: Nat,
  np: B.Not(P(c, 1n+b1)),
  rec: B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, b1), P(c, k)>>, @+k: Nat -> N.NatLe(k, b1) -> B.Not(P(c, k))>) ->
  B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, 1n+b1), P(c, k)>>, @+k: Nat -> N.NatLe(k, 1n+b1) -> B.Not(P(c, k))>:
  match rec:
    case B.OrL{B.ExIntro{+k, B.AndIntro{hle, pk}}}: B.OrL{B.ExIntro{k, B.AndIntro{N.nat_le_succ_r(k, b1, hle), pk}}}
    case B.OrR{hall}:
      B.OrR{+k => hle => pk => search_nat.stepS.contra(~Ctx, ~P, c, b1, k, np, hall, pk, nat_le_succ_split(k, b1, hle))}

def search_nat.stepS(~Ctx: Data, ~P: @+c: Ctx -> @+n: Nat -> Type, +c: Ctx, +b1: Nat,
  dS: B.POr<&0, &0, P(c, 1n+b1), B.Not(P(c, 1n+b1))>,
  rec_thunk: Unit -> B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, b1), P(c, k)>>, @+k: Nat -> N.NatLe(k, b1) -> B.Not(P(c, k))>) ->
  B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, 1n+b1), P(c, k)>>, @+k: Nat -> N.NatLe(k, 1n+b1) -> B.Not(P(c, k))>:
  match dS:
    case B.OrL{pS}: B.OrL{B.ExIntro{1n+b1, B.AndIntro{N.nat_le_refl(1n+b1), pS}}}
    case B.OrR{npS}: search_nat.stepS.rec(~Ctx, ~P, c, b1, npS, rec_thunk(Unit{}))

def search_nat(~Ctx: Data, ~P: @+c: Ctx -> @+n: Nat -> Type,
  ~dec: @+c: Ctx -> @+n: Nat -> B.POr<&0, &0, P(c, n), B.Not(P(c, n))>, +c: Ctx, +bound: Nat) ->
  B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, bound), P(c, k)>>, @+k: Nat -> N.NatLe(k, bound) -> B.Not(P(c, k))>:
  match bound:
    case 0n: search_nat.step0(~Ctx, ~P, c, dec(c, 0n))
    case 1n+b1: search_nat.stepS(~Ctx, ~P, c, b1, dec(c, 1n+b1), _ => search_nat(~Ctx, ~P, ~dec, c, b1))

def search_z.both_no(~Ctx: Data, ~P: @+c: Ctx -> @+z: B.Z -> Type, +c: Ctx, +k: Nat,
  npF: B.Not(P(c, z_signed(False{}, k))), npT: B.Not(P(c, z_signed(True{}, k))),
  ex: B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>) -> Empty:
  match ex:
    case B.ExIntro{s, ps}:
      match s ps:
        case False{} p: npF(p)
        case True{} p: npT(p)

def search_z.both(~Ctx: Data, ~P: @+c: Ctx -> @+z: B.Z -> Type, +c: Ctx, +k: Nat,
  dF: B.POr<&0, &0, P(c, z_signed(False{}, k)), B.Not(P(c, z_signed(False{}, k)))>,
  dT: B.POr<&0, &0, P(c, z_signed(True{}, k)), B.Not(P(c, z_signed(True{}, k)))>) ->
  B.POr<&0, &0, B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>, B.Not(B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>)>:
  match dF dT:
    case B.OrL{pF} _: B.OrL{B.ExIntro{False{}, pF}}
    case B.OrR{_} B.OrL{pT}: B.OrL{B.ExIntro{True{}, pT}}
    case B.OrR{npF} B.OrR{npT}: B.OrR{ex => search_z.both_no(~Ctx, ~P, c, k, npF, npT, ex)}

def ExSigned(bound: Nat, -Q: @+z: B.Z -> Type) -> Type:
  B.PEx<&2, &0, Bool, s => B.PEx<&2, &0, Nat, m => B.PAnd<&2, &0, N.NatLe(m, bound), Q(z_signed(s, m))>>>

def search_z.unpack_no(~Ctx: Data, ~P: @+c: Ctx -> @+z: B.Z -> Type, +c: Ctx, +bound: Nat,
  hall: @+k: Nat -> N.NatLe(k, bound) -> B.Not(B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>),
  ex: ExSigned(bound, z => P(c, z))) -> Empty:
  match ex:
    case B.ExIntro{+s, B.ExIntro{+k, B.AndIntro{hle, p}}}: hall(k, hle, B.ExIntro{s, p})

def search_z.unpack(~Ctx: Data, ~P: @+c: Ctx -> @+z: B.Z -> Type, +c: Ctx, +bound: Nat,
  r: B.POr<&0, &0, B.PEx<&2, &0, Nat, k => B.PAnd<&2, &0, N.NatLe(k, bound), B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>>>,
                   @+k: Nat -> N.NatLe(k, bound) -> B.Not(B.PEx<&2, &0, Bool, s => P(c, z_signed(s, k))>)>) ->
  B.POr<&0, &0, ExSigned(bound, z => P(c, z)), B.Not(ExSigned(bound, z => P(c, z)))>:
  match r:
    case B.OrL{B.ExIntro{+k, B.AndIntro{hle, B.ExIntro{+s, p}}}}:
      B.OrL{B.ExIntro{s, B.ExIntro{k, B.AndIntro{hle, p}}}}
    case B.OrR{hall}: B.OrR{ex => search_z.unpack_no(~Ctx, ~P, c, bound, hall, ex)}

def search_z(~Ctx: Data, ~P: @+c: Ctx -> @+z: B.Z -> Type,
  ~dec: @+c: Ctx -> @+z: B.Z -> B.POr<&0, &0, P(c, z), B.Not(P(c, z))>, +c: Ctx, +bound: Nat) ->
  B.POr<&0, &0, ExSigned(bound, z => P(c, z)), B.Not(ExSigned(bound, z => P(c, z)))>:
  search_z.unpack(~Ctx, ~P, c, bound,
    search_nat(~Ctx, ~(+c0 => +k => B.PEx<&2, &0, Bool, s => P(c0, z_signed(s, k))>),
      ~(+c0 => +k => search_z.both(~Ctx, ~P, c0, k, dec(c0, z_signed(False{}, k)), dec(c0, z_signed(True{}, k)))), c, bound))

# 4D Ball Search over Hurwitz Quaternions with Runtime Context `Ctx`
type BallCtx1<-Ctx: Data> is Data:
  BC1{c: Ctx, bound: Nat}

type BallCtx2<-Ctx: Data> is Data:
  BC2{c: Ctx, bound: Nat, k0: B.Z}

type BallCtx3<-Ctx: Data> is Data:
  BC3{c: Ctx, bound: Nat, k0: B.Z, k1: B.Z}

type BallCtx4<-Ctx: Data> is Data:
  BC4{c: Ctx, bound: Nat, k0: B.Z, k1: B.Z, k2: B.Z}

def BallP4(Ctx: Data, P: @+c: Ctx -> @+u: Hurw -> Type, +ctx: BallCtx4<Ctx>, +k3: B.Z) -> Type:
  match ctx:
    case BC4{c, _, k0, k1, k2}: P(c, Hurw{k0, k1, k2, k3})

def BallP3(Ctx: Data, P: @+c: Ctx -> @+u: Hurw -> Type, +ctx: BallCtx3<Ctx>, +k2: B.Z) -> Type:
  match ctx:
    case BC3{c, bound, k0, k1}: ExSigned(bound, k3 => P(c, Hurw{k0, k1, k2, k3}))

def BallP2(Ctx: Data, P: @+c: Ctx -> @+u: Hurw -> Type, +ctx: BallCtx2<Ctx>, +k1: B.Z) -> Type:
  match ctx:
    case BC2{c, bound, k0}: ExSigned(bound, k2 => ExSigned(bound, k3 => P(c, Hurw{k0, k1, k2, k3})))

def BallP1(Ctx: Data, P: @+c: Ctx -> @+u: Hurw -> Type, +ctx: BallCtx1<Ctx>, +k0: B.Z) -> Type:
  match ctx:
    case BC1{c, bound}: ExSigned(bound, k1 => ExSigned(bound, k2 => ExSigned(bound, k3 => P(c, Hurw{k0, k1, k2, k3}))))

def ball_dec4(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type,
  ~dec: @+c: Ctx -> @+u: Hurw -> B.POr<&0, &0, P(c, u), B.Not(P(c, u))>, +ctx: BallCtx4<Ctx>, +k3: B.Z) ->
  B.POr<&0, &0, BallP4(Ctx, P, ctx, k3), B.Not(BallP4(Ctx, P, ctx, k3))>:
  match ctx:
    case BC4{c, _, k0, k1, k2}: dec(c, Hurw{k0, k1, k2, k3})

def ball_dec3(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type,
  ~dec: @+c: Ctx -> @+u: Hurw -> B.POr<&0, &0, P(c, u), B.Not(P(c, u))>, +ctx: BallCtx3<Ctx>, +k2: B.Z) ->
  B.POr<&0, &0, BallP3(Ctx, P, ctx, k2), B.Not(BallP3(Ctx, P, ctx, k2))>:
  match ctx:
    case BC3{+c, +bound, +k0, +k1}:
      search_z(~BallCtx4<Ctx>, ~(+x => +k3 => BallP4(Ctx, P, x, k3)), ~(+x => +k3 => ball_dec4(~Ctx, ~P, ~dec, x, k3)),
        BC4{c, bound, k0, k1, k2}, bound)

def ball_dec2(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type,
  ~dec: @+c: Ctx -> @+u: Hurw -> B.POr<&0, &0, P(c, u), B.Not(P(c, u))>, +ctx: BallCtx2<Ctx>, +k1: B.Z) ->
  B.POr<&0, &0, BallP2(Ctx, P, ctx, k1), B.Not(BallP2(Ctx, P, ctx, k1))>:
  match ctx:
    case BC2{+c, +bound, +k0}:
      search_z(~BallCtx3<Ctx>, ~(+x => +k2 => BallP3(Ctx, P, x, k2)), ~(+x => +k2 => ball_dec3(~Ctx, ~P, ~dec, x, k2)),
        BC3{c, bound, k0, k1}, bound)

def ball_dec1(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type,
  ~dec: @+c: Ctx -> @+u: Hurw -> B.POr<&0, &0, P(c, u), B.Not(P(c, u))>, +ctx: BallCtx1<Ctx>, +k0: B.Z) ->
  B.POr<&0, &0, BallP1(Ctx, P, ctx, k0), B.Not(BallP1(Ctx, P, ctx, k0))>:
  match ctx:
    case BC1{+c, +bound}:
      search_z(~BallCtx2<Ctx>, ~(+x => +k1 => BallP2(Ctx, P, x, k1)), ~(+x => +k1 => ball_dec2(~Ctx, ~P, ~dec, x, k1)),
        BC2{c, bound, k0}, bound)

def ExHurwBall(bound: Nat, -Q: @+u: Hurw -> Type) -> Type:
  ExSigned(bound, k0 => ExSigned(bound, k1 => ExSigned(bound, k2 => ExSigned(bound, k3 => Q(Hurw{k0, k1, k2, k3})))))

def search_hurw_ball.unpack(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type, +c: Ctx, +bound: Nat,
  r: B.POr<&0, &0, ExHurwBall(bound, u => P(c, u)), B.Not(ExHurwBall(bound, u => P(c, u)))>) ->
  B.POr<&0, &0, B.PEx<&2, &0, Hurw, u => P(c, u)>,
    @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, bound) ->
    @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, bound) ->
    @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, bound) ->
    @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, bound) ->
    B.Not(P(c, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))>:
  match r:
    case B.OrL{B.ExIntro{+s0, B.ExIntro{+m0, B.AndIntro{_,
                 B.ExIntro{+s1, B.ExIntro{+m1, B.AndIntro{_,
                 B.ExIntro{+s2, B.ExIntro{+m2, B.AndIntro{_,
                 B.ExIntro{+s3, B.ExIntro{+m3, B.AndIntro{_, pu}}}}}}}}}}}}}:
      B.OrL{B.ExIntro{Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}, pu}}
    case B.OrR{no}:
      B.OrR{+s0 => +m0 => h0 => +s1 => +m1 => h1 => +s2 => +m2 => h2 => +s3 => +m3 => h3 => pu =>
        no(B.ExIntro{s0, B.ExIntro{m0, B.AndIntro{h0,
           B.ExIntro{s1, B.ExIntro{m1, B.AndIntro{h1,
           B.ExIntro{s2, B.ExIntro{m2, B.AndIntro{h2,
           B.ExIntro{s3, B.ExIntro{m3, B.AndIntro{h3, pu}}}}}}}}}}}})}

def search_hurw_ball(~Ctx: Data, ~P: @+c: Ctx -> @+u: Hurw -> Type,
  ~dec: @+c: Ctx -> @+u: Hurw -> B.POr<&0, &0, P(c, u), B.Not(P(c, u))>, +c: Ctx, +bound: Nat) ->
  B.POr<&0, &0, B.PEx<&2, &0, Hurw, u => P(c, u)>,
    @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, bound) ->
    @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, bound) ->
    @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, bound) ->
    @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, bound) ->
    B.Not(P(c, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))>:
  search_hurw_ball.unpack(~Ctx, ~P, c, bound,
    search_z(~BallCtx1<Ctx>, ~(+x => +k0 => BallP1(Ctx, P, x, k0)), ~(+x => +k0 => ball_dec1(~Ctx, ~P, ~dec, x, k0)),
      BC1{c, bound}, bound))

# Proper Left Divisor predicate & Decidability
def ProperLeftDiv(a: Hurw, u: Hurw) -> Data:
  B.PAnd<&2, &2, N.NatLe(2n, hurw_norm(u)),
  B.PAnd<&2, &2, N.NatLt(hurw_norm(u), hurw_norm(a)),
                 HurwLeftDivides(u, a)>>

def proper_left_div_no1(+a: Hurw, +u: Hurw, hlt: N.NatLt(hurw_norm(u), 2n), p: ProperLeftDiv(a, u)) -> Empty:
  match p:
    case B.AndIntro{hge2, _}: N.nat_lt_not_le(hurw_norm(u), 2n, hlt, hge2)

def proper_left_div_no2(+a: Hurw, +u: Hurw, hle: N.NatLe(hurw_norm(a), hurw_norm(u)), p: ProperLeftDiv(a, u)) -> Empty:
  match p:
    case B.AndIntro{_, B.AndIntro{hlt, _}}: N.nat_lt_not_le(hurw_norm(u), hurw_norm(a), hlt, hle)

def proper_left_div_no3(+a: Hurw, +u: Hurw, ndiv: B.Not(HurwLeftDivides(u, a)), p: ProperLeftDiv(a, u)) -> Empty:
  match p:
    case B.AndIntro{_, B.AndIntro{_, hdiv}}: ndiv(hdiv)

def proper_left_div_dec.step3(+a: Hurw, +u: Hurw, hge2: N.NatLe(2n, hurw_norm(u)), hlt: N.NatLt(hurw_norm(u), hurw_norm(a)),
  d: B.POr<&2, &0, HurwLeftDivides(u, a), B.Not(HurwLeftDivides(u, a))>) ->
  B.POr<&0, &0, ProperLeftDiv(a, u), B.Not(ProperLeftDiv(a, u))>:
  match d:
    case B.OrL{hdiv}: B.OrL{B.AndIntro{hge2, B.AndIntro{hlt, hdiv}}}
    case B.OrR{ndiv}: B.OrR{p => proper_left_div_no3(a, u, ndiv, p)}

def proper_left_div_dec.step2(+a: Hurw, +u: Hurw, +hge2: N.NatLe(2n, hurw_norm(u)),
  bv: Bool, hb: {N.nat_le_bool(hurw_norm(a), hurw_norm(u)) == bv : Bool}) ->
  B.POr<&0, &0, ProperLeftDiv(a, u), B.Not(ProperLeftDiv(a, u))>:
  match bv hb:
    case True{} ht:
      +hle = N.nat_le_bool_sound(hurw_norm(a), hurw_norm(u), ht)
      B.OrR{p => proper_left_div_no2(a, u, hle, p)}
    case False{} hf:
      +hlt = N.nat_le_bool_false_sound(hurw_norm(a), hurw_norm(u), hf)
      +hge1 = N.nat_le_trans(1n, 2n, hurw_norm(u), B.ExIntro{1n, {==}}, hge2)
      proper_left_div_dec.step3(a, u, hge2, hlt, hurw_left_div_dec(u, hge1, a))

def proper_left_div_dec.step1(+a: Hurw, +u: Hurw,
  bv: Bool, hb: {N.nat_le_bool(2n, hurw_norm(u)) == bv : Bool}) ->
  B.POr<&0, &0, ProperLeftDiv(a, u), B.Not(ProperLeftDiv(a, u))>:
  match bv hb:
    case False{} hf:
      +hlt = N.nat_le_bool_false_sound(2n, hurw_norm(u), hf)
      B.OrR{p => proper_left_div_no1(a, u, hlt, p)}
    case True{} ht:
      proper_left_div_dec.step2(a, u, N.nat_le_bool_sound(2n, hurw_norm(u), ht),
        N.nat_le_bool(hurw_norm(a), hurw_norm(u)), {==})

def proper_left_div_dec(+a: Hurw, +u: Hurw) -> B.POr<&0, &0, ProperLeftDiv(a, u), B.Not(ProperLeftDiv(a, u))>:
  proper_left_div_dec.step1(a, u, N.nat_le_bool(2n, hurw_norm(u)), {==})

# Every Hurwitz quaternion `u` with `N(u) < N(a)` canonicalizes into the 4D ball `|k_t| <= 4*N(a)`
def proper_left_div_of_no_ball.go(+a: Hurw, +u: Hurw, +v: Hurw,
  hge2_u: N.NatLe(2n, hurw_norm(u)), +hlt_u: N.NatLt(hurw_norm(u), hurw_norm(a)),
  huv: hurw_eq(a, hurw_mul(u, v)),
  +k0: B.Z, +k1: B.Z, +k2: B.Z, +k3: B.Z, +hu_eq: {u == Hurw{k0, k1, k2, k3} : Hurw},
  c0: ZCanon<k0>, c1: ZCanon<k1>, c2: ZCanon<k2>, c3: ZCanon<k3>,
  bs: B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(k0)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3})))),
      B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(k1)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3})))),
      B.PAnd<&2, &2, B.Q.le(B.Q.sq(B.Q.of_z(k2)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3})))),
                     B.Q.le(B.Q.sq(B.Q.of_z(k3)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))))>>>,
  no_ball: @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, N.nat_mul(4n, hurw_norm(a))) ->
           @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, N.nat_mul(4n, hurw_norm(a))) ->
           @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, N.nat_mul(4n, hurw_norm(a))) ->
           @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, N.nat_mul(4n, hurw_norm(a))) ->
           B.Not(ProperLeftDiv(a, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))) -> Empty:
  match c0 c1 c2 c3 bs:
    case MkZCanon{+s0, +m0, +e0} MkZCanon{+s1, +m1, +e1} MkZCanon{+s2, +m2, +e2} MkZCanon{+s3, +m3, +e3}
         B.AndIntro{bs0, B.AndIntro{bs1, B.AndIntro{bs2, bs3}}}:
      +u1 = {Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)} : Hurw}
      +heq_u = {B.Eq.subst(Hurw, t => hurw_eq(t, u1), Hurw{k0, k1, k2, k3}, u, Equal.sym(Hurw, u, Hurw{k0, k1, k2, k3}, hu_eq),
        B.AndIntro{e0, B.AndIntro{e1, B.AndIntro{e2, e3}}}) : hurw_eq(u, u1)}
      +hnu = hurw_norm_congr(u, u1, heq_u)
      +h4_le = B.Q.le_mul_nonneg(N.q_of_nat(hurw_norm(u)), N.q_of_nat(hurw_norm(a)), B.Q.four(),
        N.q_of_nat_mono(hurw_norm(u), hurw_norm(a), N.nat_le_of_lt(hurw_norm(u), hurw_norm(a), hlt_u)),
        B.Q.le_of_lt(B.Q.zero(), B.Q.four(), B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==})))
      +h4_mon = B.Q.le_rw(B.Q.mul(N.q_of_nat(hurw_norm(u)), B.Q.four()), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))),
        B.Q.mul(N.q_of_nat(hurw_norm(a)), B.Q.four()), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(a))),
        B.Q.mul_comm(N.q_of_nat(hurw_norm(u)), B.Q.four()), B.Q.mul_comm(N.q_of_nat(hurw_norm(a)), B.Q.four()), h4_le)
      +hnu_k = Equal.cong(Hurw, Nat, t => hurw_norm(t), Hurw{k0, k1, k2, k3}, u, Equal.sym(Hurw, u, Hurw{k0, k1, k2, k3}, hu_eq))
      +h4_eq = B.Q.mul_congr_r(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3})), N.q_of_nat(hurw_norm(u)), N.q_of_nat_congr(hurw_norm(Hurw{k0, k1, k2, k3}), hurw_norm(u), hnu_k))
      +hm0 = mag_le_4m(k0, s0, m0, hurw_norm(a), e0, B.Q.le_trans(B.Q.sq(B.Q.of_z(k0)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(a))),
        B.Q.le_rw(B.Q.sq(B.Q.of_z(k0)), B.Q.sq(B.Q.of_z(k0)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))),
          B.Q.eq_refl(B.Q.sq(B.Q.of_z(k0))), h4_eq, bs0), h4_mon))
      +hm1 = mag_le_4m(k1, s1, m1, hurw_norm(a), e1, B.Q.le_trans(B.Q.sq(B.Q.of_z(k1)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(a))),
        B.Q.le_rw(B.Q.sq(B.Q.of_z(k1)), B.Q.sq(B.Q.of_z(k1)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))),
          B.Q.eq_refl(B.Q.sq(B.Q.of_z(k1))), h4_eq, bs1), h4_mon))
      +hm2 = mag_le_4m(k2, s2, m2, hurw_norm(a), e2, B.Q.le_trans(B.Q.sq(B.Q.of_z(k2)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(a))),
        B.Q.le_rw(B.Q.sq(B.Q.of_z(k2)), B.Q.sq(B.Q.of_z(k2)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))),
          B.Q.eq_refl(B.Q.sq(B.Q.of_z(k2))), h4_eq, bs2), h4_mon))
      +hm3 = mag_le_4m(k3, s3, m3, hurw_norm(a), e3, B.Q.le_trans(B.Q.sq(B.Q.of_z(k3)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(a))),
        B.Q.le_rw(B.Q.sq(B.Q.of_z(k3)), B.Q.sq(B.Q.of_z(k3)), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(Hurw{k0, k1, k2, k3}))), B.Q.mul(B.Q.four(), N.q_of_nat(hurw_norm(u))),
          B.Q.eq_refl(B.Q.sq(B.Q.of_z(k3))), h4_eq, bs3), h4_mon))
      +hdiv1 = hurw_eq_trans(a, hurw_mul(u, v), hurw_mul(u1, v), huv, hurw_mul_congr(u, u1, v, v, heq_u, hurw_eq_refl(v)))
      no_ball(s0, m0, hm0, s1, m1, hm1, s2, m2, hm2, s3, m3, hm3,
        B.AndIntro{N.nat_le_rew_r(2n, hurw_norm(u), hurw_norm(u1), hnu, hge2_u),
        B.AndIntro{B.Eq.subst(Nat, t => N.NatLt(t, hurw_norm(a)), hurw_norm(u), hurw_norm(u1), hnu, hlt_u),
                   B.ExIntro{v, hdiv1}}})

def proper_left_div_of_no_ball(+a: Hurw, +u: Hurw, +v: Hurw,
  hge2_u: N.NatLe(2n, hurw_norm(u)), hlt_u: N.NatLt(hurw_norm(u), hurw_norm(a)),
  huv: hurw_eq(a, hurw_mul(u, v)),
  no_ball: @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, N.nat_mul(4n, hurw_norm(a))) ->
           @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, N.nat_mul(4n, hurw_norm(a))) ->
           @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, N.nat_mul(4n, hurw_norm(a))) ->
           @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, N.nat_mul(4n, hurw_norm(a))) ->
           B.Not(ProperLeftDiv(a, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))) -> Empty:
  match u hge2_u hlt_u huv:
    case Hurw{+k0, +k1, +k2, +k3} hge2_u hlt_u huv:
      proper_left_div_of_no_ball.go(a, Hurw{k0, k1, k2, k3}, v, hge2_u, hlt_u, huv,
        k0, k1, k2, k3, {==}, z_canon(k0), z_canon(k1), z_canon(k2), z_canon(k3),
        hurw_coord_sq_bounds(Hurw{k0, k1, k2, k3}), no_ball)

def nat_lt_zero_elim(+x: Nat, hlt: N.NatLt(x, 0n)) -> Empty:
  match hlt:
    case B.ExIntro{+d, hd}: N.nat_succ_ne_zero(Nat.add(x, d), hd)

# Arithmetic helper: if `nu * nv == na` with `2 <= nu < na`, then `2 <= nv < na`!
def factor_norm_bounds.v(+nu: Nat, +nv: Nat, +na: Nat,
  hnu2: N.NatLe(2n, nu), hnu_lt: N.NatLt(nu, na), hprod: {N.nat_mul(nu, nv) == na : Nat}) ->
  B.PAnd<&2, &2, N.NatLe(2n, nv), N.NatLt(nv, na)>:
  match nv hprod:
    case 0n h0:
      +ha0 = Equal.trans(Nat, 0n, N.nat_mul(nu, 0n), na, Equal.sym(Nat, N.nat_mul(nu, 0n), 0n, N.nat_mul_zero_r(nu)), h0)
      +hlt0 = N.nat_lt_rew_r(nu, na, 0n, Equal.sym(Nat, 0n, na, ha0), hnu_lt)
      B.Empty.elim(B.PAnd<&2, &2, N.NatLe(2n, 0n), N.NatLt(0n, na)>, nat_lt_zero_elim(nu, hlt0))
    case 1n h1:
      +heq = Equal.trans(Nat, nu, N.nat_mul(nu, 1n), na, Equal.sym(Nat, N.nat_mul(nu, 1n), nu, N.nat_mul_one_r(nu)), h1)
      B.Empty.elim(B.PAnd<&2, &2, N.NatLe(2n, 1n), N.NatLt(1n, na)>,
        N.nat_lt_irrefl(nu, N.nat_lt_rew_r(nu, na, nu, Equal.sym(Nat, nu, na, heq), hnu_lt)))
    case 2n+v2 h2:
      match hnu2:
        case B.ExIntro{+u2, hu2}:
          +hge2 = {B.ExIntro{v2, {==}} : N.NatLe(2n, 2n+v2)}
          +hprod2 = Equal.trans(Nat, N.nat_mul(2n+u2, 2n+v2), N.nat_mul(nu, 2n+v2), na,
            Equal.cong(Nat, Nat, t => N.nat_mul(t, 2n+v2), 2n+u2, nu, hu2), h2)
          +hlt_v = {B.ExIntro{Nat.add(1n+v2, N.nat_mul(u2, 2n+v2)),
            Equal.trans(Nat, 1n+Nat.add(2n+v2, Nat.add(1n+v2, N.nat_mul(u2, 2n+v2))),
              Nat.add(2n+v2, Nat.add(2n+v2, N.nat_mul(u2, 2n+v2))), na,
              Equal.sym(Nat, Nat.add(2n+v2, Nat.add(2n+v2, N.nat_mul(u2, 2n+v2))),
                1n+Nat.add(2n+v2, Nat.add(1n+v2, N.nat_mul(u2, 2n+v2))),
                N.nat_add_succ_r(2n+v2, Nat.add(1n+v2, N.nat_mul(u2, 2n+v2)))), hprod2)} : N.NatLt(2n+v2, na)}
          B.AndIntro{hge2, hlt_v}

def irred_of_no_ball.split(+a: Hurw, +u: Hurw, +v: Hurw,
  hge2_a: N.NatLe(2n, hurw_norm(a)), +huv: hurw_eq(a, hurw_mul(u, v)),
  +nu: Nat, hnu: {hurw_norm(u) == nu : Nat},
  +nv: Nat, hnv: {hurw_norm(v) == nv : Nat},
  no_ball: @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, N.nat_mul(4n, hurw_norm(a))) ->
           @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, N.nat_mul(4n, hurw_norm(a))) ->
           @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, N.nat_mul(4n, hurw_norm(a))) ->
           @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, N.nat_mul(4n, hurw_norm(a))) ->
           B.Not(ProperLeftDiv(a, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))) ->
  B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>:
  match nu hnu nv hnv:
    case 0n hu0 _ _:
      +hprod = Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(hurw_mul(u, v)), hurw_norm(a),
        Equal.sym(Nat, hurw_norm(hurw_mul(u, v)), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm_mul(u, v)),
        hurw_norm_congr(hurw_mul(u, v), a, hurw_eq_sym(a, hurw_mul(u, v), huv)))
      +ha0 = Equal.trans(Nat, 0n, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(a),
        Equal.cong(Nat, Nat, t => N.nat_mul(t, hurw_norm(v)), 0n, hurw_norm(u), Equal.sym(Nat, hurw_norm(u), 0n, hu0)), hprod)
      B.Empty.elim(B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>,
        N.nat_ge1_zero_elim(N.nat_le_rew_r(1n, hurw_norm(a), 0n, Equal.sym(Nat, 0n, hurw_norm(a), ha0),
          N.nat_le_trans(1n, 2n, hurw_norm(a), B.ExIntro{1n, {==}}, hge2_a))))
    case 1n hu1 _ _: B.OrL{hu1}
    case 2n+u2 hu2 0n hv0:
      +hprod = Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(hurw_mul(u, v)), hurw_norm(a),
        Equal.sym(Nat, hurw_norm(hurw_mul(u, v)), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm_mul(u, v)),
        hurw_norm_congr(hurw_mul(u, v), a, hurw_eq_sym(a, hurw_mul(u, v), huv)))
      +ha0 = Equal.trans(Nat, 0n, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(a),
        Equal.trans(Nat, 0n, N.nat_mul(hurw_norm(u), 0n), N.nat_mul(hurw_norm(u), hurw_norm(v)),
          Equal.sym(Nat, N.nat_mul(hurw_norm(u), 0n), 0n, N.nat_mul_zero_r(hurw_norm(u))),
          Equal.cong(Nat, Nat, t => N.nat_mul(hurw_norm(u), t), 0n, hurw_norm(v), Equal.sym(Nat, hurw_norm(v), 0n, hv0))), hprod)
      B.Empty.elim(B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>,
        N.nat_ge1_zero_elim(N.nat_le_rew_r(1n, hurw_norm(a), 0n, Equal.sym(Nat, 0n, hurw_norm(a), ha0),
          N.nat_le_trans(1n, 2n, hurw_norm(a), B.ExIntro{1n, {==}}, hge2_a))))
    case 2n+u2 _ 1n hv1: B.OrR{hv1}
    case 2n+u2 +hu2 2n+v2 +hv2:
      +hprod = Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(hurw_mul(u, v)), hurw_norm(a),
        Equal.sym(Nat, hurw_norm(hurw_mul(u, v)), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm_mul(u, v)),
        hurw_norm_congr(hurw_mul(u, v), a, hurw_eq_sym(a, hurw_mul(u, v), huv)))
      +hge2_u = N.nat_le_rew_r(2n, 2n+u2, hurw_norm(u), Equal.sym(Nat, hurw_norm(u), 2n+u2, hu2), B.ExIntro{u2, {==}})
      +hprod2 = Equal.trans(Nat, N.nat_mul(2n+v2, 2n+u2), N.nat_mul(2n+u2, 2n+v2), hurw_norm(a),
        N.nat_mul_comm(2n+v2, 2n+u2),
        Equal.trans(Nat, N.nat_mul(2n+u2, 2n+v2), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(a),
          N.nat_mul_cong(2n+u2, hurw_norm(u), 2n+v2, hurw_norm(v),
            Equal.sym(Nat, hurw_norm(u), 2n+u2, hu2), Equal.sym(Nat, hurw_norm(v), 2n+v2, hv2)), hprod))
      +hlt_u2 = {B.ExIntro{Nat.add(1n+u2, N.nat_mul(v2, 2n+u2)),
        Equal.trans(Nat, 1n+Nat.add(2n+u2, Nat.add(1n+u2, N.nat_mul(v2, 2n+u2))),
          Nat.add(2n+u2, Nat.add(2n+u2, N.nat_mul(v2, 2n+u2))), hurw_norm(a),
          Equal.sym(Nat, Nat.add(2n+u2, Nat.add(2n+u2, N.nat_mul(v2, 2n+u2))),
            1n+Nat.add(2n+u2, Nat.add(1n+u2, N.nat_mul(v2, 2n+u2))),
            N.nat_add_succ_r(2n+u2, Nat.add(1n+u2, N.nat_mul(v2, 2n+u2)))), hprod2)} : N.NatLt(2n+u2, hurw_norm(a))}
      +hlt_u = B.Eq.subst(Nat, t => N.NatLt(t, hurw_norm(a)), 2n+u2, hurw_norm(u), Equal.sym(Nat, hurw_norm(u), 2n+u2, hu2), hlt_u2)
      B.Empty.elim(B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>,
        proper_left_div_of_no_ball(a, u, v, hge2_u, hlt_u, huv, no_ball))

# Hurwitz Factor Lists, Products & Constructive Factorization Theorems
def hurw_prod(fs: List<&2, Hurw>) -> Hurw:
  match fs:
    case Nil{}: hurw_one()
    case Con{p, rest}: hurw_mul(p, hurw_prod(rest))

def hurw_list_append(xs: List<&2, Hurw>, ys: List<&2, Hurw>) -> List<&2, Hurw>:
  match xs:
    case Nil{}: ys
    case Con{x, rest}: Con{x, hurw_list_append(rest, ys)}

def hurw_prod_append(+xs: List<&2, Hurw>, +ys: List<&2, Hurw>) ->
  hurw_eq(hurw_prod(hurw_list_append(xs, ys)), hurw_mul(hurw_prod(xs), hurw_prod(ys))):
  match xs:
    case Nil{}: hurw_eq_sym(hurw_mul(hurw_one(), hurw_prod(ys)), hurw_prod(ys), hurw_mul_one_l(hurw_prod(ys)))
    case Con{+x, +rest}:
      hurw_eq_trans(hurw_mul(x, hurw_prod(hurw_list_append(rest, ys))),
        hurw_mul(x, hurw_mul(hurw_prod(rest), hurw_prod(ys))),
        hurw_mul(hurw_mul(x, hurw_prod(rest)), hurw_prod(ys)),
        hurw_mul_congr(x, x, hurw_prod(hurw_list_append(rest, ys)), hurw_mul(hurw_prod(rest), hurw_prod(ys)),
          hurw_eq_refl(x), hurw_prod_append(rest, ys)),
        hurw_eq_sym(hurw_mul(hurw_mul(x, hurw_prod(rest)), hurw_prod(ys)),
          hurw_mul(x, hurw_mul(hurw_prod(rest), hurw_prod(ys))), hurw_mul_assoc(x, hurw_prod(rest), hurw_prod(ys))))

def AllHurwIrreducible(fs: List<&2, Hurw>) -> Type:
  match fs:
    case Nil{}: Unit
    case Con{p, rest}: B.PAnd<&0, &0, IsHurwIrreducible(p), AllHurwIrreducible(rest)>

def all_hurw_irred_append(+xs: List<&2, Hurw>, +ys: List<&2, Hurw>,
  hxs: AllHurwIrreducible(xs), hys: AllHurwIrreducible(ys)) -> AllHurwIrreducible(hurw_list_append(xs, ys)):
  match xs hxs:
    case Nil{} _: hys
    case Con{+x, +rest} B.AndIntro{hx, hrest}: B.AndIntro{hx, all_hurw_irred_append(rest, ys, hrest, hys)}

def HurwListNonEmpty(fs: List<&2, Hurw>) -> Data:
  match fs:
    case Nil{}: Empty
    case Con{_, _}: Unit

def hurw_append_nonempty(+xs: List<&2, Hurw>, +ys: List<&2, Hurw>, hne: HurwListNonEmpty(xs)) ->
  HurwListNonEmpty(hurw_list_append(xs, ys)):
  match xs hne:
    case Nil{} e: B.Empty.elim(HurwListNonEmpty(ys), e)
    case Con{_, _} _: Unit{}

type HurwFactorization<-a: Hurw> is Type:
  MkHurwFactorization{
    fs: List<&2, Hurw>,
    hne: HurwListNonEmpty(fs),
    hirred: AllHurwIrreducible(fs),
    hprod: hurw_eq(a, hurw_prod(fs))
  }

def hurw_factorize_ge2.combine(+a: Hurw, +u: Hurw, +v: Hurw, huv: hurw_eq(a, hurw_mul(u, v)),
  fu: HurwFactorization<u>, fv: HurwFactorization<v>) -> HurwFactorization<a>:
  match fu fv:
    case MkHurwFactorization{+fsu, hneu, hiu, hpu} MkHurwFactorization{+fsv, _, hiv, hpv}:
      MkHurwFactorization{
        hurw_list_append(fsu, fsv),
        hurw_append_nonempty(fsu, fsv, hneu),
        all_hurw_irred_append(fsu, fsv, hiu, hiv),
        hurw_eq_trans(a, hurw_mul(u, v), hurw_prod(hurw_list_append(fsu, fsv)), huv,
          hurw_eq_trans(hurw_mul(u, v), hurw_mul(hurw_prod(fsu), hurw_prod(fsv)), hurw_prod(hurw_list_append(fsu, fsv)),
            hurw_mul_congr(u, hurw_prod(fsu), v, hurw_prod(fsv), hpu, hpv),
            hurw_eq_sym(hurw_prod(hurw_list_append(fsu, fsv)), hurw_mul(hurw_prod(fsu), hurw_prod(fsv)), hurw_prod_append(fsu, fsv))))}

def hurw_factorize_ge2.split_v(+f1: Nat, +a: Hurw, +u: Hurw, +v: Hurw,
  hge2_u: N.NatLe(2n, hurw_norm(u)), hlt_u: N.NatLt(hurw_norm(u), hurw_norm(a)),
  huv: hurw_eq(a, hurw_mul(u, v)), +hle: N.NatLe(hurw_norm(a), 1n+f1),
  rec1: @+x: Hurw -> N.NatLe(2n, hurw_norm(x)) -> N.NatLe(hurw_norm(x), f1) -> HurwFactorization<x>,
  rec2: @+x: Hurw -> N.NatLe(2n, hurw_norm(x)) -> N.NatLe(hurw_norm(x), f1) -> HurwFactorization<x>,
  vb: B.PAnd<&2, &2, N.NatLe(2n, hurw_norm(v)), N.NatLt(hurw_norm(v), hurw_norm(a))>) -> HurwFactorization<a>:
  match vb:
    case B.AndIntro{hge2_v, hlt_v}:
      +hle_u = N.nat_le_of_lt_le_succ(hurw_norm(u), hurw_norm(a), f1, hlt_u, hle)
      +hle_v = N.nat_le_of_lt_le_succ(hurw_norm(v), hurw_norm(a), f1, hlt_v, hle)
      hurw_factorize_ge2.combine(a, u, v, huv, rec1(u, hge2_u, hle_u), rec2(v, hge2_v, hle_v))

def hurw_factorize_ge2.step(+f1: Nat, +a: Hurw, +hge2: N.NatLe(2n, hurw_norm(a)), +hle: N.NatLe(hurw_norm(a), 1n+f1),
  rec1: @+x: Hurw -> N.NatLe(2n, hurw_norm(x)) -> N.NatLe(hurw_norm(x), f1) -> HurwFactorization<x>,
  rec2: @+x: Hurw -> N.NatLe(2n, hurw_norm(x)) -> N.NatLe(hurw_norm(x), f1) -> HurwFactorization<x>,
  res: B.POr<&0, &0, B.PEx<&2, &0, Hurw, u => ProperLeftDiv(a, u)>,
    @+s0: Bool -> @+m0: Nat -> N.NatLe(m0, N.nat_mul(4n, hurw_norm(a))) ->
    @+s1: Bool -> @+m1: Nat -> N.NatLe(m1, N.nat_mul(4n, hurw_norm(a))) ->
    @+s2: Bool -> @+m2: Nat -> N.NatLe(m2, N.nat_mul(4n, hurw_norm(a))) ->
    @+s3: Bool -> @+m3: Nat -> N.NatLe(m3, N.nat_mul(4n, hurw_norm(a))) ->
    B.Not(ProperLeftDiv(a, Hurw{z_signed(s0, m0), z_signed(s1, m1), z_signed(s2, m2), z_signed(s3, m3)}))>) ->
  HurwFactorization<a>:
  match res:
    case B.OrL{B.ExIntro{+u, B.AndIntro{+hge2_u, B.AndIntro{+hlt_u, B.ExIntro{+v, +huv}}}}}:
      +hprod_n = Equal.trans(Nat, N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm(hurw_mul(u, v)), hurw_norm(a),
        Equal.sym(Nat, hurw_norm(hurw_mul(u, v)), N.nat_mul(hurw_norm(u), hurw_norm(v)), hurw_norm_mul(u, v)),
        hurw_norm_congr(hurw_mul(u, v), a, hurw_eq_sym(a, hurw_mul(u, v), huv)))
      hurw_factorize_ge2.split_v(f1, a, u, v, hge2_u, hlt_u, huv, hle, rec1, rec2,
        factor_norm_bounds.v(hurw_norm(u), hurw_norm(v), hurw_norm(a), hge2_u, hlt_u, hprod_n))
    case B.OrR{no_ball}:
      hirred = {B.AndIntro{hge2,
        +u => +v => huv => irred_of_no_ball.split(a, u, v, hge2, huv, hurw_norm(u), {==}, hurw_norm(v), {==}, no_ball)} : IsHurwIrreducible(a)}
      MkHurwFactorization{Con{a, Nil{}}, Unit{}, B.AndIntro{hirred, Unit{}},
        hurw_eq_sym(hurw_mul(a, hurw_one()), a, hurw_mul_one_r(a))}

def hurw_factorize_ge2.go(+fuel: Nat, +a: Hurw, hge2: N.NatLe(2n, hurw_norm(a)), hle: N.NatLe(hurw_norm(a), fuel)) -> HurwFactorization<a>:
  match fuel hle:
    case 0n hle0:
      B.Empty.elim(HurwFactorization<a>,
        N.nat_ge1_zero_elim(N.nat_le_rew_r(1n, hurw_norm(a), 0n, N.nat_le_zero_eq(hurw_norm(a), hle0),
          N.nat_le_trans(1n, 2n, hurw_norm(a), B.ExIntro{1n, {==}}, hge2))))
    case 1n+f1 hle1:
      hurw_factorize_ge2.step(f1, a, hge2, hle1,
        +x => h2 => hf => hurw_factorize_ge2.go(f1, x, h2, hf),
        +x => h2 => hf => hurw_factorize_ge2.go(f1, x, h2, hf),
        search_hurw_ball(~Hurw, ~(+c => +u => ProperLeftDiv(c, u)), ~(+c => +u => proper_left_div_dec(c, u)), a, N.nat_mul(4n, hurw_norm(a))))

# THEOREM 2C (CONSTRUCTIVE HURWITZ IRREDUCIBLE FACTORIZATION FOR EVERY `N(a) >= 2`):
def hurw_factorize_ge2(+a: Hurw, hge2: N.NatLe(2n, hurw_norm(a))) -> HurwFactorization<a>:
  hurw_factorize_ge2.go(hurw_norm(a), a, hge2, N.nat_le_refl(hurw_norm(a)))

# Unified Factorization Record for ALL Nonzero Hurwitz Quaternions (`N(a) >= 1`)
type HurwUnitFactorization<-a: Hurw> is Type:
  MkHurwUnitFactorization{
    unit: Hurw,
    hunit: IsHurwUnit(unit),
    fs: List<&2, Hurw>,
    hirred: AllHurwIrreducible(fs),
    hprod: hurw_eq(a, hurw_mul(unit, hurw_prod(fs)))
  }

def hurw_factorize.of_ge2(+a: Hurw, pf: HurwFactorization<a>) -> HurwUnitFactorization<a>:
  match pf:
    case MkHurwFactorization{+fs, _, hirred, hprod}:
      MkHurwUnitFactorization{hurw_one(), {==}, fs, hirred,
        hurw_eq_trans(a, hurw_prod(fs), hurw_mul(hurw_one(), hurw_prod(fs)), hprod,
          hurw_eq_sym(hurw_mul(hurw_one(), hurw_prod(fs)), hurw_prod(fs), hurw_mul_one_l(hurw_prod(fs))))}

def hurw_factorize.go(+a: Hurw, +na: Nat, hna: {hurw_norm(a) == na : Nat}, hpos: N.NatLe(1n, na)) -> HurwUnitFactorization<a>:
  match na hna hpos:
    case 0n _ h0: B.Empty.elim(HurwUnitFactorization<a>, N.nat_ge1_zero_elim(h0))
    case 1n h1 _:
      MkHurwUnitFactorization{a, h1, Nil{}, Unit{}, hurw_eq_sym(hurw_mul(a, hurw_one()), a, hurw_mul_one_r(a))}
    case 2n+n2 h2 _:
      +hge2 = N.nat_le_rew_r(2n, 2n+n2, hurw_norm(a), Equal.sym(Nat, hurw_norm(a), 2n+n2, h2), B.ExIntro{n2, {==}})
      hurw_factorize.of_ge2(a, hurw_factorize_ge2(a, hge2))

# THEOREM 2D (FULL CONSTRUCTIVE HURWITZ PRIME FACTORIZATION FOR EVERY `N(a) >= 1`):
def hurw_factorize(+a: Hurw, hpos: N.NatLe(1n, hurw_norm(a))) -> HurwUnitFactorization<a>:
  hurw_factorize.go(a, hurw_norm(a), {==}, hpos)


# ============================================================================
# PART 2 — UNIFIED POLYMORPHIC ω-COMPLETENESS OVER `(Domain, EquiCat)`
#          (COMPASS OF TIME LOGIC)
# ============================================================================

# ----------------------------------------------------------------------------
# 5. Polymorphic First-Order Tait-NNF Signature, Formulas, Semantics &
#    Universal Infinitary ω-Calculus (`PolySig`, `PolyForm`, `PolyOmegaProof`)
# ----------------------------------------------------------------------------

type PolySig is Type:
  MkPolySig{
    D: Data,
    Rel: Data,
    eval_rel: @+env: List<&2, D> -> @+r: Rel -> Bool,
    Sem: @+env: List<&2, D> -> @+r: Rel -> Data,
    sem_sound: @+env: List<&2, D> -> @+r: Rel -> {eval_rel(env, r) == True{} : Bool} -> Sem(env, r),
    sem_complete: @+env: List<&2, D> -> @+r: Rel -> Sem(env, r) -> {eval_rel(env, r) == True{} : Bool},
    RelMonotone: Rel,
    RelFalse: Rel,
    false_refuted: @+env: List<&2, D> -> Sem(env, RelFalse) -> Empty
  }

def PolySig.D(Sig: PolySig) -> Data:
  match Sig:
    case MkPolySig{D, _, _, _, _, _, _, _, _}: D

def PolySig.Rel(Sig: PolySig) -> Data:
  match Sig:
    case MkPolySig{_, Rel, _, _, _, _, _, _, _}: Rel

def PolySig.eval_rel(Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig)) -> Bool:
  match Sig:
    case MkPolySig{_, _, eval_rel, _, _, _, _, _, _}: eval_rel(env, r)

def PolySig.Sem(Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig)) -> Data:
  match Sig:
    case MkPolySig{_, _, _, Sem, _, _, _, _, _}: Sem(env, r)

def PolySig.sem_sound(Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  h: {PolySig.eval_rel(Sig, env, r) == True{} : Bool}) -> PolySig.Sem(Sig, env, r):
  match Sig:
    case MkPolySig{_, _, _, _, sem_sound, _, _, _, _}: sem_sound(env, r, h)

def PolySig.sem_complete(Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  h: PolySig.Sem(Sig, env, r)) -> {PolySig.eval_rel(Sig, env, r) == True{} : Bool}:
  match Sig:
    case MkPolySig{_, _, _, _, _, sem_complete, _, _, _}: sem_complete(env, r, h)

def PolySig.RelMonotone(Sig: PolySig) -> PolySig.Rel(Sig):
  match Sig:
    case MkPolySig{_, _, _, _, _, _, RelMonotone, _, _}: RelMonotone

def PolySig.RelFalse(Sig: PolySig) -> PolySig.Rel(Sig):
  match Sig:
    case MkPolySig{_, _, _, _, _, _, _, RelFalse, _}: RelFalse

def PolySig.false_refuted(Sig: PolySig, +env: List<&2, PolySig.D(Sig)>,
  h: PolySig.Sem(Sig, env, PolySig.RelFalse(Sig))) -> Empty:
  match Sig:
    case MkPolySig{_, _, _, _, _, _, _, _, false_refuted}: false_refuted(env, h)

# Polymorphic Tait-NNF First-Order Formulas (`PolyForm<Rel>` is `Data`!)
type PolyForm<-Rel: Data> is Data:
  PAtom{r: Rel}
  PNegAtom{r: Rel}
  PAnd{a: PolyForm<Rel>, b: PolyForm<Rel>}
  POr{a: PolyForm<Rel>, b: PolyForm<Rel>}
  PAll{body: PolyForm<Rel>}
  PEx{body: PolyForm<Rel>}

def PolyFalse(Sig: PolySig) -> PolyForm<PolySig.Rel(Sig)>:
  PAtom{PolySig.RelFalse(Sig)}

def PolyMonotone(Sig: PolySig) -> PolyForm<PolySig.Rel(Sig)>:
  PAll{PAtom{PolySig.RelMonotone(Sig)}}

# Syntactic De Morgan Negation & Exact Involution for ANY `Rel : Data`
def poly_neg(-Rel: Data, phi: PolyForm<Rel>) -> PolyForm<Rel>:
  match phi:
    case PAtom{r}: PNegAtom{r}
    case PNegAtom{r}: PAtom{r}
    case PAnd{a, b}: POr{poly_neg(Rel, a), poly_neg(Rel, b)}
    case POr{a, b}: PAnd{poly_neg(Rel, a), poly_neg(Rel, b)}
    case PAll{body}: PEx{poly_neg(Rel, body)}
    case PEx{body}: PAll{poly_neg(Rel, body)}

def poly_and_congr(-Rel: Data, -a1: PolyForm<Rel>, -a2: PolyForm<Rel>, -b1: PolyForm<Rel>, -b2: PolyForm<Rel>,
  ha: {a1 == a2 : PolyForm<Rel>}, hb: {b1 == b2 : PolyForm<Rel>}) -> {PAnd{a1, b1} == PAnd{a2, b2} : PolyForm<Rel>}:
  %ha : {PAnd{a1, b1} == PAnd{_, b2} : PolyForm<Rel>}
  %hb : {PAnd{a1, b1} == PAnd{a1, _} : PolyForm<Rel>}
  {==}

def poly_or_congr(-Rel: Data, -a1: PolyForm<Rel>, -a2: PolyForm<Rel>, -b1: PolyForm<Rel>, -b2: PolyForm<Rel>,
  ha: {a1 == a2 : PolyForm<Rel>}, hb: {b1 == b2 : PolyForm<Rel>}) -> {POr{a1, b1} == POr{a2, b2} : PolyForm<Rel>}:
  %ha : {POr{a1, b1} == POr{_, b2} : PolyForm<Rel>}
  %hb : {POr{a1, b1} == POr{a1, _} : PolyForm<Rel>}
  {==}

def poly_neg_involutive(-Rel: Data, +phi: PolyForm<Rel>) -> {poly_neg(Rel, poly_neg(Rel, phi)) == phi : PolyForm<Rel>}:
  match phi:
    case PAtom{_}: {==}
    case PNegAtom{_}: {==}
    case PAnd{+a, +b}: poly_and_congr(Rel, poly_neg(Rel, poly_neg(Rel, a)), a, poly_neg(Rel, poly_neg(Rel, b)), b,
      poly_neg_involutive(Rel, a), poly_neg_involutive(Rel, b))
    case POr{+a, +b}: poly_or_congr(Rel, poly_neg(Rel, poly_neg(Rel, a)), a, poly_neg(Rel, poly_neg(Rel, b)), b,
      poly_neg_involutive(Rel, a), poly_neg_involutive(Rel, b))
    case PAll{+body}: Equal.cong(PolyForm<Rel>, PolyForm<Rel>, x => PAll{x}, poly_neg(Rel, poly_neg(Rel, body)), body, poly_neg_involutive(Rel, body))
    case PEx{+body}: Equal.cong(PolyForm<Rel>, PolyForm<Rel>, x => PEx{x}, poly_neg(Rel, poly_neg(Rel, body)), body, poly_neg_involutive(Rel, body))

# Polymorphic Semantic Truth `PolyHolds`
def PolyHolds(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>, +env: List<&2, PolySig.D(Sig)>) -> Type:
  match phi:
    case PAtom{r}: PolySig.Sem(Sig, env, r)
    case PNegAtom{r}: B.Not(PolySig.Sem(Sig, env, r))
    case PAnd{a, b}: B.PAnd<&0, &0, PolyHolds(~Sig, a, env), PolyHolds(~Sig, b, env)>
    case POr{a, b}: B.POr<&0, &0, PolyHolds(~Sig, a, env), PolyHolds(~Sig, b, env)>
    case PAll{body}: @+x: PolySig.D(Sig) -> PolyHolds(~Sig, body, Con{x, env})
    case PEx{body}: B.PEx<&2, &0, PolySig.D(Sig), x => PolyHolds(~Sig, body, Con{x, env})>

def PolySentenceHolds(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>) -> Type:
  PolyHolds(~Sig, phi, Nil{})

# Universal Infinitary ω-Calculus `PolyOmegaProof<Sig, env, phi>` with ONE ω-rule `PolyPOmegaAll`
type PolyOmegaProof<-Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, -phi: PolyForm<PolySig.Rel(Sig)>> is Type:
  PolyPAtom{r: PolySig.Rel(Sig), eq: {phi == PAtom{r} : PolyForm<PolySig.Rel(Sig)>}, dec: {PolySig.eval_rel(Sig, env, r) == True{} : Bool}}
  PolyPNegAtom{r: PolySig.Rel(Sig), eq: {phi == PNegAtom{r} : PolyForm<PolySig.Rel(Sig)>}, dec: {PolySig.eval_rel(Sig, env, r) == False{} : Bool}}
  PolyPAndIntro{a: PolyForm<PolySig.Rel(Sig)>, b: PolyForm<PolySig.Rel(Sig)>, eq: {phi == PAnd{a, b} : PolyForm<PolySig.Rel(Sig)>},
    da: PolyOmegaProof<Sig, env, a>, db: PolyOmegaProof<Sig, env, b>}
  PolyPOrIntroL{a: PolyForm<PolySig.Rel(Sig)>, b: PolyForm<PolySig.Rel(Sig)>, eq: {phi == POr{a, b} : PolyForm<PolySig.Rel(Sig)>},
    da: PolyOmegaProof<Sig, env, a>}
  PolyPOrIntroR{a: PolyForm<PolySig.Rel(Sig)>, b: PolyForm<PolySig.Rel(Sig)>, eq: {phi == POr{a, b} : PolyForm<PolySig.Rel(Sig)>},
    db: PolyOmegaProof<Sig, env, b>}
  PolyPOmegaAll{body: PolyForm<PolySig.Rel(Sig)>, eq: {phi == PAll{body} : PolyForm<PolySig.Rel(Sig)>},
    all: @+x: PolySig.D(Sig) -> PolyOmegaProof<Sig, Con{x, env}, body>}
  PolyPExIntro{body: PolyForm<PolySig.Rel(Sig)>, x: PolySig.D(Sig), eq: {phi == PEx{body} : PolyForm<PolySig.Rel(Sig)>},
    wit: PolyOmegaProof<Sig, Con{x, env}, body>}

def PolySentenceProof(-Sig: PolySig, -phi: PolyForm<PolySig.Rel(Sig)>) -> Type:
  PolyOmegaProof<Sig, Nil{}, phi>

def poly_proof_of_eq(-Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, -phi: PolyForm<PolySig.Rel(Sig)>, -psi: PolyForm<PolySig.Rel(Sig)>,
  eq: {phi == psi : PolyForm<PolySig.Rel(Sig)>}, d: PolyOmegaProof<Sig, env, psi>) -> PolyOmegaProof<Sig, env, phi>:
  %Equal.sym(PolyForm<PolySig.Rel(Sig)>, phi, psi, eq) : PolyOmegaProof<Sig, env, _>
  d

# Canonical Inversion Lemma for `PolyOmegaProof`
def PolyOmegaStep(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>, +env: List<&2, PolySig.D(Sig)>) -> Type:
  match phi:
    case PAtom{r}: {PolySig.eval_rel(Sig, env, r) == True{} : Bool}
    case PNegAtom{r}: {PolySig.eval_rel(Sig, env, r) == False{} : Bool}
    case PAnd{a, b}: B.PAnd<&0, &0, PolyOmegaProof<Sig, env, a>, PolyOmegaProof<Sig, env, b>>
    case POr{a, b}: B.POr<&0, &0, PolyOmegaProof<Sig, env, a>, PolyOmegaProof<Sig, env, b>>
    case PAll{body}: @+x: PolySig.D(Sig) -> PolyOmegaProof<Sig, Con{x, env}, body>
    case PEx{body}: B.PEx<&2, &0, PolySig.D(Sig), x => PolyOmegaProof<Sig, Con{x, env}, body>>

def poly_step_of_eq(~Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, -phi: PolyForm<PolySig.Rel(Sig)>, -psi: PolyForm<PolySig.Rel(Sig)>,
  eq: {phi == psi : PolyForm<PolySig.Rel(Sig)>}, s: PolyOmegaStep(~Sig, psi, env)) -> PolyOmegaStep(~Sig, phi, env):
  %Equal.sym(PolyForm<PolySig.Rel(Sig)>, phi, psi, eq) : PolyOmegaStep(~Sig, _, env)
  s

def poly_omega_invert(~Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, -phi: PolyForm<PolySig.Rel(Sig)>,
  d: PolyOmegaProof<Sig, env, phi>) -> PolyOmegaStep(~Sig, phi, env):
  match d:
    case PolyPAtom{r, eq, dec}: poly_step_of_eq(~Sig, env, phi, PAtom{r}, eq, dec)
    case PolyPNegAtom{r, eq, dec}: poly_step_of_eq(~Sig, env, phi, PNegAtom{r}, eq, dec)
    case PolyPAndIntro{a, b, eq, da, db}: poly_step_of_eq(~Sig, env, phi, PAnd{a, b}, eq, B.AndIntro{da, db})
    case PolyPOrIntroL{a, b, eq, da}: poly_step_of_eq(~Sig, env, phi, POr{a, b}, eq, B.OrL{da})
    case PolyPOrIntroR{a, b, eq, db}: poly_step_of_eq(~Sig, env, phi, POr{a, b}, eq, B.OrR{db})
    case PolyPOmegaAll{body, eq, all}: poly_step_of_eq(~Sig, env, phi, PAll{body}, eq, all)
    case PolyPExIntro{body, x, eq, wit}: poly_step_of_eq(~Sig, env, phi, PEx{body}, eq, B.ExIntro{x, wit})

# ----------------------------------------------------------------------------
# 6. Universal Metatheorems Proved ONCE AND FOR ALL for EVERY `Sig : PolySig`
# ----------------------------------------------------------------------------

def poly_neg_atom_sound(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  hf: {PolySig.eval_rel(Sig, env, r) == False{} : Bool}) -> B.Not(PolySig.Sem(Sig, env, r)):
  hs => B.Bool.true_ne_false(
    Equal.trans(Bool, True{}, PolySig.eval_rel(Sig, env, r), False{},
      Equal.sym(Bool, PolySig.eval_rel(Sig, env, r), True{}, PolySig.sem_complete(Sig, env, r, hs)), hf))

def poly_neg_atom_complete.go(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  bv: Bool, hb: {PolySig.eval_rel(Sig, env, r) == bv : Bool},
  hn: B.Not(PolySig.Sem(Sig, env, r))) -> {PolySig.eval_rel(Sig, env, r) == False{} : Bool}:
  match bv hb:
    case True{} ht: B.Empty.elim({PolySig.eval_rel(Sig, env, r) == False{} : Bool}, hn(PolySig.sem_sound(Sig, env, r, ht)))
    case False{} hf: hf

def poly_neg_atom_complete(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  hn: B.Not(PolySig.Sem(Sig, env, r))) -> {PolySig.eval_rel(Sig, env, r) == False{} : Bool}:
  poly_neg_atom_complete.go(~Sig, env, r, PolySig.eval_rel(Sig, env, r), {==}, hn)

# METATHEOREM 1 (UNIVERSAL POLYMORPHIC ω-SOUNDNESS):
def poly_omega_sound.step(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>, +env: List<&2, PolySig.D(Sig)>,
  s: PolyOmegaStep(~Sig, phi, env)) -> PolyHolds(~Sig, phi, env):
  match phi s:
    case PAtom{+r} dec: PolySig.sem_sound(Sig, env, r, dec)
    case PNegAtom{+r} dec: poly_neg_atom_sound(~Sig, env, r, dec)
    case PAnd{+a, +b} B.AndIntro{da, db}:
      B.AndIntro{poly_omega_sound.step(~Sig, a, env, poly_omega_invert(~Sig, env, a, da)),
                 poly_omega_sound.step(~Sig, b, env, poly_omega_invert(~Sig, env, b, db))}
    case POr{+a, +b} B.OrL{da}: B.OrL{poly_omega_sound.step(~Sig, a, env, poly_omega_invert(~Sig, env, a, da))}
    case POr{+a, +b} B.OrR{db}: B.OrR{poly_omega_sound.step(~Sig, b, env, poly_omega_invert(~Sig, env, b, db))}
    case PAll{+body} all: +x => poly_omega_sound.step(~Sig, body, Con{x, env}, poly_omega_invert(~Sig, Con{x, env}, body, all(x)))
    case PEx{+body} B.ExIntro{+x, wit}: B.ExIntro{x, poly_omega_sound.step(~Sig, body, Con{x, env}, poly_omega_invert(~Sig, Con{x, env}, body, wit))}

def poly_omega_sound(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  d: PolyOmegaProof<Sig, env, phi>) -> PolyHolds(~Sig, phi, env):
  poly_omega_sound.step(~Sig, phi, env, poly_omega_invert(~Sig, env, phi, d))

def poly_sentence_sound(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>,
  d: PolySentenceProof(Sig, phi)) -> PolySentenceHolds(~Sig, phi):
  poly_omega_sound(~Sig, Nil{}, phi, d)

# METATHEOREM 2 (UNIVERSAL POLYMORPHIC ω-COMPLETENESS):
def poly_omega_complete.go(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>, +env: List<&2, PolySig.D(Sig)>,
  h: PolyHolds(~Sig, phi, env)) -> PolyOmegaProof<Sig, env, phi>:
  match phi h:
    case PAtom{+r} hs: PolyPAtom{r, {==}, PolySig.sem_complete(Sig, env, r, hs)}
    case PNegAtom{+r} hn: PolyPNegAtom{r, {==}, poly_neg_atom_complete(~Sig, env, r, hn)}
    case PAnd{+a, +b} B.AndIntro{ha, hb}: PolyPAndIntro{a, b, {==}, poly_omega_complete.go(~Sig, a, env, ha), poly_omega_complete.go(~Sig, b, env, hb)}
    case POr{+a, +b} B.OrL{ha}: PolyPOrIntroL{a, b, {==}, poly_omega_complete.go(~Sig, a, env, ha)}
    case POr{+a, +b} B.OrR{hb}: PolyPOrIntroR{a, b, {==}, poly_omega_complete.go(~Sig, b, env, hb)}
    case PAll{+body} hall: PolyPOmegaAll{body, {==}, +x => poly_omega_complete.go(~Sig, body, Con{x, env}, hall(x))}
    case PEx{+body} B.ExIntro{+x, hx}: PolyPExIntro{body, x, {==}, poly_omega_complete.go(~Sig, body, Con{x, env}, hx)}

def poly_omega_complete(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  h: PolyHolds(~Sig, phi, env)) -> PolyOmegaProof<Sig, env, phi>:
  poly_omega_complete.go(~Sig, phi, env, h)

def poly_sentence_complete(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>,
  h: PolySentenceHolds(~Sig, phi)) -> PolySentenceProof(Sig, phi):
  poly_omega_complete(~Sig, Nil{}, phi, h)

# METATHEOREM 3 (UNIVERSAL POLYMORPHIC ω-CONSISTENCY):
def poly_omega_consistent(~Sig: PolySig) -> B.Not(PolySentenceProof(Sig, PolyFalse(Sig))):
  d => PolySig.false_refuted(Sig, Nil{}, poly_sentence_sound(~Sig, PolyFalse(Sig), d))

# METATHEOREM 4 (UNIVERSAL POLYMORPHIC NON-CONTRADICTION):
def poly_holds_no_contradiction.go(~Sig: PolySig, +phi: PolyForm<PolySig.Rel(Sig)>, +env: List<&2, PolySig.D(Sig)>,
  hp: PolyHolds(~Sig, phi, env), hn: PolyHolds(~Sig, poly_neg(PolySig.Rel(Sig), phi), env)) -> Empty:
  match phi hp hn:
    case PAtom{_} hp hn: hn(hp)
    case PNegAtom{_} hp hn: hp(hn)
    case PAnd{+a, +b} B.AndIntro{ha, _} B.OrL{hna}: poly_holds_no_contradiction.go(~Sig, a, env, ha, hna)
    case PAnd{+a, +b} B.AndIntro{_, hb} B.OrR{hnb}: poly_holds_no_contradiction.go(~Sig, b, env, hb, hnb)
    case POr{+a, +b} B.OrL{ha} B.AndIntro{hna, _}: poly_holds_no_contradiction.go(~Sig, a, env, ha, hna)
    case POr{+a, +b} B.OrR{hb} B.AndIntro{_, hnb}: poly_holds_no_contradiction.go(~Sig, b, env, hb, hnb)
    case PAll{+body} hall B.ExIntro{+x, hnb}: poly_holds_no_contradiction.go(~Sig, body, Con{x, env}, hall(x), hnb)
    case PEx{+body} B.ExIntro{+x, hpb} hnall: poly_holds_no_contradiction.go(~Sig, body, Con{x, env}, hpb, hnall(x))

def poly_holds_no_contradiction(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  hp: PolyHolds(~Sig, phi, env), hn: PolyHolds(~Sig, poly_neg(PolySig.Rel(Sig), phi), env)) -> Empty:
  poly_holds_no_contradiction.go(~Sig, phi, env, hp, hn)

def poly_omega_no_contradiction.go(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  pair: B.PAnd<&0, &0, PolyOmegaProof<Sig, env, phi>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), phi)>>) -> Empty:
  match pair:
    case B.AndIntro{dp, dn}:
      poly_holds_no_contradiction(~Sig, env, phi, poly_omega_sound(~Sig, env, phi, dp),
        poly_omega_sound(~Sig, env, poly_neg(PolySig.Rel(Sig), phi), dn))

def poly_omega_no_contradiction(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>) ->
  B.Not(B.PAnd<&0, &0, PolyOmegaProof<Sig, env, phi>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), phi)>>):
  pair => poly_omega_no_contradiction.go(~Sig, env, phi, pair)

# METATHEOREM 5 (UNIVERSAL POLYMORPHIC CUT ADMISSIBILITY & DOUBLE NEGATION):
def poly_omega_cut.go(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>, +psi: PolyForm<PolySig.Rel(Sig)>,
  hphi: PolyHolds(~Sig, phi, env),
  himp: B.POr<&0, &0, PolyHolds(~Sig, poly_neg(PolySig.Rel(Sig), phi), env), PolyHolds(~Sig, psi, env)>) ->
  PolyOmegaProof<Sig, env, psi>:
  match himp:
    case B.OrL{hneg}: B.Empty.elim(PolyOmegaProof<Sig, env, psi>, poly_holds_no_contradiction(~Sig, env, phi, hphi, hneg))
    case B.OrR{hpsi}: poly_omega_complete(~Sig, env, psi, hpsi)

def poly_omega_cut(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>, +psi: PolyForm<PolySig.Rel(Sig)>,
  dphi: PolyOmegaProof<Sig, env, phi>, dimp: PolyOmegaProof<Sig, env, POr{poly_neg(PolySig.Rel(Sig), phi), psi}>) ->
  PolyOmegaProof<Sig, env, psi>:
  poly_omega_cut.go(~Sig, env, phi, psi, poly_omega_sound(~Sig, env, phi, dphi),
    poly_omega_sound(~Sig, env, POr{poly_neg(PolySig.Rel(Sig), phi), psi}, dimp))

def poly_double_neg_intro(~Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  d: PolyOmegaProof<Sig, env, phi>) -> PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), poly_neg(PolySig.Rel(Sig), phi))>:
  poly_proof_of_eq(Sig, env, poly_neg(PolySig.Rel(Sig), poly_neg(PolySig.Rel(Sig), phi)), phi, poly_neg_involutive(PolySig.Rel(Sig), phi), d)

def poly_double_neg_elim(~Sig: PolySig, -env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>,
  d: PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), poly_neg(PolySig.Rel(Sig), phi))>) -> PolyOmegaProof<Sig, env, phi>:
  poly_proof_of_eq(Sig, env, phi, poly_neg(PolySig.Rel(Sig), poly_neg(PolySig.Rel(Sig), phi)),
    Equal.sym(PolyForm<PolySig.Rel(Sig)>, poly_neg(PolySig.Rel(Sig), poly_neg(PolySig.Rel(Sig), phi)), phi, poly_neg_involutive(PolySig.Rel(Sig), phi)), d)

# METATHEOREM 6 (UNIVERSAL POLYMORPHIC MAXIMALITY & GLOBAL UNIQUENESS):
def poly_omega_maximality(~Sig: PolySig,
  -T: PolyForm<PolySig.Rel(Sig)> -> Type,
  hsound: @+f: PolyForm<PolySig.Rel(Sig)> -> T(f) -> PolySentenceHolds(~Sig, f)) ->
  @+f: PolyForm<PolySig.Rel(Sig)> -> T(f) -> PolySentenceProof(Sig, f):
  +f => ht => poly_sentence_complete(~Sig, f, hsound(f, ht))

def poly_omega_no_proper_sound_ext(~Sig: PolySig,
  -T: PolyForm<PolySig.Rel(Sig)> -> Type,
  hext: @+f: PolyForm<PolySig.Rel(Sig)> -> PolySentenceProof(Sig, f) -> T(f),
  hsound: @+f: PolyForm<PolySig.Rel(Sig)> -> T(f) -> PolySentenceHolds(~Sig, f),
  +f: PolyForm<PolySig.Rel(Sig)>) ->
  B.PAnd<&0, &0, T(f) -> PolySentenceProof(Sig, f), PolySentenceProof(Sig, f) -> T(f)>:
  B.AndIntro{ht => poly_sentence_complete(~Sig, f, hsound(f, ht)), dp => hext(f, dp)}

def poly_omega_equiv_canonical(~Sig: PolySig,
  -T: PolyForm<PolySig.Rel(Sig)> -> Type,
  hs: @+f: PolyForm<PolySig.Rel(Sig)> -> T(f) -> PolySentenceHolds(~Sig, f),
  hc: @+f: PolyForm<PolySig.Rel(Sig)> -> PolySentenceHolds(~Sig, f) -> T(f),
  +f: PolyForm<PolySig.Rel(Sig)>) ->
  B.PAnd<&0, &0, T(f) -> PolySentenceProof(Sig, f), PolySentenceProof(Sig, f) -> T(f)>:
  B.AndIntro{h => poly_sentence_complete(~Sig, f, hs(f, h)), dp => hc(f, poly_sentence_sound(~Sig, f, dp))}

def poly_omega_unique_theorems(~Sig: PolySig,
  -T1: PolyForm<PolySig.Rel(Sig)> -> Type,
  -T2: PolyForm<PolySig.Rel(Sig)> -> Type,
  hs1: @+f: PolyForm<PolySig.Rel(Sig)> -> T1(f) -> PolySentenceHolds(~Sig, f),
  hc1: @+f: PolyForm<PolySig.Rel(Sig)> -> PolySentenceHolds(~Sig, f) -> T1(f),
  hs2: @+f: PolyForm<PolySig.Rel(Sig)> -> T2(f) -> PolySentenceHolds(~Sig, f),
  hc2: @+f: PolyForm<PolySig.Rel(Sig)> -> PolySentenceHolds(~Sig, f) -> T2(f),
  +f: PolyForm<PolySig.Rel(Sig)>) ->
  B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>:
  B.AndIntro{h1 => hc2(f, hs1(f, h1)), h2 => hc1(f, hs2(f, h2))}

# Quantifier-Free Decidability for EVERY `PolySig`
def PolyIsQF(-Rel: Data, phi: PolyForm<Rel>) -> Data:
  match phi:
    case PAtom{_}: Unit
    case PNegAtom{_}: Unit
    case PAnd{a, b}: B.PAnd<&2, &2, PolyIsQF(Rel, a), PolyIsQF(Rel, b)>
    case POr{a, b}: B.PAnd<&2, &2, PolyIsQF(Rel, a), PolyIsQF(Rel, b)>
    case PAll{_}: Empty
    case PEx{_}: Empty

def poly_atom_dec.go(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig),
  bv: Bool, hb: {PolySig.eval_rel(Sig, env, r) == bv : Bool}) ->
  B.POr<&0, &0, PolyOmegaProof<Sig, env, PAtom{r}>, PolyOmegaProof<Sig, env, PNegAtom{r}>>:
  match bv hb:
    case True{} ht: B.OrL{PolyPAtom{r, {==}, ht}}
    case False{} hf: B.OrR{PolyPNegAtom{r, {==}, hf}}

def poly_atom_dec(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +r: PolySig.Rel(Sig)) ->
  B.POr<&0, &0, PolyOmegaProof<Sig, env, PAtom{r}>, PolyOmegaProof<Sig, env, PNegAtom{r}>>:
  poly_atom_dec.go(~Sig, env, r, PolySig.eval_rel(Sig, env, r), {==})

def poly_qf_dec.and(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +a: PolyForm<PolySig.Rel(Sig)>, +b: PolyForm<PolySig.Rel(Sig)>,
  da: B.POr<&0, &0, PolyOmegaProof<Sig, env, a>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), a)>>,
  db: B.POr<&0, &0, PolyOmegaProof<Sig, env, b>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), b)>>) ->
  B.POr<&0, &0, PolyOmegaProof<Sig, env, PAnd{a, b}>, PolyOmegaProof<Sig, env, POr{poly_neg(PolySig.Rel(Sig), a), poly_neg(PolySig.Rel(Sig), b)}>>:
  match da db:
    case B.OrL{pa} B.OrL{pb}: B.OrL{PolyPAndIntro{a, b, {==}, pa, pb}}
    case B.OrL{_} B.OrR{pnb}: B.OrR{PolyPOrIntroR{poly_neg(PolySig.Rel(Sig), a), poly_neg(PolySig.Rel(Sig), b), {==}, pnb}}
    case B.OrR{pna} _: B.OrR{PolyPOrIntroL{poly_neg(PolySig.Rel(Sig), a), poly_neg(PolySig.Rel(Sig), b), {==}, pna}}

def poly_qf_dec.or(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +a: PolyForm<PolySig.Rel(Sig)>, +b: PolyForm<PolySig.Rel(Sig)>,
  da: B.POr<&0, &0, PolyOmegaProof<Sig, env, a>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), a)>>,
  db: B.POr<&0, &0, PolyOmegaProof<Sig, env, b>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), b)>>) ->
  B.POr<&0, &0, PolyOmegaProof<Sig, env, POr{a, b}>, PolyOmegaProof<Sig, env, PAnd{poly_neg(PolySig.Rel(Sig), a), poly_neg(PolySig.Rel(Sig), b)}>>:
  match da db:
    case B.OrL{pa} _: B.OrL{PolyPOrIntroL{a, b, {==}, pa}}
    case B.OrR{_} B.OrL{pb}: B.OrL{PolyPOrIntroR{a, b, {==}, pb}}
    case B.OrR{pna} B.OrR{pnb}: B.OrR{PolyPAndIntro{poly_neg(PolySig.Rel(Sig), a), poly_neg(PolySig.Rel(Sig), b), {==}, pna, pnb}}

def poly_qf_dec.swap(-A: Type, -B: Type, r: B.POr<&0, &0, A, B>) -> B.POr<&0, &0, B, A>:
  match r:
    case B.OrL{a}: B.OrR{a}
    case B.OrR{b}: B.OrL{b}

def poly_qf_dec(~Sig: PolySig, +env: List<&2, PolySig.D(Sig)>, +phi: PolyForm<PolySig.Rel(Sig)>, hqf: PolyIsQF(PolySig.Rel(Sig), phi)) ->
  B.POr<&0, &0, PolyOmegaProof<Sig, env, phi>, PolyOmegaProof<Sig, env, poly_neg(PolySig.Rel(Sig), phi)>>:
  match phi hqf:
    case PAtom{+r} _: poly_atom_dec(~Sig, env, r)
    case PNegAtom{+r} _: poly_qf_dec.swap(PolyOmegaProof<Sig, env, PAtom{r}>, PolyOmegaProof<Sig, env, PNegAtom{r}>, poly_atom_dec(~Sig, env, r))
    case PAnd{+a, +b} B.AndIntro{ha, hb}: poly_qf_dec.and(~Sig, env, a, b, poly_qf_dec(~Sig, env, a, ha), poly_qf_dec(~Sig, env, b, hb))
    case POr{+a, +b} B.AndIntro{ha, hb}: poly_qf_dec.or(~Sig, env, a, b, poly_qf_dec(~Sig, env, a, ha), poly_qf_dec(~Sig, env, b, hb))
    case PAll{+body} e: B.Empty.elim(B.POr<&0, &0, PolyOmegaProof<Sig, env, PAll{body}>, PolyOmegaProof<Sig, env, PEx{poly_neg(PolySig.Rel(Sig), body)}>>, e)
    case PEx{+body} e: B.Empty.elim(B.POr<&0, &0, PolyOmegaProof<Sig, env, PEx{body}>, PolyOmegaProof<Sig, env, PAll{poly_neg(PolySig.Rel(Sig), body)}>>, e)

# Packaged Polymorphic ω-Completeness Certificate for ANY `~Sig : PolySig`
type PolyOmegaCertOf<
  -D: Data,
  -Rel: Data,
  -Holds: (@+phi: PolyForm<Rel> -> @+env: List<&2, D> -> Type),
  -Proof: (@-env: List<&2, D> -> @-phi: PolyForm<Rel> -> Type),
  -FalseF: PolyForm<Rel>> is Type:
  MkPolyOmegaCert{
    sound: @+env: List<&2, D> -> @+phi: PolyForm<Rel> -> Proof(env, phi) -> Holds(phi, env),
    complete: @+env: List<&2, D> -> @+phi: PolyForm<Rel> -> Holds(phi, env) -> Proof(env, phi),
    consistent: B.Not(Proof(Nil{}, FalseF)),
    no_contradiction: @+env: List<&2, D> -> @+phi: PolyForm<Rel> ->
      B.Not(B.PAnd<&0, &0, Proof(env, phi), Proof(env, poly_neg(Rel, phi))>),
    cut: @+env: List<&2, D> -> @+phi: PolyForm<Rel> -> @+psi: PolyForm<Rel> ->
      Proof(env, phi) -> Proof(env, POr{poly_neg(Rel, phi), psi}) -> Proof(env, psi),
    maximality: @-T: (PolyForm<Rel> -> Type) ->
      (@+f: PolyForm<Rel> -> T(f) -> Holds(f, Nil{})) ->
      @+f: PolyForm<Rel> -> T(f) -> Proof(Nil{}, f),
    equiv_canonical: @-T: (PolyForm<Rel> -> Type) ->
      (@+f: PolyForm<Rel> -> T(f) -> Holds(f, Nil{})) ->
      (@+f: PolyForm<Rel> -> Holds(f, Nil{}) -> T(f)) ->
      @+f: PolyForm<Rel> ->
        B.PAnd<&0, &0, T(f) -> Proof(Nil{}, f), Proof(Nil{}, f) -> T(f)>,
    unique_theorems: @-T1: (PolyForm<Rel> -> Type) -> @-T2: (PolyForm<Rel> -> Type) ->
      (@+f: PolyForm<Rel> -> T1(f) -> Holds(f, Nil{})) ->
      (@+f: PolyForm<Rel> -> Holds(f, Nil{}) -> T1(f)) ->
      (@+f: PolyForm<Rel> -> T2(f) -> Holds(f, Nil{})) ->
      (@+f: PolyForm<Rel> -> Holds(f, Nil{}) -> T2(f)) ->
      @+f: PolyForm<Rel> -> B.PAnd<&0, &0, T1(f) -> T2(f), T2(f) -> T1(f)>,
    qf_dec: @+env: List<&2, D> -> @+phi: PolyForm<Rel> -> PolyIsQF(Rel, phi) ->
      B.POr<&0, &0, Proof(env, phi), Proof(env, poly_neg(Rel, phi))>
  }

def PolyOmegaCert(~Sig: PolySig) -> Type:
  PolyOmegaCertOf<
    PolySig.D(Sig),
    PolySig.Rel(Sig),
    +phi => +env => PolyHolds(~Sig, phi, env),
    env => phi => PolyOmegaProof<Sig, env, phi>,
    PolyFalse(Sig)>

def poly_omega_cert(~Sig: PolySig) -> PolyOmegaCert(~Sig):
  MkPolyOmegaCert{
    +env => +phi => d => poly_omega_sound(~Sig, env, phi, d),
    +env => +phi => h => poly_omega_complete(~Sig, env, phi, h),
    poly_omega_consistent(~Sig),
    +env => +phi => poly_omega_no_contradiction(~Sig, env, phi),
    +env => +phi => +psi => dphi => dimp => poly_omega_cut(~Sig, env, phi, psi, dphi, dimp),
    T => hs => poly_omega_maximality(~Sig, T, hs),
    T => hs => hc => +f => poly_omega_equiv_canonical(~Sig, T, hs, hc, f),
    T1 => T2 => hs1 => hc1 => hs2 => hc2 => +f => poly_omega_unique_theorems(~Sig, T1, T2, hs1, hc1, hs2, hc2, f),
    +env => +phi => hqf => poly_qf_dec(~Sig, env, phi, hqf)
  }

# ----------------------------------------------------------------------------
# 7. Concrete Pillar 1: `HurwitzSig` (`HurwitzOmegaProof`) — 4D Non-Commutative
#    Hurwitz Quaternion Arithmetic inside Polymorphic ω-Logic
# ----------------------------------------------------------------------------

type HurwTerm is Data:
  HTVar{idx: Nat}
  HTConst{val: Hurw}
  HTAdd{a: HurwTerm, b: HurwTerm}
  HTNeg{a: HurwTerm}
  HTMul{a: HurwTerm, b: HurwTerm}
  HTConj{a: HurwTerm}

def hurw_env_get(env: List<&2, Hurw>, idx: Nat) -> Hurw:
  match env idx:
    case Nil{} _: hurw_zero()
    case Con{x, _} 0n: x
    case Con{_, rest} 1n+k: hurw_env_get(rest, k)

def eval_hurw(+env: List<&2, Hurw>, t: HurwTerm) -> Hurw:
  match t:
    case HTVar{i}: hurw_env_get(env, i)
    case HTConst{v}: v
    case HTAdd{a, b}: hurw_add(eval_hurw(env, a), eval_hurw(env, b))
    case HTNeg{a}: hurw_neg(eval_hurw(env, a))
    case HTMul{a, b}: hurw_mul(eval_hurw(env, a), eval_hurw(env, b))
    case HTConj{a}: hurw_conj(eval_hurw(env, a))

type HurwRel is Data:
  HREq{t1: HurwTerm, t2: HurwTerm}
  HRNormZero{t: HurwTerm}
  HRNormOne{t: HurwTerm}
  HRNormGe2{t: HurwTerm}
  HRNormLe1{t: HurwTerm}
  HRNormLt{t1: HurwTerm, t2: HurwTerm}
  HRNormLe{t1: HurwTerm, t2: HurwTerm}
  HRNormMul{t1: HurwTerm, t2: HurwTerm}

def hurw_eval_rel(+env: List<&2, Hurw>, +r: HurwRel) -> Bool:
  match r:
    case HREq{t1, t2}: hurw_eq_bool(eval_hurw(env, t1), eval_hurw(env, t2))
    case HRNormZero{t}: N.nat_eq_bool(hurw_norm(eval_hurw(env, t)), 0n)
    case HRNormOne{t}: N.nat_eq_bool(hurw_norm(eval_hurw(env, t)), 1n)
    case HRNormGe2{t}: N.nat_le_bool(2n, hurw_norm(eval_hurw(env, t)))
    case HRNormLe1{t}: N.nat_le_bool(hurw_norm(eval_hurw(env, t)), 1n)
    case HRNormLt{t1, t2}: Bool.not(N.nat_le_bool(hurw_norm(eval_hurw(env, t2)), hurw_norm(eval_hurw(env, t1))))
    case HRNormLe{t1, t2}: N.nat_le_bool(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2)))
    case HRNormMul{t1, t2}:
      N.nat_eq_bool(hurw_norm(hurw_mul(eval_hurw(env, t1), eval_hurw(env, t2))),
                    N.nat_mul(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2))))

def HurwSem(+env: List<&2, Hurw>, +r: HurwRel) -> Data:
  match r:
    case HREq{t1, t2}: hurw_eq(eval_hurw(env, t1), eval_hurw(env, t2))
    case HRNormZero{t}: {hurw_norm(eval_hurw(env, t)) == 0n : Nat}
    case HRNormOne{t}: IsHurwUnit(eval_hurw(env, t))
    case HRNormGe2{t}: N.NatLe(2n, hurw_norm(eval_hurw(env, t)))
    case HRNormLe1{t}: N.NatLe(hurw_norm(eval_hurw(env, t)), 1n)
    case HRNormLt{t1, t2}: N.NatLt(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2)))
    case HRNormLe{t1, t2}: N.NatLe(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2)))
    case HRNormMul{t1, t2}:
      {hurw_norm(hurw_mul(eval_hurw(env, t1), eval_hurw(env, t2))) ==
       N.nat_mul(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2))) : Nat}

def hurw_sem_sound(+env: List<&2, Hurw>, +r: HurwRel, h: {hurw_eval_rel(env, r) == True{} : Bool}) -> HurwSem(env, r):
  match r h:
    case HREq{+t1, +t2} h: hurw_eq_bool_sound(eval_hurw(env, t1), eval_hurw(env, t2), h)
    case HRNormZero{+t} h: N.nat_eq_bool_sound(hurw_norm(eval_hurw(env, t)), 0n, h)
    case HRNormOne{+t} h: N.nat_eq_bool_sound(hurw_norm(eval_hurw(env, t)), 1n, h)
    case HRNormGe2{+t} h: N.nat_le_bool_sound(2n, hurw_norm(eval_hurw(env, t)), h)
    case HRNormLe1{+t} h: N.nat_le_bool_sound(hurw_norm(eval_hurw(env, t)), 1n, h)
    case HRNormLt{+t1, +t2} h:
      N.nat_le_bool_false_sound(hurw_norm(eval_hurw(env, t2)), hurw_norm(eval_hurw(env, t1)),
        B.Bool.not_true_imp_false(N.nat_le_bool(hurw_norm(eval_hurw(env, t2)), hurw_norm(eval_hurw(env, t1))), h))
    case HRNormLe{+t1, +t2} h: N.nat_le_bool_sound(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2)), h)
    case HRNormMul{+t1, +t2} h:
      N.nat_eq_bool_sound(hurw_norm(hurw_mul(eval_hurw(env, t1), eval_hurw(env, t2))),
        N.nat_mul(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2))), h)

def hurw_sem_complete(+env: List<&2, Hurw>, +r: HurwRel, h: HurwSem(env, r)) -> {hurw_eval_rel(env, r) == True{} : Bool}:
  match r h:
    case HREq{+t1, +t2} h: hurw_eq_bool_complete(eval_hurw(env, t1), eval_hurw(env, t2), h)
    case HRNormZero{+t} h: N.nat_eq_bool_complete(hurw_norm(eval_hurw(env, t)), 0n, h)
    case HRNormOne{+t} h: N.nat_eq_bool_complete(hurw_norm(eval_hurw(env, t)), 1n, h)
    case HRNormGe2{+t} h: N.nat_le_bool_complete(2n, hurw_norm(eval_hurw(env, t)), h)
    case HRNormLe1{+t} h: N.nat_le_bool_complete(hurw_norm(eval_hurw(env, t)), 1n, h)
    case HRNormLt{+t1, +t2} h:
      Equal.cong(Bool, Bool, Bool.not, N.nat_le_bool(hurw_norm(eval_hurw(env, t2)), hurw_norm(eval_hurw(env, t1))), False{},
        N.nat_le_bool_false_complete(hurw_norm(eval_hurw(env, t2)), hurw_norm(eval_hurw(env, t1)), h))
    case HRNormLe{+t1, +t2} h: N.nat_le_bool_complete(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2)), h)
    case HRNormMul{+t1, +t2} h:
      N.nat_eq_bool_complete(hurw_norm(hurw_mul(eval_hurw(env, t1), eval_hurw(env, t2))),
        N.nat_mul(hurw_norm(eval_hurw(env, t1)), hurw_norm(eval_hurw(env, t2))), h)

def hurw_zero_ne_one(h: hurw_eq(hurw_zero(), hurw_one())) -> Empty:
  B.Bool.true_ne_false(Equal.sym(Bool, False{}, True{}, hurw_eq_bool_complete(hurw_zero(), hurw_one(), h)))

def HurwitzSig() -> PolySig:
  MkPolySig{
    Hurw,
    HurwRel,
    +env => +r => hurw_eval_rel(env, r),
    +env => +r => HurwSem(env, r),
    +env => +r => h => hurw_sem_sound(env, r, h),
    +env => +r => h => hurw_sem_complete(env, r, h),
    HRNormLe{HTConst{hurw_zero()}, HTVar{0n}},
    HREq{HTConst{hurw_zero()}, HTConst{hurw_one()}},
    +env => h => hurw_zero_ne_one(h)
  }

def HurwitzOmegaProof(-env: List<&2, Hurw>, -phi: PolyForm<HurwRel>) -> Type:
  PolyOmegaProof<HurwitzSig(), env, phi>

def HurwitzSentenceProof(-phi: PolyForm<HurwRel>) -> Type:
  PolySentenceProof(HurwitzSig(), phi)

def hurwitz_omega_cert() -> PolyOmegaCert(~HurwitzSig()):
  poly_omega_cert(~HurwitzSig())

# Concrete First-Order Theorems Proved INSIDE `HurwitzOmegaProof`:
def FormHurwNonComm() -> PolyForm<HurwRel>:
  PNegAtom{HREq{HTMul{HTConst{hurw_i()}, HTConst{hurw_j()}}, HTMul{HTConst{hurw_j()}, HTConst{hurw_i()}}}}

def FormHurwHalfUnit() -> PolyForm<HurwRel>:
  PAnd{PAtom{HRNormOne{HTConst{hurw_half()}}},
       PAtom{HREq{HTMul{HTConst{hurw_half()}, HTConj{HTConst{hurw_half()}}}, HTConst{hurw_one()}}}}

def FormHurwNormMul() -> PolyForm<HurwRel>:
  PAll{PAll{PAtom{HRNormMul{HTVar{1n}, HTVar{0n}}}}}

def FormHurwRightDiv() -> PolyForm<HurwRel>:
  PAll{PAll{POr{PAtom{HRNormZero{HTVar{0n}}},
    PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{1n}, HTVar{2n}}, HTVar{0n}}}},
                 PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}}}}

def FormHurwLeftDiv() -> PolyForm<HurwRel>:
  PAll{PAll{POr{PAtom{HRNormZero{HTVar{0n}}},
    PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{2n}, HTVar{1n}}, HTVar{0n}}}},
                 PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}}}}

# First-Order Hurwitz Irreducibility (`v0 = p`): `2 <= N(p) /\ forall u v. p != u*v \/ N(u) = 1 \/ N(v) = 1`
def FormHurwIsIrreducible() -> PolyForm<HurwRel>:
  PAnd{PAtom{HRNormGe2{HTVar{0n}}},
       PAll{PAll{POr{PNegAtom{HREq{HTVar{2n}, HTMul{HTVar{1n}, HTVar{0n}}}},
                     POr{PAtom{HRNormOne{HTVar{1n}}}, PAtom{HRNormOne{HTVar{0n}}}}}}}}

# 3-alternation (`forall a. N(a) <= 1 \/ exists p. IsHurwIrreducible(p) /\ exists v. a = p*v`)
def FormHurwEveryGe2HasIrredFactor() -> PolyForm<HurwRel>:
  PAll{POr{PAtom{HRNormLe1{HTVar{0n}}},
    PEx{PAnd{FormHurwIsIrreducible(), PEx{PAtom{HREq{HTVar{2n}, HTMul{HTVar{1n}, HTVar{0n}}}}}}}}}

def hurwitz_omega_thm_non_comm() -> HurwitzSentenceProof(FormHurwNonComm()):
  poly_sentence_complete(~HurwitzSig(), FormHurwNonComm(), h => hurw_ij_ne_ji(h))

def hurw_half_is_unit_lift(h: B.PAnd<&2, &2, IsHurwUnit(hurw_half()), hurw_eq(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one())>) ->
  B.PAnd<&0, &0, IsHurwUnit(hurw_half()), hurw_eq(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one())>:
  match h:
    case B.AndIntro{h1, h2}: B.AndIntro{h1, h2}

def hurwitz_omega_thm_half_unit() -> HurwitzSentenceProof(FormHurwHalfUnit()):
  poly_sentence_complete(~HurwitzSig(), FormHurwHalfUnit(), hurw_half_is_unit_lift(hurw_half_is_unit()))

def hurwitz_omega_thm_norm_mul() -> HurwitzSentenceProof(FormHurwNormMul()):
  poly_sentence_complete(~HurwitzSig(), FormHurwNormMul(), +p => +q => hurw_norm_mul(p, q))

def hurwitz_omega_thm_monotone() -> HurwitzSentenceProof(PolyMonotone(HurwitzSig())):
  poly_sentence_complete(~HurwitzSig(), PolyMonotone(HurwitzSig()), +q => B.ExIntro{hurw_norm(q), {==}})

def hurw_right_div_holds.unpack(+a: Hurw, +b: Hurw, rd: HurwRightDiv<a, b>) ->
  PolyHolds(~HurwitzSig(),
    POr{PAtom{HRNormZero{HTVar{0n}}},
      PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{1n}, HTVar{2n}}, HTVar{0n}}}},
                   PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}},
    Con{b, Con{a, Nil{}}}):
  match rd:
    case MkHurwRightDiv{+q, +r, heq, hlt}:
      B.OrR{B.ExIntro{q, B.ExIntro{r, B.AndIntro{heq, hlt}}}}

def hurw_right_div_holds.go(+a: Hurw, +b: Hurw, +nb: Nat, hnb: {hurw_norm(b) == nb : Nat}) ->
  PolyHolds(~HurwitzSig(),
    POr{PAtom{HRNormZero{HTVar{0n}}},
      PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{1n}, HTVar{2n}}, HTVar{0n}}}},
                   PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}},
    Con{b, Con{a, Nil{}}}):
  match nb hnb:
    case 0n h0: B.OrL{h0}
    case 1n+d1 h1:
      +hpos = N.nat_le_rew_r(1n, 1n+d1, hurw_norm(b), Equal.sym(Nat, hurw_norm(b), 1n+d1, h1), B.ExIntro{d1, {==}})
      hurw_right_div_holds.unpack(a, b, hurw_right_div(a, b, hpos))

def hurwitz_omega_thm_right_div() -> HurwitzSentenceProof(FormHurwRightDiv()):
  poly_sentence_complete(~HurwitzSig(), FormHurwRightDiv(), +a => +b => hurw_right_div_holds.go(a, b, hurw_norm(b), {==}))

def hurw_left_div_holds.unpack(+a: Hurw, +b: Hurw, ld: HurwLeftDiv<a, b>) ->
  PolyHolds(~HurwitzSig(),
    POr{PAtom{HRNormZero{HTVar{0n}}},
      PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{2n}, HTVar{1n}}, HTVar{0n}}}},
                   PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}},
    Con{b, Con{a, Nil{}}}):
  match ld:
    case MkHurwLeftDiv{+q, +r, heq, hlt}:
      B.OrR{B.ExIntro{q, B.ExIntro{r, B.AndIntro{heq, hlt}}}}

def hurw_left_div_holds.go(+a: Hurw, +b: Hurw, +nb: Nat, hnb: {hurw_norm(b) == nb : Nat}) ->
  PolyHolds(~HurwitzSig(),
    POr{PAtom{HRNormZero{HTVar{0n}}},
      PEx{PEx{PAnd{PAtom{HREq{HTVar{3n}, HTAdd{HTMul{HTVar{2n}, HTVar{1n}}, HTVar{0n}}}},
                   PAtom{HRNormLt{HTVar{0n}, HTVar{2n}}}}}}},
    Con{b, Con{a, Nil{}}}):
  match nb hnb:
    case 0n h0: B.OrL{h0}
    case 1n+d1 h1:
      +hpos = N.nat_le_rew_r(1n, 1n+d1, hurw_norm(b), Equal.sym(Nat, hurw_norm(b), 1n+d1, h1), B.ExIntro{d1, {==}})
      hurw_left_div_holds.unpack(a, b, hurw_left_div(a, b, hpos))

def hurwitz_omega_thm_left_div() -> HurwitzSentenceProof(FormHurwLeftDiv()):
  poly_sentence_complete(~HurwitzSig(), FormHurwLeftDiv(), +a => +b => hurw_left_div_holds.go(a, b, hurw_norm(b), {==}))

def hurw_irred_holds.lift(+p: Hurw, +u: Hurw, +v: Hurw,
  r: B.POr<&2, &2, IsHurwUnit(u), IsHurwUnit(v)>) ->
  B.POr<&0, &0, B.Not(hurw_eq(p, hurw_mul(u, v))), B.POr<&0, &0, IsHurwUnit(u), IsHurwUnit(v)>>:
  match r:
    case B.OrL{hu}: B.OrR{B.OrL{hu}}
    case B.OrR{hv}: B.OrR{B.OrR{hv}}

def hurw_irred_holds.step(+p: Hurw, +u: Hurw, +v: Hurw,
  hall: @+u1: Hurw -> @+v1: Hurw -> hurw_eq(p, hurw_mul(u1, v1)) -> B.POr<&2, &2, IsHurwUnit(u1), IsHurwUnit(v1)>,
  bv: Bool, hb: {hurw_eq_bool(p, hurw_mul(u, v)) == bv : Bool}) ->
  B.POr<&0, &0, B.Not(hurw_eq(p, hurw_mul(u, v))), B.POr<&0, &0, IsHurwUnit(u), IsHurwUnit(v)>>:
  match bv hb:
    case False{} hf:
      B.OrL{heq => B.Bool.true_ne_false(Equal.trans(Bool, True{}, hurw_eq_bool(p, hurw_mul(u, v)), False{},
        Equal.sym(Bool, hurw_eq_bool(p, hurw_mul(u, v)), True{}, hurw_eq_bool_complete(p, hurw_mul(u, v), heq)), hf))}
    case True{} ht:
      hurw_irred_holds.lift(p, u, v, hall(u, v, hurw_eq_bool_sound(p, hurw_mul(u, v), ht)))

def hurw_irred_holds(+env: List<&2, Hurw>, +p: Hurw, hp: IsHurwIrreducible(p)) ->
  PolyHolds(~HurwitzSig(), FormHurwIsIrreducible(), Con{p, env}):
  match hp:
    case B.AndIntro{hge2, hall}:
      B.AndIntro{hge2, +u => +v => hurw_irred_holds.step(p, u, v, hall, hurw_eq_bool(p, hurw_mul(u, v)), {==})}

def hurw_every_ge2_irred_holds.unpack(+a: Hurw, pf: HurwFactorization<a>) ->
  B.PEx<&2, &0, Hurw, p => B.PAnd<&0, &0, PolyHolds(~HurwitzSig(), FormHurwIsIrreducible(), Con{p, Con{a, Nil{}}}),
    B.PEx<&2, &0, Hurw, v => hurw_eq(a, hurw_mul(p, v))>>>:
  match pf:
    case MkHurwFactorization{Nil{}, hne, _, _}:
      B.Empty.elim(B.PEx<&2, &0, Hurw, p => B.PAnd<&0, &0, PolyHolds(~HurwitzSig(), FormHurwIsIrreducible(), Con{p, Con{a, Nil{}}}),
        B.PEx<&2, &0, Hurw, v => hurw_eq(a, hurw_mul(p, v))>>>, hne)
    case MkHurwFactorization{Con{+p, +rest}, _, B.AndIntro{hp, _}, hprod}:
      B.ExIntro{p, B.AndIntro{hurw_irred_holds(Con{a, Nil{}}, p, hp), B.ExIntro{hurw_prod(rest), hprod}}}

def hurw_every_ge2_irred_holds.go(+a: Hurw, +na: Nat, hna: {hurw_norm(a) == na : Nat}) ->
  PolyHolds(~HurwitzSig(),
    POr{PAtom{HRNormLe1{HTVar{0n}}},
      PEx{PAnd{FormHurwIsIrreducible(), PEx{PAtom{HREq{HTVar{2n}, HTMul{HTVar{1n}, HTVar{0n}}}}}}}},
    Con{a, Nil{}}):
  match na hna:
    case 0n h0: B.OrL{N.nat_le_rew_l(0n, hurw_norm(a), 1n, Equal.sym(Nat, hurw_norm(a), 0n, h0), B.ExIntro{1n, {==}})}
    case 1n h1: B.OrL{N.nat_le_rew_l(1n, hurw_norm(a), 1n, Equal.sym(Nat, hurw_norm(a), 1n, h1), B.ExIntro{0n, {==}})}
    case 2n+n2 h2:
      +hge2 = N.nat_le_rew_r(2n, 2n+n2, hurw_norm(a), Equal.sym(Nat, hurw_norm(a), 2n+n2, h2), B.ExIntro{n2, {==}})
      B.OrR{hurw_every_ge2_irred_holds.unpack(a, hurw_factorize_ge2(a, hge2))}

def hurwitz_omega_thm_every_ge2_has_irred_factor() -> HurwitzSentenceProof(FormHurwEveryGe2HasIrredFactor()):
  poly_sentence_complete(~HurwitzSig(), FormHurwEveryGe2HasIrredFactor(), +a => hurw_every_ge2_irred_holds.go(a, hurw_norm(a), {==}))

# Full Syntactic Hurwitz Prime Factorization Certificate INSIDE `HurwitzOmegaProof`:
def hurw_term_prod(fs: List<&2, Hurw>) -> HurwTerm:
  match fs:
    case Nil{}: HTConst{hurw_one()}
    case Con{p, rest}: HTMul{HTConst{p}, hurw_term_prod(rest)}

def eval_hurw_term_prod(+env: List<&2, Hurw>, +fs: List<&2, Hurw>) -> {eval_hurw(env, hurw_term_prod(fs)) == hurw_prod(fs) : Hurw}:
  match fs:
    case Nil{}: {==}
    case Con{+p, +rest}:
      Equal.cong(Hurw, Hurw, x => hurw_mul(p, x), eval_hurw(env, hurw_term_prod(rest)), hurw_prod(rest), eval_hurw_term_prod(env, rest))

def AllHurwitzOmegaIrred(fs: List<&2, Hurw>) -> Type:
  match fs:
    case Nil{}: Unit
    case Con{+p, rest}: B.PAnd<&0, &0, HurwitzOmegaProof(Con{p, Nil{}}, FormHurwIsIrreducible()), AllHurwitzOmegaIrred(rest)>

def all_hurw_omega_irred_of(+fs: List<&2, Hurw>, hi: AllHurwIrreducible(fs)) -> AllHurwitzOmegaIrred(fs):
  match fs hi:
    case Nil{} _: Unit{}
    case Con{+p, +rest} B.AndIntro{hp, hr}:
      B.AndIntro{poly_omega_complete(~HurwitzSig(), Con{p, Nil{}}, FormHurwIsIrreducible(), hurw_irred_holds(Nil{}, p, hp)),
                 all_hurw_omega_irred_of(rest, hr)}

type HurwitzOmegaFactorization<-a: Hurw> is Type:
  MkHurwitzOmegaFactorization{
    fs: List<&2, Hurw>,
    hne: HurwListNonEmpty(fs),
    hirred: AllHurwitzOmegaIrred(fs),
    hproof: HurwitzSentenceProof(PAtom{HREq{HTConst{a}, hurw_term_prod(fs)}})
  }

def hurwitz_omega_thm_factorization.go(+a: Hurw, pf: HurwFactorization<a>) -> HurwitzOmegaFactorization<a>:
  match pf:
    case MkHurwFactorization{+fs, hne, hirred, hprod}:
      +heq = B.Eq.subst(Hurw, t => hurw_eq(a, t), hurw_prod(fs), eval_hurw(Nil{}, hurw_term_prod(fs)),
        Equal.sym(Hurw, eval_hurw(Nil{}, hurw_term_prod(fs)), hurw_prod(fs), eval_hurw_term_prod(Nil{}, fs)), hprod)
      MkHurwitzOmegaFactorization{fs, hne, all_hurw_omega_irred_of(fs, hirred),
        poly_sentence_complete(~HurwitzSig(), PAtom{HREq{HTConst{a}, hurw_term_prod(fs)}}, heq)}

def hurwitz_omega_thm_factorization(+a: Hurw, hge2: N.NatLe(2n, hurw_norm(a))) -> HurwitzOmegaFactorization<a>:
  hurwitz_omega_thm_factorization.go(a, hurw_factorize_ge2(a, hge2))

# ----------------------------------------------------------------------------
# 8. Concrete Pillar 2: `EquiCatSig(~C)` (`CompassOmegaProof`) — Compass of Time
#    First-Order ω-Logic over ANY `EC.EquiCat` (+ Hurwitz Norm `EquiCat` Witness!)
# ----------------------------------------------------------------------------

type EquiStep<-C: EC.EquiCat> is Data:
  MkEquiStep{
    src: EC.EquiCat.Obj(C),
    dst: EC.EquiCat.Obj(C),
    hom: EC.EquiCat.Hom(C, src, dst),
    st: EC.EquiCat.State(C, src)
  }

type OptEquiStep<-C: EC.EquiCat> is Data:
  NoStep{}
  SomeStep{step: EquiStep<C>}

def equi_env_get(-C: EC.EquiCat, env: List<&2, EquiStep<C>>, idx: Nat) -> OptEquiStep<C>:
  match env idx:
    case Nil{} _: NoStep{}
    case Con{x, _} 0n: SomeStep{x}
    case Con{_, rest} 1n+k: equi_env_get(C, rest, k)

def equi_step_erased(~C: EC.EquiCat, e: EquiStep<C>) -> B.Q:
  match e:
    case MkEquiStep{A, Bt, f, s}: EC.catErased(~C, A, Bt, f, s)

def equi_step_phi_src(~C: EC.EquiCat, e: EquiStep<C>) -> B.Q:
  match e:
    case MkEquiStep{A, _, _, s}: EC.EquiCat.phi(C, A, s)

def equi_step_phi_dst(~C: EC.EquiCat, e: EquiStep<C>) -> B.Q:
  match e:
    case MkEquiStep{A, +Bt, f, s}: EC.EquiCat.phi(C, Bt, EC.EquiCat.apply(C, A, Bt, f, s))

type EquiRel is Data:
  ECRelMonotone{idx: Nat}
  ECRelZeroErasure{idx: Nat}
  ECRelEndEqStart{i1: Nat, i2: Nat}
  ECRelFalse{}

def equi_eval_monotone(~C: EC.EquiCat, opt: OptEquiStep<C>) -> Bool:
  match opt:
    case NoStep{}: True{}
    case SomeStep{e}: B.Q.dec_le(B.Q.zero(), equi_step_erased(~C, e))

def EquiSemMonotone(~C: EC.EquiCat, opt: OptEquiStep<C>) -> Data:
  match opt:
    case NoStep{}: Unit
    case SomeStep{e}: B.Q.nonneg(equi_step_erased(~C, e))

def equi_eval_zero_erasure(~C: EC.EquiCat, opt: OptEquiStep<C>) -> Bool:
  match opt:
    case NoStep{}: True{}
    case SomeStep{e}: q_dec_eq(equi_step_erased(~C, e), B.Q.zero())

def EquiSemZeroErasure(~C: EC.EquiCat, opt: OptEquiStep<C>) -> Data:
  match opt:
    case NoStep{}: Unit
    case SomeStep{e}: B.Q.eq(equi_step_erased(~C, e), B.Q.zero())

def equi_eval_end_eq_start(~C: EC.EquiCat, o1: OptEquiStep<C>, o2: OptEquiStep<C>) -> Bool:
  match o1 o2:
    case SomeStep{e1} SomeStep{e2}: q_dec_eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2))
    case _ _: True{}

def EquiSemEndEqStart(~C: EC.EquiCat, o1: OptEquiStep<C>, o2: OptEquiStep<C>) -> Data:
  match o1 o2:
    case SomeStep{e1} SomeStep{e2}: B.Q.eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2))
    case _ _: Unit

def equi_eval_rel(~C: EC.EquiCat, +env: List<&2, EquiStep<C>>, +r: EquiRel) -> Bool:
  match r:
    case ECRelMonotone{i}: equi_eval_monotone(~C, equi_env_get(C, env, i))
    case ECRelZeroErasure{i}: equi_eval_zero_erasure(~C, equi_env_get(C, env, i))
    case ECRelEndEqStart{i1, i2}: equi_eval_end_eq_start(~C, equi_env_get(C, env, i1), equi_env_get(C, env, i2))
    case ECRelFalse{}: False{}

def EquiSem(~C: EC.EquiCat, +env: List<&2, EquiStep<C>>, +r: EquiRel) -> Data:
  match r:
    case ECRelMonotone{i}: EquiSemMonotone(~C, equi_env_get(C, env, i))
    case ECRelZeroErasure{i}: EquiSemZeroErasure(~C, equi_env_get(C, env, i))
    case ECRelEndEqStart{i1, i2}: EquiSemEndEqStart(~C, equi_env_get(C, env, i1), equi_env_get(C, env, i2))
    case ECRelFalse{}: Empty

def equi_monotone_sound(~C: EC.EquiCat, +opt: OptEquiStep<C>, h: {equi_eval_monotone(~C, opt) == True{} : Bool}) -> EquiSemMonotone(~C, opt):
  match opt h:
    case NoStep{} _: Unit{}
    case SomeStep{+e} h: B.Q.le_of_dec(B.Q.zero(), equi_step_erased(~C, e), h)

def equi_monotone_complete(~C: EC.EquiCat, +opt: OptEquiStep<C>, h: EquiSemMonotone(~C, opt)) -> {equi_eval_monotone(~C, opt) == True{} : Bool}:
  match opt h:
    case NoStep{} _: {==}
    case SomeStep{+e} h: q_dec_le_complete(B.Q.zero(), equi_step_erased(~C, e), h)

def equi_zero_erasure_sound(~C: EC.EquiCat, +opt: OptEquiStep<C>, h: {equi_eval_zero_erasure(~C, opt) == True{} : Bool}) -> EquiSemZeroErasure(~C, opt):
  match opt h:
    case NoStep{} _: Unit{}
    case SomeStep{+e} h: q_dec_eq_sound(equi_step_erased(~C, e), B.Q.zero(), h)

def equi_zero_erasure_complete(~C: EC.EquiCat, +opt: OptEquiStep<C>, h: EquiSemZeroErasure(~C, opt)) -> {equi_eval_zero_erasure(~C, opt) == True{} : Bool}:
  match opt h:
    case NoStep{} _: {==}
    case SomeStep{+e} h: q_dec_eq_complete(equi_step_erased(~C, e), B.Q.zero(), h)

def equi_end_eq_start_sound(~C: EC.EquiCat, +o1: OptEquiStep<C>, +o2: OptEquiStep<C>,
  h: {equi_eval_end_eq_start(~C, o1, o2) == True{} : Bool}) -> EquiSemEndEqStart(~C, o1, o2):
  match o1 o2 h:
    case SomeStep{+e1} SomeStep{+e2} h: q_dec_eq_sound(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2), h)
    case NoStep{} _ _: Unit{}
    case SomeStep{_} NoStep{} _: Unit{}

def equi_end_eq_start_complete(~C: EC.EquiCat, +o1: OptEquiStep<C>, +o2: OptEquiStep<C>,
  h: EquiSemEndEqStart(~C, o1, o2)) -> {equi_eval_end_eq_start(~C, o1, o2) == True{} : Bool}:
  match o1 o2 h:
    case SomeStep{+e1} SomeStep{+e2} h: q_dec_eq_complete(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2), h)
    case NoStep{} _ _: {==}
    case SomeStep{_} NoStep{} _: {==}

def equi_sem_sound(~C: EC.EquiCat, +env: List<&2, EquiStep<C>>, +r: EquiRel,
  h: {equi_eval_rel(~C, env, r) == True{} : Bool}) -> EquiSem(~C, env, r):
  match r h:
    case ECRelMonotone{i} h: equi_monotone_sound(~C, equi_env_get(C, env, i), h)
    case ECRelZeroErasure{i} h: equi_zero_erasure_sound(~C, equi_env_get(C, env, i), h)
    case ECRelEndEqStart{i1, i2} h: equi_end_eq_start_sound(~C, equi_env_get(C, env, i1), equi_env_get(C, env, i2), h)
    case ECRelFalse{} hf: B.Bool.false_ne_true(hf)

def equi_sem_complete(~C: EC.EquiCat, +env: List<&2, EquiStep<C>>, +r: EquiRel,
  h: EquiSem(~C, env, r)) -> {equi_eval_rel(~C, env, r) == True{} : Bool}:
  match r h:
    case ECRelMonotone{i} h: equi_monotone_complete(~C, equi_env_get(C, env, i), h)
    case ECRelZeroErasure{i} h: equi_zero_erasure_complete(~C, equi_env_get(C, env, i), h)
    case ECRelEndEqStart{i1, i2} h: equi_end_eq_start_complete(~C, equi_env_get(C, env, i1), equi_env_get(C, env, i2), h)
    case ECRelFalse{} e: B.Empty.elim({False{} == True{} : Bool}, e)

def EquiCatSig(~C: EC.EquiCat) -> PolySig:
  MkPolySig{
    EquiStep<C>,
    EquiRel,
    +env => +r => equi_eval_rel(~C, env, r),
    +env => +r => EquiSem(~C, env, r),
    +env => +r => h => equi_sem_sound(~C, env, r, h),
    +env => +r => h => equi_sem_complete(~C, env, r, h),
    ECRelMonotone{0n},
    ECRelFalse{},
    +env => e => e
  }

def CompassOmegaProof(~C: EC.EquiCat, -env: List<&2, EquiStep<C>>, -phi: PolyForm<EquiRel>) -> Type:
  PolyOmegaProof<EquiCatSig(~C), env, phi>

def CompassSentenceProof(~C: EC.EquiCat, -phi: PolyForm<EquiRel>) -> Type:
  PolySentenceProof(EquiCatSig(~C), phi)

def compass_omega_cert(~C: EC.EquiCat) -> PolyOmegaCert(~EquiCatSig(~C)):
  poly_omega_cert(~EquiCatSig(~C))

# Compass-of-Time Formulas & Universal Theorems Inside `CompassOmegaProof(~C)`!
def FormCompassNoFreeLunch() -> PolyForm<EquiRel>:
  PAll{PAtom{ECRelMonotone{0n}}}

# Closed universal reversible potential-preservation sentence:
# forall e1 e2. (Phi_dst(e1) = Phi_src(e2) /\ Phi_dst(e2) = Phi_src(e1)) -> (dPhi(e1) = 0 /\ dPhi(e2) = 0)
def FormCompassReversibleZeroErasure() -> PolyForm<EquiRel>:
  PAll{PAll{POr{PNegAtom{ECRelEndEqStart{1n, 0n}},
            POr{PNegAtom{ECRelEndEqStart{0n, 1n}},
                PAnd{PAtom{ECRelZeroErasure{1n}}, PAtom{ECRelZeroErasure{0n}}}}}}}

def equi_step_erased_nonneg(~C: EC.EquiCat, +e: EquiStep<C>) -> B.Q.nonneg(equi_step_erased(~C, e)):
  match e:
    case MkEquiStep{+A, +Bt, +f, +s}: EC.catErased_nonneg(~C, A, Bt, f, s)

# THEOREM 3A (COMPASS OF TIME INSIDE `CompassOmegaProof(~C)` FOR EVERY `EquiCat` `C`):
def compass_omega_no_free_lunch(~C: EC.EquiCat) -> CompassSentenceProof(~C, FormCompassNoFreeLunch()):
  poly_sentence_complete(~EquiCatSig(~C), FormCompassNoFreeLunch(), +e => equi_step_erased_nonneg(~C, e))

def equi_step_le(~C: EC.EquiCat, +e: EquiStep<C>) -> B.Q.le(equi_step_phi_dst(~C, e), equi_step_phi_src(~C, e)):
  match e:
    case MkEquiStep{+A, +Bt, +f, +s}: EC.EquiCat.no_free_lunch(C, A, Bt, f, s)

def equi_step_erased_eq_sub(~C: EC.EquiCat, +e: EquiStep<C>) ->
  B.Q.eq(equi_step_erased(~C, e), B.Q.sub(equi_step_phi_src(~C, e), equi_step_phi_dst(~C, e))):
  match e:
    case MkEquiStep{+A, +Bt, +f, +s}: B.Q.eq_refl(EC.catErased(~C, A, Bt, f, s))

def compass_rev_step2(~C: EC.EquiCat, +e1: EquiStep<C>, +e2: EquiStep<C>,
  +h12: B.Q.eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2)),
  bv: Bool, hb: {q_dec_eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1)) == bv : Bool}) ->
  B.POr<&0, &0, B.Not(B.Q.eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1))),
                B.PAnd<&0, &0, B.Q.eq(equi_step_erased(~C, e1), B.Q.zero()), B.Q.eq(equi_step_erased(~C, e2), B.Q.zero())>>:
  match bv hb:
    case False{} hf:
      B.OrL{h21 => B.Bool.true_ne_false(Equal.trans(Bool, True{}, q_dec_eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1)), False{},
        Equal.sym(Bool, q_dec_eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1)), True{},
          q_dec_eq_complete(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1), h21)), hf))}
    case True{} ht:
      +h21 = q_dec_eq_sound(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1), ht)
      +p1 = equi_step_phi_src(~C, e1)
      +q1 = equi_step_phi_dst(~C, e1)
      +p2 = equi_step_phi_src(~C, e2)
      +q2 = equi_step_phi_dst(~C, e2)
      +hl1 = equi_step_le(~C, e1)
      +hl2 = equi_step_le(~C, e2)
      +hp1_le_q1 = B.Q.le_rw(q2, p1, p2, q1, h21, B.Q.eq_sym(q1, p2, h12), hl2)
      +heq1 = B.Q.le_antisymm(q1, p1, hl1, hp1_le_q1)
      +hp2_le_q2 = B.Q.le_rw(q1, p2, p1, q2, h12, B.Q.eq_sym(q2, p1, h21), hl1)
      +heq2 = B.Q.le_antisymm(q2, p2, hl2, hp2_le_q2)
      +hz1 = B.Q.eq_trans(equi_step_erased(~C, e1), B.Q.sub(p1, q1), B.Q.zero(), equi_step_erased_eq_sub(~C, e1),
        B.Q.eq_trans(B.Q.sub(p1, q1), B.Q.sub(p1, p1), B.Q.zero(), B.Q.sub_congr(p1, p1, q1, p1, B.Q.eq_refl(p1), heq1), B.Q.add_neg_self(p1)))
      +hz2 = B.Q.eq_trans(equi_step_erased(~C, e2), B.Q.sub(p2, q2), B.Q.zero(), equi_step_erased_eq_sub(~C, e2),
        B.Q.eq_trans(B.Q.sub(p2, q2), B.Q.sub(p2, p2), B.Q.zero(), B.Q.sub_congr(p2, p2, q2, p2, B.Q.eq_refl(p2), heq2), B.Q.add_neg_self(p2)))
      B.OrR{B.AndIntro{hz1, hz2}}

def compass_rev_step1(~C: EC.EquiCat, +e1: EquiStep<C>, +e2: EquiStep<C>,
  bv: Bool, hb: {q_dec_eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2)) == bv : Bool}) ->
  B.POr<&0, &0, B.Not(B.Q.eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2))),
    B.POr<&0, &0, B.Not(B.Q.eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1))),
                  B.PAnd<&0, &0, B.Q.eq(equi_step_erased(~C, e1), B.Q.zero()), B.Q.eq(equi_step_erased(~C, e2), B.Q.zero())>>>:
  match bv hb:
    case False{} hf:
      B.OrL{h12 => B.Bool.true_ne_false(Equal.trans(Bool, True{}, q_dec_eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2)), False{},
        Equal.sym(Bool, q_dec_eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2)), True{},
          q_dec_eq_complete(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2), h12)), hf))}
    case True{} ht:
      +h12 = q_dec_eq_sound(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2), ht)
      B.OrR{compass_rev_step2(~C, e1, e2, h12, q_dec_eq(equi_step_phi_dst(~C, e2), equi_step_phi_src(~C, e1)), {==})}

# THEOREM 3B (UNIVERSAL REVERSIBLE ZERO-ERASURE LAW INSIDE `CompassOmegaProof(~C)`):
def compass_omega_reversible_zero_erasure(~C: EC.EquiCat) -> CompassSentenceProof(~C, FormCompassReversibleZeroErasure()):
  poly_sentence_complete(~EquiCatSig(~C), FormCompassReversibleZeroErasure(),
    +e1 => +e2 => compass_rev_step1(~C, e1, e2, q_dec_eq(equi_step_phi_dst(~C, e1), equi_step_phi_src(~C, e2)), {==}))

# THEOREM 3C (EVERY `EquiIso` PRESERVES POTENTIAL `ΔΦ(E.fwd, s) = 0` INSIDE `CompassOmegaProof(~C)`):
def compass_omega_iso_zero_erasure(~C: EC.EquiCat, +A: EC.EquiCat.Obj(C), +Bt: EC.EquiCat.Obj(C),
  E: EC.EquiIso<C, A, Bt>, +s: EC.EquiCat.State(C, A)) ->
  CompassOmegaProof(~C, Con{MkEquiStep{A, Bt, EC.EquiIso.fwd(C, A, Bt, E), s}, Nil{}}, PAtom{ECRelZeroErasure{0n}}):
  match E:
    case EC.EquiIso{+fwd, +bwd, bwd_fwd, fwd_bwd}:
      poly_omega_complete(~EquiCatSig(~C), Con{MkEquiStep{A, Bt, fwd, s}, Nil{}},
        PAtom{ECRelZeroErasure{0n}}, EC.iso_forces_zero_erasure(~C, A, Bt, EC.EquiIso{fwd, bwd, bwd_fwd, fwd_bwd}, s))

# THEOREM 3D (EVERY IDENTITY ARROW HAS ZERO ERASURE INSIDE `CompassOmegaProof(~C)`):
def compass_omega_id_zero_erasure(~C: EC.EquiCat, +A: EC.EquiCat.Obj(C), +s: EC.EquiCat.State(C, A)) ->
  CompassOmegaProof(~C, Con{MkEquiStep{A, A, EC.EquiCat.id(C, A), s}, Nil{}}, PAtom{ECRelZeroErasure{0n}}):
  poly_omega_complete(~EquiCatSig(~C), Con{MkEquiStep{A, A, EC.EquiCat.id(C, A), s}, Nil{}},
    PAtom{ECRelZeroErasure{0n}}, EC.catErased_id_zero(~C, A, s))

# Concrete Hurwitz-Norm Shell `EquiCat` Witness (State = Hurwitz norm shell `N(q) : Nat`,
# reversible unit-preserving identity `HSId` and dissipative collapse `HSZero`)
type HurwShellHom is Data:
  HSId{}
  HSZero{}

def hurw_shell_apply(f: HurwShellHom, s: Nat) -> Nat:
  match f:
    case HSId{}: s
    case HSZero{}: 0n

def hurw_shell_comp(g: HurwShellHom, f: HurwShellHom) -> HurwShellHom:
  match g f:
    case HSId{} x: x
    case HSZero{} _: HSZero{}

def hurw_shell_comp_apply(g: HurwShellHom, f: HurwShellHom, +s: Nat) ->
  {hurw_shell_apply(hurw_shell_comp(g, f), s) == hurw_shell_apply(g, hurw_shell_apply(f, s)) : Nat}:
  match g f:
    case HSId{} HSId{}: {==}
    case HSId{} HSZero{}: {==}
    case HSZero{} HSId{}: {==}
    case HSZero{} HSZero{}: {==}

def hurw_shell_nfl(f: HurwShellHom, +s: Nat) -> B.Q.le(N.q_of_nat(hurw_shell_apply(f, s)), N.q_of_nat(s)):
  match f:
    case HSId{}: B.Q.le_refl(N.q_of_nat(s))
    case HSZero{}: N.q_of_nat_nonneg(s)

def HurwShellEquiCat() -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj,
    _ => Nat,
    _ => s => N.q_of_nat(s),
    _ => s => N.q_of_nat_nonneg(s),
    _ => _ => HurwShellHom,
    _ => _ => f => s => hurw_shell_apply(f, s),
    _ => HSId{},
    _ => _ => _ => g => f => hurw_shell_comp(g, f),
    _ => _ => {==},
    _ => _ => _ => g => f => s => hurw_shell_comp_apply(g, f, s),
    _ => _ => f => s => hurw_shell_nfl(f, s)
  }

def hurw_shell_iso() -> EC.EquiIso<HurwShellEquiCat(), EC.Star{}, EC.Star{}>:
  EC.EquiIso{HSId{}, HSId{}, _ => {==}, _ => {==}}

# ----------------------------------------------------------------------------
# 9. Concrete Pillar 3: `NatSig` (`NatOmegaProof`) — 1D Peano Arithmetic as a
#    Direct Specialization of `PolyOmegaProof`
# ----------------------------------------------------------------------------

type NatRel is Data:
  NREq{t1: OC.ArithTerm, t2: OC.ArithTerm}
  NRLe{t1: OC.ArithTerm, t2: OC.ArithTerm}

def nat_eval_rel(+env: List<&2, Nat>, +r: NatRel) -> Bool:
  match r:
    case NREq{t1, t2}: N.nat_eq_bool(OC.eval(env, t1), OC.eval(env, t2))
    case NRLe{t1, t2}: N.nat_le_bool(OC.eval(env, t1), OC.eval(env, t2))

def NatSem(+env: List<&2, Nat>, +r: NatRel) -> Data:
  match r:
    case NREq{t1, t2}: {OC.eval(env, t1) == OC.eval(env, t2) : Nat}
    case NRLe{t1, t2}: N.NatLe(OC.eval(env, t1), OC.eval(env, t2))

def nat_sem_sound(+env: List<&2, Nat>, +r: NatRel, h: {nat_eval_rel(env, r) == True{} : Bool}) -> NatSem(env, r):
  match r h:
    case NREq{+t1, +t2} h: N.nat_eq_bool_sound(OC.eval(env, t1), OC.eval(env, t2), h)
    case NRLe{+t1, +t2} h: N.nat_le_bool_sound(OC.eval(env, t1), OC.eval(env, t2), h)

def nat_sem_complete(+env: List<&2, Nat>, +r: NatRel, h: NatSem(env, r)) -> {nat_eval_rel(env, r) == True{} : Bool}:
  match r h:
    case NREq{+t1, +t2} h: N.nat_eq_bool_complete(OC.eval(env, t1), OC.eval(env, t2), h)
    case NRLe{+t1, +t2} h: N.nat_le_bool_complete(OC.eval(env, t1), OC.eval(env, t2), h)

def NatSig() -> PolySig:
  MkPolySig{
    Nat,
    NatRel,
    +env => +r => nat_eval_rel(env, r),
    +env => +r => NatSem(env, r),
    +env => +r => h => nat_sem_sound(env, r, h),
    +env => +r => h => nat_sem_complete(env, r, h),
    NRLe{OC.TZero{}, OC.TVar{0n}},
    NREq{OC.TZero{}, OC.TSucc{OC.TZero{}}},
    +env => h => N.nat_zero_ne_succ(0n, h)
  }

def NatOmegaProof(-env: List<&2, Nat>, -phi: PolyForm<NatRel>) -> Type:
  PolyOmegaProof<NatSig(), env, phi>

def NatSentenceProof(-phi: PolyForm<NatRel>) -> Type:
  PolySentenceProof(NatSig(), phi)

def nat_omega_cert() -> PolyOmegaCert(~NatSig()):
  poly_omega_cert(~NatSig())

# Exact embedding from 1D Peano `OC.NNFForm` into polymorphic `PolyForm<NatRel>`:
def nnf_to_nat_poly(phi: OC.NNFForm) -> PolyForm<NatRel>:
  match phi:
    case OC.FEq{t1, t2}: PAtom{NREq{t1, t2}}
    case OC.FNeq{t1, t2}: PNegAtom{NREq{t1, t2}}
    case OC.FLe{t1, t2}: PAtom{NRLe{t1, t2}}
    case OC.FGt{t1, t2}: PNegAtom{NRLe{t1, t2}}
    case OC.FAnd{a, b}: PAnd{nnf_to_nat_poly(a), nnf_to_nat_poly(b)}
    case OC.FOr{a, b}: POr{nnf_to_nat_poly(a), nnf_to_nat_poly(b)}
    case OC.FAll{body}: PAll{nnf_to_nat_poly(body)}
    case OC.FEx{body}: PEx{nnf_to_nat_poly(body)}

def holds_in_n_to_nat_poly(+phi: OC.NNFForm, +env: List<&2, Nat>, h: OC.HoldsInN(phi, env)) ->
  PolyHolds(~NatSig(), nnf_to_nat_poly(phi), env):
  match phi h:
    case OC.FEq{_, _} h: h
    case OC.FNeq{_, _} h: h
    case OC.FLe{_, _} h: h
    case OC.FGt{+t1, +t2} hlt: hle => N.nat_lt_not_le(OC.eval(env, t2), OC.eval(env, t1), hlt, hle)
    case OC.FAnd{+a, +b} B.AndIntro{ha, hb}: B.AndIntro{holds_in_n_to_nat_poly(a, env, ha), holds_in_n_to_nat_poly(b, env, hb)}
    case OC.FOr{+a, +b} B.OrL{ha}: B.OrL{holds_in_n_to_nat_poly(a, env, ha)}
    case OC.FOr{+a, +b} B.OrR{hb}: B.OrR{holds_in_n_to_nat_poly(b, env, hb)}
    case OC.FAll{+body} hall: +n => holds_in_n_to_nat_poly(body, Con{n, env}, hall(n))
    case OC.FEx{+body} B.ExIntro{+n, hn}: B.ExIntro{n, holds_in_n_to_nat_poly(body, Con{n, env}, hn)}

def peano_omega_embeds_in_poly(+env: List<&2, Nat>, +phi: OC.NNFForm, d: OC.OmegaProof<env, phi>) ->
  NatOmegaProof(env, nnf_to_nat_poly(phi)):
  poly_omega_complete(~NatSig(), env, nnf_to_nat_poly(phi), holds_in_n_to_nat_poly(phi, env, OC.omega_sound(env, phi, d)))

def nat_omega_thm_add_comm() -> NatSentenceProof(nnf_to_nat_poly(OC.FormAddComm())):
  peano_omega_embeds_in_poly(Nil{}, OC.FormAddComm(), OC.omega_thm_add_comm())

def nat_omega_thm_mul_comm() -> NatSentenceProof(nnf_to_nat_poly(OC.FormMulComm())):
  peano_omega_embeds_in_poly(Nil{}, OC.FormMulComm(), OC.omega_thm_mul_comm())

def nat_omega_thm_monotone() -> NatSentenceProof(PolyMonotone(NatSig())):
  poly_sentence_complete(~NatSig(), PolyMonotone(NatSig()), +n => B.ExIntro{n, {==}})

def nat_omega_thm_every_ge2_has_prime_divisor() -> NatSentenceProof(nnf_to_nat_poly(OC.FormEveryGe2HasPrimeDivisor())):
  peano_omega_embeds_in_poly(Nil{}, OC.FormEveryGe2HasPrimeDivisor(), OC.omega_thm_every_ge2_has_prime_divisor())


# ============================================================================
# PART 3 — MASTER ZERO-AXIOM CERTIFICATE (`HurwitzOmegaCert` & `ton_hurwitz_omega`)
# ============================================================================

type CompassEquiCatCertOf<
  -C: EC.EquiCat,
  -Cert: Type,
  -NFL: Type,
  -Rev: Type,
  -IsoZ: Type,
  -IdZ: Type> is Type:
  MkCompassEquiCatCert{
    omega_cert: Cert,
    no_free_lunch: NFL,
    reversible_zero_erasure: Rev,
    iso_zero_erasure: IsoZ,
    id_zero_erasure: IdZ
  }

def CompassEquiCatCert(~C: EC.EquiCat) -> Type:
  CompassEquiCatCertOf<
    C,
    PolyOmegaCert(~EquiCatSig(~C)),
    CompassSentenceProof(~C, FormCompassNoFreeLunch()),
    CompassSentenceProof(~C, FormCompassReversibleZeroErasure()),
    @+A: EC.EquiCat.Obj(C) -> @+Bt: EC.EquiCat.Obj(C) -> @E: EC.EquiIso<C, A, Bt> -> @+s: EC.EquiCat.State(C, A) ->
      CompassOmegaProof(~C, Con{MkEquiStep{A, Bt, EC.EquiIso.fwd(C, A, Bt, E), s}, Nil{}}, PAtom{ECRelZeroErasure{0n}}),
    @+A: EC.EquiCat.Obj(C) -> @+s: EC.EquiCat.State(C, A) ->
      CompassOmegaProof(~C, Con{MkEquiStep{A, A, EC.EquiCat.id(C, A), s}, Nil{}}, PAtom{ECRelZeroErasure{0n}})>

def ton_compass_omega(~C: EC.EquiCat) -> CompassEquiCatCert(~C):
  MkCompassEquiCatCert{
    compass_omega_cert(~C),
    compass_omega_no_free_lunch(~C),
    compass_omega_reversible_zero_erasure(~C),
    +A => +Bt => E => +s => compass_omega_iso_zero_erasure(~C, A, Bt, E, s),
    +A => +s => compass_omega_id_zero_erasure(~C, A, s)
  }

type HurwitzOmegaCert is Type:
  MkHurwitzOmegaCert{
    # Part 1 — Hurwitz Integer Quaternions (24-Cell Lattice)
    non_commutative:
      B.PAnd<&2, &0, hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_k()),
      B.PAnd<&2, &0, hurw_eq(hurw_mul(hurw_j(), hurw_i()), hurw_neg(hurw_k())),
                     B.Not(hurw_eq(hurw_mul(hurw_i(), hurw_j()), hurw_mul(hurw_j(), hurw_i())))>>,
    norm_mul:
      @+p: Hurw -> @+q: Hurw -> {hurw_norm(hurw_mul(p, q)) == N.nat_mul(hurw_norm(p), hurw_norm(q)) : Nat},
    norm_zero_iff:
      @+q: Hurw -> B.PAnd<&0, &0, {hurw_norm(q) == 0n : Nat} -> hurw_eq(q, hurw_zero()), hurw_eq(q, hurw_zero()) -> {hurw_norm(q) == 0n : Nat}>,
    half_is_unit:
      B.PAnd<&2, &2, {hurw_norm(hurw_half()) == 1n : Nat}, hurw_eq(hurw_mul(hurw_half(), hurw_conj(hurw_half())), hurw_one())>,
    right_div:
      @+a: Hurw -> @+b: Hurw -> N.NatLe(1n, hurw_norm(b)) -> HurwRightDiv<a, b>,
    left_div:
      @+a: Hurw -> @+b: Hurw -> N.NatLe(1n, hurw_norm(b)) -> HurwLeftDiv<a, b>,
    right_gcd:
      @+a: Hurw -> @+b: Hurw -> HurwRightGcd<a, b>,
    prime_norm_irreducible:
      @+p: Hurw -> @+hp: N.IsPrime(hurw_norm(p)) -> IsHurwIrreducible(p),
    prime_2_irreducible: IsHurwIrreducible(hurw_prime_2()),
    prime_3_irreducible: IsHurwIrreducible(hurw_prime_3()),
    prime_5_irreducible: IsHurwIrreducible(hurw_prime_5()),
    factorize_ge2:
      @+a: Hurw -> N.NatLe(2n, hurw_norm(a)) -> HurwFactorization<a>,
    factorize:
      @+a: Hurw -> N.NatLe(1n, hurw_norm(a)) -> HurwUnitFactorization<a>,

    # Part 2 — Unified Polymorphic ω-Completeness & All Three Concrete Pillars
    poly_neg_inv:
      @-Rel: Data -> @+phi: PolyForm<Rel> -> {poly_neg(Rel, poly_neg(Rel, phi)) == phi : PolyForm<Rel>},

    # Pillar 1: HurwitzSig (4D Non-Commutative Quaternions)
    hurwitz_cert: PolyOmegaCert(~HurwitzSig()),
    hurwitz_thm_non_comm: HurwitzSentenceProof(FormHurwNonComm()),
    hurwitz_thm_half_unit: HurwitzSentenceProof(FormHurwHalfUnit()),
    hurwitz_thm_norm_mul: HurwitzSentenceProof(FormHurwNormMul()),
    hurwitz_thm_monotone: HurwitzSentenceProof(PolyMonotone(HurwitzSig())),
    hurwitz_thm_right_div: HurwitzSentenceProof(FormHurwRightDiv()),
    hurwitz_thm_left_div: HurwitzSentenceProof(FormHurwLeftDiv()),
    hurwitz_thm_every_ge2_has_irred_factor: HurwitzSentenceProof(FormHurwEveryGe2HasIrredFactor()),
    hurwitz_thm_factorization: @+a: Hurw -> N.NatLe(2n, hurw_norm(a)) -> HurwitzOmegaFactorization<a>,

    # Pillar 2: EquiCatSig (Compass of Time over HurwShellEquiCat + polymorphic ton_compass_omega)
    compass_hurw_shell: CompassEquiCatCert(~HurwShellEquiCat()),
    compass_hurw_shell_iso_witness:
      @+s: Nat -> CompassOmegaProof(~HurwShellEquiCat(), Con{MkEquiStep{EC.Star{}, EC.Star{}, HSId{}, s}, Nil{}}, PAtom{ECRelZeroErasure{0n}}),

    # Pillar 3: NatSig (1D Peano Arithmetic Specialization)
    nat_cert: PolyOmegaCert(~NatSig()),
    peano_embeds_in_poly:
      @+env: List<&2, Nat> -> @+phi: OC.NNFForm -> OC.OmegaProof<env, phi> -> NatOmegaProof(env, nnf_to_nat_poly(phi)),
    nat_thm_add_comm: NatSentenceProof(nnf_to_nat_poly(OC.FormAddComm())),
    nat_thm_mul_comm: NatSentenceProof(nnf_to_nat_poly(OC.FormMulComm())),
    nat_thm_monotone: NatSentenceProof(PolyMonotone(NatSig())),
    nat_thm_every_ge2_has_prime_divisor: NatSentenceProof(nnf_to_nat_poly(OC.FormEveryGe2HasPrimeDivisor()))
  }

def ton_hurwitz_omega() -> HurwitzOmegaCert:
  MkHurwitzOmegaCert{
    hurw_non_commutative(),
    +p => +q => hurw_norm_mul(p, q),
    +q => hurw_norm_zero_iff(q),
    hurw_half_is_unit(),
    +a => +b => hpos => hurw_right_div(a, b, hpos),
    +a => +b => hpos => hurw_left_div(a, b, hpos),
    +a => +b => hurw_right_gcd(a, b),
    +p => +hp => hurw_prime_norm_irreducible(p, hp),
    hurw_prime_2_irreducible(),
    hurw_prime_3_irreducible(),
    hurw_prime_5_irreducible(),
    +a => hge2 => hurw_factorize_ge2(a, hge2),
    +a => hpos => hurw_factorize(a, hpos),
    Rel => +phi => poly_neg_involutive(Rel, phi),
    hurwitz_omega_cert(),
    hurwitz_omega_thm_non_comm(),
    hurwitz_omega_thm_half_unit(),
    hurwitz_omega_thm_norm_mul(),
    hurwitz_omega_thm_monotone(),
    hurwitz_omega_thm_right_div(),
    hurwitz_omega_thm_left_div(),
    hurwitz_omega_thm_every_ge2_has_irred_factor(),
    +a => hge2 => hurwitz_omega_thm_factorization(a, hge2),
    ton_compass_omega(~HurwShellEquiCat()),
    +s => compass_omega_iso_zero_erasure(~HurwShellEquiCat(), EC.Star{}, EC.Star{}, hurw_shell_iso(), s),
    nat_omega_cert(),
    +env => +phi => d => peano_omega_embeds_in_poly(env, phi, d),
    nat_omega_thm_add_comm(),
    nat_omega_thm_mul_comm(),
    nat_omega_thm_monotone(),
    nat_omega_thm_every_ge2_has_prime_divisor()
  }
