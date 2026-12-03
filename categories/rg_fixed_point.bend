import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N
import ./scales.bend as Sc

# ============================================================================
# Theory of N (`ToN`) - Category Island: Scale-Invariant Hierarchical K_4
# Renormalization-Group Fixed-Point Tower vs Additive Coupling Collapse
# (`categories/rg_fixed_point.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`,
# `categories/polynomials.bend`, `categories/naturals.bend`, and
# `categories/scales.bend` in 100% pure constructive Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Constructive escape from Barrier 3 on growing-size graphs N_k = 4^(k+1):
#   1. Proof-free exact rational inversion `q_inv`, division `q_div`,
#      positive cancellation combinators, and decidable `q_min`.
#   2. Hierarchical K_4 blow-up geometry: N_k = 4^(k+1) -> infinity,
#      dimension accounting `1 + 3 + 4*(N_k - 1) = 4*N_k = N_{k+1}`,
#      recursive degree `d_k = 3*(1+r)^k`, weights `w_k = r*d_k / (3*N_k)`.
#   3. Exact Block-Spectrum Decomposition Theorem (constant 0, inter-block
#      `4r/(3*(1+r))`, intra-block `(r + mu)/(1+r)`, dimension accounting).
#   4. Exact RG Fixed-Point & Phase Transition Theorem at `r = 3`:
#      - Subcritical / critical (`0 < r <= 3`): `rg_gap(r, 1+k) == 4r/(3*(1+r))`
#        for ALL `k : Nat` (exact non-decaying RG fixed point!).
#      - Supercritical (`r > 3`): `rg_gap(r, k) > 1` for ALL `k : Nat`,
#        strictly decreasing towards `1+`.
#   5. Growing-size `Sc.ScaleTower` (`k4_rg_tower`) + `Sc.HasUniformContinuumGap`
#      for EVERY `r > 0`, exact `beta_crit(r) = 3 / mu_*(r) = 9*(1+r) / (4*r)`
#      (`0 < r <= 3`), and concrete witnesses at `r = 1/2`, `r = 1`, `r = 3`.
#   6. Contrast Theorem: additive coupling (`d_k = 3 + k*c`,
#      `mu_k^add = 4c / (3*(3 + (k+1)*c))`) yields a valid `Sc.ScaleTower`
#      with `Sc.HasAllFiniteGaps` yet refutes `Sc.HasUniformContinuumGap`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Proof-Free Rational Inversion, Division, Order Combinators & `q_min`
# ----------------------------------------------------------------------------

def q_third() -> B.Q: B.Q{B.Z.one(), B.Pos.three()}
def q_four_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.three()}
def q_two_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.two()), B.Pos.three()}
def q_four_ninths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.nine()}
def q_nine_halves() -> B.Q: B.Q{B.Z.of_pos(B.Pos.nine()), B.Pos.two()}
def q_twentyseven_quarters() -> B.Q: B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.nine())), B.Pos.four()}
def q_six() -> B.Q: B.Q.of_pos(B.Pos.six())
def q_nine() -> B.Q: B.Q.of_pos(B.Pos.nine())
def q_twelve() -> B.Q: B.Q.of_pos(B.Pos.twelve())

def q_pos_three() -> B.Q.pos(B.Q.three()): B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})
def q_pos_four() -> B.Q.pos(B.Q.four()): B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==})
def q_pos_four_thirds() -> B.Q.pos(q_four_thirds()): B.Q.lt_of_dec(B.Q.zero(), q_four_thirds(), {==})

# Proof-free positive rational inversion via `B.Z.norm` (never reduces proof terms).
def z_is_canonical(z: B.Z) -> Type:
  match z:
    case B.Z{B.BP{_}, B.BP{_}}: Empty
    case _: Unit

def z_norm_pos_canonical(+p: B.Pos, +n: B.Pos, w: B.Pos.CmpContWitness<EQ{}, p, n>) -> z_is_canonical(B.Z.norm.pos(p, n, w)):
  match w:
    case B.CCLT{B.ExIntro{_, _}, _}: Unit{}
    case B.CCEQ{_, _}: Unit{}
    case B.CCGT{B.ExIntro{_, _}, _}: Unit{}

def z_norm_canonical(+z: B.Z) -> z_is_canonical(B.Z.norm(z)):
  match z:
    case B.Z{B.BZ{}, _}: Unit{}
    case B.Z{B.BP{_}, B.BZ{}}: Unit{}
    case B.Z{B.BP{p}, B.BP{n}}: z_norm_pos_canonical(p, n, B.Pos.cmp_cont_witness(p, n, EQ{}))

def q_inv_z(z: B.Z, d: B.Pos) -> B.Q:
  match z:
    case B.Z{B.BP{p}, B.BZ{}}: B.Q{B.Z.of_pos(d), p}
    case _: B.Q.zero()

def q_inv(+x: B.Q) -> B.Q:
  match x:
    case B.Q{num, den}: q_inv_z(B.Z.norm(num), den)

def q_div(+a: B.Q, +b: B.Q) -> B.Q: B.Q.mul(a, q_inv(b))

def q_neg_bnat_nonpos(+n: B.BNat, +d: B.Pos) -> B.Q.le(B.Q{B.Z{B.BZ{}, n}, d}, B.Q.zero()):
  B.ExIntro{B.BNat.mul(n, B.BP{B.P1{}}), {==}}

def q_inv_z_spec(+z: B.Z, +d: B.Pos, hcan: z_is_canonical(z), hpos: B.Q.pos(B.Q{z, d})) ->
  B.PAnd<&2, &2, B.Q.pos(q_inv_z(z, d)), B.Q.eq(B.Q.mul(B.Q{z, d}, q_inv_z(z, d)), B.Q.one())>:
  match z hcan hpos:
    case B.Z{B.BP{p}, B.BZ{}} _ _:
      B.AndIntro{B.PosQ.q_pos(B.PosQ{d, p}), B.Q.mul_inv_posq(B.PosQ{p, d})}
    case B.Z{B.BZ{}, n} _ hp:
      B.Empty.elim(B.PAnd<&2, &2, B.Q.pos(B.Q.zero()), B.Q.eq(B.Q.mul(B.Q{B.Z{B.BZ{}, n}, d}, B.Q.zero()), B.Q.one())>,
        B.Q.lt_not_le(B.Q.zero(), B.Q{B.Z{B.BZ{}, n}, d}, hp, q_neg_bnat_nonpos(n, d)))
    case B.Z{B.BP{p}, B.BP{n}} he _:
      B.Empty.elim(B.PAnd<&2, &2, B.Q.pos(B.Q.zero()), B.Q.eq(B.Q.mul(B.Q{B.Z{B.BP{p}, B.BP{n}}, d}, B.Q.zero()), B.Q.one())>, he)

def q_inv_spec(+x: B.Q, +hx: B.Q.pos(x)) -> B.PAnd<&2, &2, B.Q.pos(q_inv(x)), B.Q.eq(B.Q.mul(x, q_inv(x)), B.Q.one())>:
  match x hx:
    case B.Q{num, den} hx:
      +zn = B.Z.norm(num)
      +heq = B.Z.eq_mul_pos(den, zn, num, B.Z.norm_eq(num))
      +hp = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q{num, den}, B.Q{zn, den},
        B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q{zn, den}, B.Q{num, den}, heq), hx)
      +sp = q_inv_z_spec(zn, den, z_norm_canonical(num), hp)
      B.AndIntro{B.PAnd.fst(&2, &2, B.Q.pos(q_inv_z(zn, den)), B.Q.eq(B.Q.mul(B.Q{zn, den}, q_inv_z(zn, den)), B.Q.one()), sp),
        B.Q.eq_trans(B.Q.mul(B.Q{num, den}, q_inv_z(zn, den)), B.Q.mul(B.Q{zn, den}, q_inv_z(zn, den)), B.Q.one(),
          B.Q.mul_congr(B.Q{num, den}, B.Q{zn, den}, q_inv_z(zn, den), q_inv_z(zn, den),
            B.Q.eq_sym(B.Q{zn, den}, B.Q{num, den}, heq), B.Q.eq_refl(q_inv_z(zn, den))),
          B.PAnd.snd(&2, &2, B.Q.pos(q_inv_z(zn, den)), B.Q.eq(B.Q.mul(B.Q{zn, den}, q_inv_z(zn, den)), B.Q.one()), sp))}

def q_inv_pos(+x: B.Q, +hx: B.Q.pos(x)) -> B.Q.pos(q_inv(x)):
  B.PAnd.fst(&2, &2, B.Q.pos(q_inv(x)), B.Q.eq(B.Q.mul(x, q_inv(x)), B.Q.one()), q_inv_spec(x, hx))

def q_mul_inv(+x: B.Q, +hx: B.Q.pos(x)) -> B.Q.eq(B.Q.mul(x, q_inv(x)), B.Q.one()):
  B.PAnd.snd(&2, &2, B.Q.pos(q_inv(x)), B.Q.eq(B.Q.mul(x, q_inv(x)), B.Q.one()), q_inv_spec(x, hx))

def q_div_pos(+a: B.Q, +b: B.Q, +ha: B.Q.pos(a), +hb: B.Q.pos(b)) -> B.Q.pos(q_div(a, b)):
  B.Q.pos_mul_pos(a, q_inv(b), ha, q_inv_pos(b, hb))

def q_div_nonneg(+a: B.Q, +b: B.Q, +ha: B.Q.nonneg(a), +hb: B.Q.pos(b)) -> B.Q.nonneg(q_div(a, b)):
  B.Q.mul_nonneg(a, q_inv(b), ha, B.Q.le_of_lt(B.Q.zero(), q_inv(b), q_inv_pos(b, hb)))

def q_mul_swap_l(+a: B.Q, +b: B.Q, +c: B.Q) -> B.Q.eq(B.Q.mul(B.Q.mul(a, b), c), B.Q.mul(b, B.Q.mul(a, c))):
  R.Ring.q_eq({Con{a, Con{b, Con{c, Nil{}}}} : R.QEnv()},
    R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QV{2}}}, {==})

def q_mul_div_cancel(+a: B.Q, +b: B.Q, +hb: B.Q.pos(b)) -> B.Q.eq(B.Q.mul(b, q_div(a, b)), a):
  +ib = q_inv(b)
  B.Q.eq_trans(B.Q.mul(b, B.Q.mul(a, ib)), B.Q.mul(a, B.Q.mul(b, ib)), a,
    R.Ring.q_eq({Con{a, Con{b, Con{ib, Nil{}}}} : R.QEnv()},
      R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QV{2}}}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, {==}),
    B.Q.eq_trans(B.Q.mul(a, B.Q.mul(b, ib)), B.Q.mul(a, B.Q.one()), a,
      B.Q.mul_congr_r(a, B.Q.mul(b, ib), B.Q.one(), q_mul_inv(b, hb)), B.Q.mul_one_r(a)))

def q_mul_scale_div_cancel(+c: B.Q, +a: B.Q, +b: B.Q, +hb: B.Q.pos(b)) -> B.Q.eq(B.Q.mul(B.Q.mul(c, b), q_div(a, b)), B.Q.mul(c, a)):
  B.Q.eq_trans(B.Q.mul(B.Q.mul(c, b), q_div(a, b)), B.Q.mul(c, B.Q.mul(b, q_div(a, b))), B.Q.mul(c, a),
    B.Q.mul_assoc(c, b, q_div(a, b)), B.Q.mul_congr_r(c, B.Q.mul(b, q_div(a, b)), a, q_mul_div_cancel(a, b, hb)))

def q_mul_scale_r_div_cancel(+c: B.Q, +a: B.Q, +b: B.Q, +hb: B.Q.pos(b)) -> B.Q.eq(B.Q.mul(B.Q.mul(b, c), q_div(a, b)), B.Q.mul(c, a)):
  B.Q.eq_trans(B.Q.mul(B.Q.mul(b, c), q_div(a, b)), B.Q.mul(c, B.Q.mul(b, q_div(a, b))), B.Q.mul(c, a),
    q_mul_swap_l(b, c, q_div(a, b)), B.Q.mul_congr_r(c, B.Q.mul(b, q_div(a, b)), a, q_mul_div_cancel(a, b, hb)))

def q_mul_pos_cancel_l(+p: B.Q, +a: B.Q, +b: B.Q, +hp: B.Q.pos(p), +h: B.Q.eq(B.Q.mul(p, a), B.Q.mul(p, b))) -> B.Q.eq(a, b):
  B.Q.le_antisymm(a, b,
    B.Q.le_mul_pos_cancel_left(p, a, b, hp, B.Q.le_of_eq(B.Q.mul(p, a), B.Q.mul(p, b), h)),
    B.Q.le_mul_pos_cancel_left(p, b, a, hp, B.Q.le_of_eq(B.Q.mul(p, b), B.Q.mul(p, a), B.Q.eq_sym(B.Q.mul(p, a), B.Q.mul(p, b), h))))

def q_lt_of_mul_pos_l(+p: B.Q, +a: B.Q, +b: B.Q, +hp: B.Q.pos(p), +h: B.Q.lt(B.Q.mul(p, a), B.Q.mul(p, b))) -> B.Q.lt(a, b):
  B.Q.lt_of_le_ne(a, b, B.Q.le_mul_pos_cancel_left(p, a, b, hp, B.Q.le_of_lt(B.Q.mul(p, a), B.Q.mul(p, b), h)),
    heq => B.Q.lt_not_le(B.Q.mul(p, a), B.Q.mul(p, b), h,
      B.Q.le_of_eq(B.Q.mul(p, b), B.Q.mul(p, a), B.Q.mul_congr_r(p, b, a, B.Q.eq_sym(a, b, heq)))))

def q_div_eq_of_mul(+a: B.Q, +b: B.Q, +x: B.Q, +hb: B.Q.pos(b), +hmul: B.Q.eq(B.Q.mul(b, x), a)) -> B.Q.eq(q_div(a, b), x):
  q_mul_pos_cancel_l(b, q_div(a, b), x, hb,
    B.Q.eq_trans(B.Q.mul(b, q_div(a, b)), a, B.Q.mul(b, x), q_mul_div_cancel(a, b, hb), B.Q.eq_sym(B.Q.mul(b, x), a, hmul)))

# Denominator-clearing combinators for rational differences and strict/weak inequalities.
def q_sub_eq_div_by_scale(+d: B.Q, +a: B.Q, +b: B.Q, +da: B.Q, +db: B.Q, +num: B.Q, +hd: B.Q.pos(d),
  +ha: B.Q.eq(B.Q.mul(d, a), da), +hb: B.Q.eq(B.Q.mul(d, b), db), +hsub: B.Q.eq(B.Q.sub(da, db), num)) ->
  B.Q.eq(B.Q.sub(a, b), q_div(num, d)):
  +hmul = B.Q.eq_trans(B.Q.mul(d, B.Q.sub(a, b)), B.Q.sub(B.Q.mul(d, a), B.Q.mul(d, b)), num, B.Q.mul_sub(d, a, b),
    B.Q.eq_trans(B.Q.sub(B.Q.mul(d, a), B.Q.mul(d, b)), B.Q.sub(da, db), num,
      B.Q.sub_congr(B.Q.mul(d, a), da, B.Q.mul(d, b), db, ha, hb), hsub))
  B.Q.eq_sym(q_div(num, d), B.Q.sub(a, b), q_div_eq_of_mul(num, d, B.Q.sub(a, b), hd, hmul))

def q_le_of_sub_eq_nn(+a: B.Q, +b: B.Q, +d: B.Q, +hsub: B.Q.eq(B.Q.sub(b, a), d), +hd: B.Q.nonneg(d)) -> B.Q.le(a, b):
  B.Q.le_of_nonneg_sub(a, b, B.Q.le_rw(B.Q.zero(), B.Q.zero(), d, B.Q.sub(b, a), B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(b, a), d, hsub), hd))

def q_lt_by_scale(+p: B.Q, +a: B.Q, +b: B.Q, +pa: B.Q, +pb: B.Q, +d: B.Q, +hp: B.Q.pos(p),
  +hL: B.Q.eq(B.Q.mul(p, a), pa), +hR: B.Q.eq(B.Q.mul(p, b), pb), +hsub: B.Q.eq(B.Q.sub(pb, pa), d), +hd: B.Q.pos(d)) ->
  B.Q.lt(a, b):
  +hlt = B.Q.lt_of_pos_sub(pa, pb, B.Q.lt_rw(B.Q.zero(), B.Q.zero(), d, B.Q.sub(pb, pa), B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(B.Q.sub(pb, pa), d, hsub), hd))
  q_lt_of_mul_pos_l(p, a, b, hp, B.Q.lt_rw(pa, B.Q.mul(p, a), pb, B.Q.mul(p, b),
    B.Q.eq_sym(B.Q.mul(p, a), pa, hL), B.Q.eq_sym(B.Q.mul(p, b), pb, hR), hlt))

def q_of_pos_ge_one(+p: B.Pos) -> B.Q.le(B.Q.one(), B.Q.of_pos(p)):
  B.PosQ.q_le_of_le(B.PosQ.one(), B.PosQ.of_pos(p),
    B.BNat.le_rw(B.BP{B.P1{}}, B.BP{B.Pos.mul(B.P1{}, B.P1{})}, B.BP{p}, B.BP{B.Pos.mul(p, B.P1{})}, {==},
      Equal.cong(B.Pos, B.BNat, t => B.BP{t}, p, B.Pos.mul(p, B.P1{}), Equal.sym(B.Pos, B.Pos.mul(p, B.P1{}), p, B.Pos.mul_one_r(p))),
      B.Pos.lt_to_bnat_lt.zero(p)))

def q_pow(+x: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n: B.Q.one()
    case 1n+p: B.Q.mul(x, q_pow(x, p))

# Exact decidable rational minimum `q_min(a, b)`.
def q_min.pick(a: B.Q, b: B.Q, le: Bool) -> B.Q:
  match le:
    case True{}: a
    case False{}: b

def q_min(+a: B.Q, +b: B.Q) -> B.Q: q_min.pick(a, b, B.Q.dec_le(a, b))

def q_min_le_r.go(+a: B.Q, +b: B.Q, c: Bool, hc: {B.Q.dec_le(a, b) == c : Bool}) -> B.Q.le(q_min.pick(a, b, c), b):
  match c hc:
    case True{} ht: B.Q.le_of_dec(a, b, ht)
    case False{} _: B.Q.le_refl(b)

def q_min_le_r(+a: B.Q, +b: B.Q) -> B.Q.le(q_min(a, b), b): q_min_le_r.go(a, b, B.Q.dec_le(a, b), {==})

def q_min_eq_l.go(+a: B.Q, +b: B.Q, hab: B.Q.le(a, b), c: Bool, hc: {B.Q.dec_le(a, b) == c : Bool}) -> B.Q.eq(q_min.pick(a, b, c), a):
  match c hc:
    case True{} _: B.Q.eq_refl(a)
    case False{} hf: B.Empty.elim(B.Q.eq(b, a), B.Q.lt_not_le(b, a, B.Q.lt_of_dec(b, a, hf), hab))

def q_min_eq_l(+a: B.Q, +b: B.Q, hab: B.Q.le(a, b)) -> B.Q.eq(q_min(a, b), a): q_min_eq_l.go(a, b, hab, B.Q.dec_le(a, b), {==})

def q_min_gt.go(+c: B.Q, +a: B.Q, +b: B.Q, ha: B.Q.lt(c, a), hb: B.Q.lt(c, b), fl: Bool) -> B.Q.lt(c, q_min.pick(a, b, fl)):
  match fl:
    case True{}: ha
    case False{}: hb

def q_min_gt(+c: B.Q, +a: B.Q, +b: B.Q, ha: B.Q.lt(c, a), hb: B.Q.lt(c, b)) -> B.Q.lt(c, q_min(a, b)):
  q_min_gt.go(c, a, b, ha, hb, B.Q.dec_le(a, b))

# ----------------------------------------------------------------------------
# 2. Hierarchical K_4 Blow-Up Geometry, Dimension Accounting, Degrees & Weights
# ----------------------------------------------------------------------------

def pow4(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+p: N.nat_mul(4n, pow4(p))

# Vertex count at RG level `k`: `N_k = 4^(k+1)` (`4, 16, 64, 256, ...`).
def tower_size(k: Nat) -> Nat: pow4(1n+k)
def tower_size_step(+k: Nat) -> {tower_size(1n+k) == N.nat_mul(4n, tower_size(k)) : Nat}: {==}

def tower_size_pred(k: Nat) -> Nat:
  match k:
    case 0n: 3n
    case 1n+p: Nat.add(3n, N.nat_mul(4n, tower_size_pred(p)))

def tower_size_pred_eq(+k: Nat) -> {1n+tower_size_pred(k) == tower_size(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+p:
      +m = tower_size_pred(p)
      Equal.trans(Nat, Nat.add(4n, N.nat_mul(4n, m)), N.nat_mul(4n, 1n+m), N.nat_mul(4n, tower_size(p)),
        Equal.sym(Nat, N.nat_mul(4n, 1n+m), Nat.add(4n, N.nat_mul(4n, m)), N.nat_mul_succ_r(4n, m)),
        Equal.cong(Nat, Nat, t => N.nat_mul(4n, t), 1n+m, tower_size(p), tower_size_pred_eq(p)))

# EXACT DIMENSION ACCOUNTING: `1 + 3 + 4*(N_k - 1) == 4*N_k == N_{k+1}`.
def dim_accounting_nat(+m: Nat) -> {Nat.add(1n, Nat.add(3n, N.nat_mul(4n, m))) == N.nat_mul(4n, 1n+m) : Nat}:
  Equal.sym(Nat, N.nat_mul(4n, 1n+m), Nat.add(4n, N.nat_mul(4n, m)), N.nat_mul_succ_r(4n, m))

def rg_dim_accounting(+k: Nat) -> {Nat.add(1n, Nat.add(3n, N.nat_mul(4n, tower_size_pred(k)))) == tower_size(1n+k) : Nat}:
  tower_size_pred_eq(1n+k)

def tower_size_q_pos(+k: Nat) -> B.Q.pos(N.q_of_nat(tower_size(k))):
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), N.q_of_nat(1n+tower_size_pred(k)), N.q_of_nat(tower_size(k)),
    B.Q.eq_refl(B.Q.zero()), N.q_of_nat_congr(1n+tower_size_pred(k), tower_size(k), tower_size_pred_eq(k)),
    N.q_of_nat_succ_pos(tower_size_pred(k)))

# Unbounded growth: `k < 4^(k+1)` for every `k : Nat` (`N_k -> infinity`).
def nat_lt_succ_add(+a: Nat, +b: Nat, +c: Nat, h: N.NatLt(a, b)) -> N.NatLt(1n+a, Nat.add(b, 1n+c)):
  match h:
    case B.ExIntro{+d, hd}:
      +e = Equal.cong(Nat, Nat, x => 1n+x, 1n+Nat.add(a, Nat.add(d, c)), Nat.add(Nat.add(a, d), 1n+c),
        Equal.trans(Nat, 1n+Nat.add(a, Nat.add(d, c)), 1n+Nat.add(Nat.add(a, d), c), Nat.add(Nat.add(a, d), 1n+c),
          Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, Nat.add(d, c)), Nat.add(Nat.add(a, d), c),
            Equal.sym(Nat, Nat.add(Nat.add(a, d), c), Nat.add(a, Nat.add(d, c)), N.nat_add_assoc(a, d, c))),
          Equal.sym(Nat, Nat.add(Nat.add(a, d), 1n+c), 1n+Nat.add(Nat.add(a, d), c), N.nat_add_succ_r(Nat.add(a, d), c))))
      B.ExIntro{Nat.add(d, c), Equal.trans(Nat, 1n+Nat.add(1n+a, Nat.add(d, c)), Nat.add(1n+Nat.add(a, d), 1n+c),
        Nat.add(b, 1n+c), e, Equal.cong(Nat, Nat, x => Nat.add(x, 1n+c), 1n+Nat.add(a, d), b, hd))}

def tower_size_unbounded(+k: Nat) -> N.NatLt(k, tower_size(k)):
  match k:
    case 0n: B.ExIntro{3n, {==}}
    case 1n+p:
      +t = tower_size(p)
      +tp = tower_size_pred(p)
      N.nat_lt_rew_r(1n+p, Nat.add(t, Nat.add(1n+tp, Nat.add(t, Nat.add(t, 0n)))), tower_size(1n+p),
        Equal.cong(Nat, Nat, x => Nat.add(t, Nat.add(x, Nat.add(t, Nat.add(t, 0n)))), 1n+tp, t, tower_size_pred_eq(p)),
        nat_lt_succ_add(p, t, Nat.add(tp, Nat.add(t, Nat.add(t, 0n))), tower_size_unbounded(p)))

# Base level G_0 = K_4 (d_0 = 3, normalized Laplacian eigenvalues 0 and 4/3).
def k4_const_lap_zero() -> B.Q.eq(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), q_third())), B.Q.zero()): {==}
def k4_nontriv_lap_four_thirds() -> B.Q.eq(B.Q.sub(B.Q.one(), B.Q.neg(q_third())), q_four_thirds()): {==}

# Recursive total degree `d_k = 3*(1+r)^k` and inter-block edge weight `w_k = r*d_k / (3*N_k)`.
def one_plus_r_pos(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.pos(B.Q.add(B.Q.one(), r)): B.Q.pos_add_pos(B.Q.one(), r, B.Q.pos_one(), hr)
def three_1pr_pos(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.pos(B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))):
  B.Q.pos_mul_pos(B.Q.three(), B.Q.add(B.Q.one(), r), q_pos_three(), one_plus_r_pos(r, hr))

def rg_degree(+r: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n: B.Q.three()
    case 1n+p: B.Q.mul(B.Q.add(B.Q.one(), r), rg_degree(r, p))

def rg_degree_closed_form(+r: B.Q, +k: Nat) -> B.Q.eq(rg_degree(r, k), B.Q.mul(B.Q.three(), q_pow(B.Q.add(B.Q.one(), r), k))):
  match k:
    case 0n: B.Q.eq_sym(B.Q.mul(B.Q.three(), B.Q.one()), B.Q.three(), B.Q.mul_one_r(B.Q.three()))
    case 1n+p:
      +s = B.Q.add(B.Q.one(), r)
      +qp = q_pow(s, p)
      B.Q.eq_trans(B.Q.mul(s, rg_degree(r, p)), B.Q.mul(s, B.Q.mul(B.Q.three(), qp)), B.Q.mul(B.Q.three(), B.Q.mul(s, qp)),
        B.Q.mul_congr_r(s, rg_degree(r, p), B.Q.mul(B.Q.three(), qp), rg_degree_closed_form(r, p)),
        R.Ring.q_eq({Con{s, Con{qp, Nil{}}} : R.QEnv()},
          R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.three()}, R.QV{1}}}, R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{1}}}, {==}))

def rg_degree_pos(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) -> B.Q.pos(rg_degree(r, k)):
  match k:
    case 0n: q_pos_three()
    case 1n+p: B.Q.pos_mul_pos(B.Q.add(B.Q.one(), r), rg_degree(r, p), one_plus_r_pos(r, hr), rg_degree_pos(r, hr, p))

def three_nk_pos(+k: Nat) -> B.Q.pos(B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k)))):
  B.Q.pos_mul_pos(B.Q.three(), N.q_of_nat(tower_size(k)), q_pos_three(), tower_size_q_pos(k))

def rg_edge_weight(+r: B.Q, +k: Nat) -> B.Q: q_div(B.Q.mul(r, rg_degree(r, k)), B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k))))

def rg_inter_degree_eq(+r: B.Q, +k: Nat) ->
  B.Q.eq(B.Q.mul(B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k))), rg_edge_weight(r, k)), B.Q.mul(r, rg_degree(r, k))):
  q_mul_div_cancel(B.Q.mul(r, rg_degree(r, k)), B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k))), three_nk_pos(k))

def rg_total_degree_eq(+r: B.Q, +k: Nat) ->
  B.Q.eq(B.Q.add(rg_degree(r, k), B.Q.mul(B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k))), rg_edge_weight(r, k))), rg_degree(r, 1n+k)):
  +dk = rg_degree(r, k)
  +inter = B.Q.mul(B.Q.mul(B.Q.three(), N.q_of_nat(tower_size(k))), rg_edge_weight(r, k))
  B.Q.eq_trans(B.Q.add(dk, inter), B.Q.add(dk, B.Q.mul(r, dk)), B.Q.mul(B.Q.add(B.Q.one(), r), dk),
    B.Q.add_congr(dk, dk, inter, B.Q.mul(r, dk), B.Q.eq_refl(dk), rg_inter_degree_eq(r, k)),
    R.Ring.q_eq({Con{r, Con{dk, Nil{}}} : R.QEnv()}, R.QAdd{R.QV{1}, R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, {==}))

def rg_intra_norm_weight_eq(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) ->
  B.Q.eq(q_div(rg_degree(r, k), rg_degree(r, 1n+k)), q_div(B.Q.one(), B.Q.add(B.Q.one(), r))):
  +dk = rg_degree(r, k)
  +s = B.Q.add(B.Q.one(), r)
  q_div_eq_of_mul(dk, rg_degree(r, 1n+k), q_div(B.Q.one(), s), rg_degree_pos(r, hr, 1n+k),
    B.Q.eq_trans(B.Q.mul(B.Q.mul(s, dk), q_div(B.Q.one(), s)), B.Q.mul(dk, B.Q.one()), dk,
      q_mul_scale_r_div_cancel(dk, B.Q.one(), s, one_plus_r_pos(r, hr)), B.Q.mul_one_r(dk)))

def rg_inter_norm_weight_eq(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) ->
  B.Q.eq(q_div(B.Q.mul(N.q_of_nat(tower_size(k)), rg_edge_weight(r, k)), rg_degree(r, 1n+k)),
         q_div(r, B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)))):
  +nk = N.q_of_nat(tower_size(k))
  +wk = rg_edge_weight(r, k)
  +dk = rg_degree(r, k)
  +s = B.Q.add(B.Q.one(), r)
  +y = q_div(r, B.Q.mul(B.Q.three(), s))
  +hL = B.Q.eq_trans(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(s, dk), y)), B.Q.mul(B.Q.mul(B.Q.mul(B.Q.three(), s), dk), y), B.Q.mul(r, dk),
    R.Ring.q_eq({Con{s, Con{dk, Con{y, Nil{}}}} : R.QEnv()},
      R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}},
      R.QMul{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{1}}, R.QV{2}}, {==}),
    B.Q.eq_trans(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.three(), s), dk), y), B.Q.mul(dk, r), B.Q.mul(r, dk),
      q_mul_scale_r_div_cancel(dk, r, B.Q.mul(B.Q.three(), s), three_1pr_pos(r, hr)), B.Q.mul_comm(dk, r)))
  +hR = B.Q.eq_trans(B.Q.mul(B.Q.three(), B.Q.mul(nk, wk)), B.Q.mul(B.Q.mul(B.Q.three(), nk), wk), B.Q.mul(r, dk),
    B.Q.eq_sym(B.Q.mul(B.Q.mul(B.Q.three(), nk), wk), B.Q.mul(B.Q.three(), B.Q.mul(nk, wk)), B.Q.mul_assoc(B.Q.three(), nk, wk)),
    rg_inter_degree_eq(r, k))
  q_div_eq_of_mul(B.Q.mul(nk, wk), rg_degree(r, 1n+k), y, rg_degree_pos(r, hr, 1n+k),
    q_mul_pos_cancel_l(B.Q.three(), B.Q.mul(B.Q.mul(s, dk), y), B.Q.mul(nk, wk), q_pos_three(),
      B.Q.eq_trans(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(s, dk), y)), B.Q.mul(r, dk), B.Q.mul(B.Q.three(), B.Q.mul(nk, wk)),
        hL, B.Q.eq_sym(B.Q.mul(B.Q.three(), B.Q.mul(nk, wk)), B.Q.mul(r, dk), hR))))

# ----------------------------------------------------------------------------
# 3. Exact Block-Spectrum Decomposition Theorem
# ----------------------------------------------------------------------------

def adj_const(+r: B.Q) -> B.Q:
  B.Q.add(q_div(B.Q.one(), B.Q.add(B.Q.one(), r)), q_div(B.Q.mul(B.Q.three(), r), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))))
def adj_inter(+r: B.Q) -> B.Q:
  B.Q.sub(q_div(B.Q.one(), B.Q.add(B.Q.one(), r)), q_div(r, B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))))
def adj_intra(+r: B.Q, +mu: B.Q) -> B.Q: q_div(B.Q.sub(B.Q.one(), mu), B.Q.add(B.Q.one(), r))
def lambda_inter(+r: B.Q) -> B.Q: q_div(B.Q.mul(B.Q.four(), r), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)))
def lambda_intra(+r: B.Q, +mu: B.Q) -> B.Q: q_div(B.Q.add(r, mu), B.Q.add(B.Q.one(), r))

# Mode 1 (Global Constant `1_4 x 1_{N_k}`): adjacency = 1, Laplacian = 0.
def rg_const_adj_eq_one(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.eq(adj_const(r), B.Q.one()):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  +hL = B.Q.eq_trans(B.Q.mul(d3, adj_const(r)),
    B.Q.add(B.Q.mul(d3, q_div(B.Q.one(), s)), B.Q.mul(d3, q_div(B.Q.mul(B.Q.three(), r), d3))),
    B.Q.add(B.Q.mul(B.Q.three(), B.Q.one()), B.Q.mul(B.Q.three(), r)),
    B.Q.mul_add(d3, q_div(B.Q.one(), s), q_div(B.Q.mul(B.Q.three(), r), d3)),
    B.Q.add_congr(B.Q.mul(d3, q_div(B.Q.one(), s)), B.Q.mul(B.Q.three(), B.Q.one()),
      B.Q.mul(d3, q_div(B.Q.mul(B.Q.three(), r), d3)), B.Q.mul(B.Q.three(), r),
      q_mul_scale_div_cancel(B.Q.three(), B.Q.one(), s, one_plus_r_pos(r, hr)),
      q_mul_div_cancel(B.Q.mul(B.Q.three(), r), d3, three_1pr_pos(r, hr))))
  +hR = R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()},
    R.QAdd{R.QMul{R.QC{B.Q.three()}, R.QC{B.Q.one()}}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}},
    R.QMul{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}}, R.QC{B.Q.one()}}, {==})
  q_mul_pos_cancel_l(d3, adj_const(r), B.Q.one(), three_1pr_pos(r, hr),
    B.Q.eq_trans(B.Q.mul(d3, adj_const(r)), B.Q.add(B.Q.mul(B.Q.three(), B.Q.one()), B.Q.mul(B.Q.three(), r)), B.Q.mul(d3, B.Q.one()), hL, hR))

def rg_const_lap_eq_zero(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.eq(B.Q.sub(B.Q.one(), adj_const(r)), B.Q.zero()):
  B.Q.sub_eq_zero_of_eq(B.Q.one(), adj_const(r), B.Q.eq_sym(adj_const(r), B.Q.one(), rg_const_adj_eq_one(r, hr)))

# Mode 2 (Inter-Block `u x 1_{N_k}`, `u _|_ 1_4`): adj = (3-r)/(3(1+r)), Lap = 4r/(3(1+r)).
def rg_inter_adj_eq(+r: B.Q, +hr: B.Q.pos(r)) ->
  B.Q.eq(adj_inter(r), q_div(B.Q.sub(B.Q.three(), r), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)))):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  q_sub_eq_div_by_scale(d3, q_div(B.Q.one(), s), q_div(r, d3), B.Q.mul(B.Q.three(), B.Q.one()), r, B.Q.sub(B.Q.three(), r),
    three_1pr_pos(r, hr), q_mul_scale_div_cancel(B.Q.three(), B.Q.one(), s, one_plus_r_pos(r, hr)),
    q_mul_div_cancel(r, d3, three_1pr_pos(r, hr)),
    B.Q.sub_congr(B.Q.mul(B.Q.three(), B.Q.one()), B.Q.three(), r, r, B.Q.mul_one_r(B.Q.three()), B.Q.eq_refl(r)))

def rg_inter_lap_eq(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.eq(B.Q.sub(B.Q.one(), adj_inter(r)), lambda_inter(r)):
  +d3 = B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))
  +hadj = B.Q.eq_trans(B.Q.mul(d3, adj_inter(r)), B.Q.mul(d3, q_div(B.Q.sub(B.Q.three(), r), d3)), B.Q.sub(B.Q.three(), r),
    B.Q.mul_congr_r(d3, adj_inter(r), q_div(B.Q.sub(B.Q.three(), r), d3), rg_inter_adj_eq(r, hr)),
    q_mul_div_cancel(B.Q.sub(B.Q.three(), r), d3, three_1pr_pos(r, hr)))
  q_sub_eq_div_by_scale(d3, B.Q.one(), adj_inter(r), d3, B.Q.sub(B.Q.three(), r), B.Q.mul(B.Q.four(), r),
    three_1pr_pos(r, hr), B.Q.mul_one_r(d3), hadj,
    R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}}, R.QSub{R.QC{B.Q.three()}, R.QV{0}}},
      R.QMul{R.QC{B.Q.four()}, R.QV{0}}, {==}))

# Mode 3 (Intra-Block `v x w`, `w _|_ 1_{N_k}`, `L_k w = mu w`): Lap = (r + mu)/(1+r).
def rg_intra_lap_eq(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q) -> B.Q.eq(B.Q.sub(B.Q.one(), adj_intra(r, mu)), lambda_intra(r, mu)):
  +s = B.Q.add(B.Q.one(), r)
  q_sub_eq_div_by_scale(s, B.Q.one(), adj_intra(r, mu), s, B.Q.sub(B.Q.one(), mu), B.Q.add(r, mu),
    one_plus_r_pos(r, hr), B.Q.mul_one_r(s), q_mul_div_cancel(B.Q.sub(B.Q.one(), mu), s, one_plus_r_pos(r, hr)),
    R.Ring.q_eq({Con{r, Con{mu, Nil{}}} : R.QEnv()},
      R.QSub{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QSub{R.QC{B.Q.one()}, R.QV{1}}}, R.QAdd{R.QV{0}, R.QV{1}}, {==}))

# Bundled Exact Block-Spectrum Decomposition Theorem (all 3 orthogonal subspaces + dimension accounting).
def rg_block_spectrum_decomposition(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q, +k: Nat) ->
  B.PAnd<&2, &2,
    B.PAnd<&2, &2, B.Q.eq(B.Q.sub(B.Q.one(), adj_const(r)), B.Q.zero()), B.Q.eq(B.Q.sub(B.Q.one(), adj_inter(r)), lambda_inter(r))>,
    B.PAnd<&2, &2, B.Q.eq(B.Q.sub(B.Q.one(), adj_intra(r, mu)), lambda_intra(r, mu)),
      {Nat.add(1n, Nat.add(3n, N.nat_mul(4n, tower_size_pred(k)))) == tower_size(1n+k) : Nat}>>:
  B.AndIntro{B.AndIntro{rg_const_lap_eq_zero(r, hr), rg_inter_lap_eq(r, hr)}, B.AndIntro{rg_intra_lap_eq(r, hr, mu), rg_dim_accounting(k)}}

# ----------------------------------------------------------------------------
# 4. Exact Recursive RG Gap, Fixed-Point & Phase Transition Theorem at `r = 3`
# ----------------------------------------------------------------------------

def rg_gap(+r: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n: q_four_thirds()
    case 1n+p: q_min(lambda_inter(r), lambda_intra(r, rg_gap(r, p)))

def lambda_intra_sub_inter(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q) ->
  B.Q.eq(B.Q.sub(lambda_intra(r, mu), lambda_inter(r)),
         q_div(B.Q.sub(B.Q.mul(B.Q.three(), mu), r), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)))):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  q_sub_eq_div_by_scale(d3, lambda_intra(r, mu), lambda_inter(r), B.Q.mul(B.Q.three(), B.Q.add(r, mu)),
    B.Q.mul(B.Q.four(), r), B.Q.sub(B.Q.mul(B.Q.three(), mu), r), three_1pr_pos(r, hr),
    q_mul_scale_div_cancel(B.Q.three(), B.Q.add(r, mu), s, one_plus_r_pos(r, hr)),
    q_mul_div_cancel(B.Q.mul(B.Q.four(), r), d3, three_1pr_pos(r, hr)),
    R.Ring.q_eq({Con{r, Con{mu, Nil{}}} : R.QEnv()},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QV{0}}, {==}))

def lambda_inter_sub_r_third(+r: B.Q, +hr: B.Q.pos(r)) ->
  B.Q.eq(B.Q.sub(lambda_inter(r), q_div(r, B.Q.three())),
         q_div(B.Q.mul(r, B.Q.sub(B.Q.three(), r)), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)))):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  q_sub_eq_div_by_scale(d3, lambda_inter(r), q_div(r, B.Q.three()), B.Q.mul(B.Q.four(), r), B.Q.mul(s, r),
    B.Q.mul(r, B.Q.sub(B.Q.three(), r)), three_1pr_pos(r, hr),
    q_mul_div_cancel(B.Q.mul(B.Q.four(), r), d3, three_1pr_pos(r, hr)),
    q_mul_scale_r_div_cancel(s, r, B.Q.three(), q_pos_three()),
    R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()},
      R.QSub{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{0}}},
      R.QMul{R.QV{0}, R.QSub{R.QC{B.Q.three()}, R.QV{0}}}, {==}))

def lambda_inter_pos(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.pos(lambda_inter(r)):
  q_div_pos(B.Q.mul(B.Q.four(), r), B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r)),
    B.Q.pos_mul_pos(B.Q.four(), r, q_pos_four(), hr), three_1pr_pos(r, hr))

def q_mul_three_four_thirds(+s: B.Q) -> B.Q.eq(B.Q.mul(B.Q.mul(B.Q.three(), s), q_four_thirds()), B.Q.mul(s, B.Q.four())):
  B.Q.eq_trans(B.Q.mul(B.Q.mul(B.Q.three(), s), q_four_thirds()), B.Q.mul(s, B.Q.mul(B.Q.three(), q_four_thirds())), B.Q.mul(s, B.Q.four()),
    q_mul_swap_l(B.Q.three(), s, q_four_thirds()), B.Q.mul_congr_r(s, B.Q.mul(B.Q.three(), q_four_thirds()), B.Q.four(), {==}))

def lambda_inter_lt_four_thirds(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.lt(lambda_inter(r), q_four_thirds()):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  q_lt_by_scale(d3, lambda_inter(r), q_four_thirds(), B.Q.mul(B.Q.four(), r), B.Q.mul(s, B.Q.four()), B.Q.four(),
    three_1pr_pos(r, hr), q_mul_div_cancel(B.Q.mul(B.Q.four(), r), d3, three_1pr_pos(r, hr)), q_mul_three_four_thirds(s),
    R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()},
      R.QSub{R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QC{B.Q.four()}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}, R.QC{B.Q.four()}, {==}),
    q_pos_four())

# --- Regime 1: Subcritical / Critical (`0 < r <= 3`) ---
def lambda_inter_ge_r_third(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three())) -> B.Q.le(q_div(r, B.Q.three()), lambda_inter(r)):
  +d3 = B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))
  q_le_of_sub_eq_nn(q_div(r, B.Q.three()), lambda_inter(r), q_div(B.Q.mul(r, B.Q.sub(B.Q.three(), r)), d3), lambda_inter_sub_r_third(r, hr),
    q_div_nonneg(B.Q.mul(r, B.Q.sub(B.Q.three(), r)), d3,
      B.Q.mul_nonneg(r, B.Q.sub(B.Q.three(), r), B.Q.le_of_lt(B.Q.zero(), r, hr), B.Q.nonneg_sub_of_le(r, B.Q.three(), hr3)), three_1pr_pos(r, hr)))

def lambda_inter_le_intra(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q, +hmu: B.Q.le(r, B.Q.mul(B.Q.three(), mu))) -> B.Q.le(lambda_inter(r), lambda_intra(r, mu)):
  +d3 = B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))
  q_le_of_sub_eq_nn(lambda_inter(r), lambda_intra(r, mu), q_div(B.Q.sub(B.Q.mul(B.Q.three(), mu), r), d3), lambda_intra_sub_inter(r, hr, mu),
    q_div_nonneg(B.Q.sub(B.Q.mul(B.Q.three(), mu), r), d3, B.Q.nonneg_sub_of_le(r, B.Q.mul(B.Q.three(), mu), hmu), three_1pr_pos(r, hr)))

def r_le_three_lambda_inter(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three())) -> B.Q.le(r, B.Q.mul(B.Q.three(), lambda_inter(r))):
  +r3 = q_div(r, B.Q.three())
  B.Q.le_rw(B.Q.mul(r3, B.Q.three()), r, B.Q.mul(lambda_inter(r), B.Q.three()), B.Q.mul(B.Q.three(), lambda_inter(r)),
    B.Q.eq_trans(B.Q.mul(r3, B.Q.three()), B.Q.mul(B.Q.three(), r3), r, B.Q.mul_comm(r3, B.Q.three()), q_mul_div_cancel(r, B.Q.three(), q_pos_three())),
    B.Q.mul_comm(lambda_inter(r), B.Q.three()),
    B.Q.le_mul_nonneg(r3, lambda_inter(r), B.Q.three(), lambda_inter_ge_r_third(r, hr, hr3), B.Q.le_of_lt(B.Q.zero(), B.Q.three(), q_pos_three())))

# EXACT RG FIXED POINT THEOREM (`0 < r <= 3`): `rg_gap(r, 1 + k) == 4r / (3*(1+r))` for ALL `k : Nat`!
def rg_gap_subcrit_fixed_point(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three()), +k: Nat) -> B.Q.eq(rg_gap(r, 1n+k), lambda_inter(r)):
  match k:
    case 0n:
      +hr4 = B.Q.le_trans(r, B.Q.three(), B.Q.mul(B.Q.three(), q_four_thirds()), hr3, B.Q.le_of_dec(B.Q.three(), B.Q.mul(B.Q.three(), q_four_thirds()), {==}))
      q_min_eq_l(lambda_inter(r), lambda_intra(r, q_four_thirds()), lambda_inter_le_intra(r, hr, q_four_thirds(), hr4))
    case 1n+p:
      +h3 = B.Q.le_rw(r, r, B.Q.mul(B.Q.three(), lambda_inter(r)), B.Q.mul(B.Q.three(), rg_gap(r, 1n+p)),
        B.Q.eq_refl(r), B.Q.mul_congr_r(B.Q.three(), lambda_inter(r), rg_gap(r, 1n+p),
          B.Q.eq_sym(rg_gap(r, 1n+p), lambda_inter(r), rg_gap_subcrit_fixed_point(r, hr, hr3, p))),
        r_le_three_lambda_inter(r, hr, hr3))
      q_min_eq_l(lambda_inter(r), lambda_intra(r, rg_gap(r, 1n+p)), lambda_inter_le_intra(r, hr, rg_gap(r, 1n+p), h3))

def rg_gap_subcrit_ge_inter(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three()), +k: Nat) -> B.Q.le(lambda_inter(r), rg_gap(r, k)):
  match k:
    case 0n: B.Q.le_of_lt(lambda_inter(r), q_four_thirds(), lambda_inter_lt_four_thirds(r, hr))
    case 1n+p: B.Q.le_of_eq(lambda_inter(r), rg_gap(r, 1n+p), B.Q.eq_sym(rg_gap(r, 1n+p), lambda_inter(r), rg_gap_subcrit_fixed_point(r, hr, hr3, p)))

# --- Regime 2: Supercritical (`r > 3`) ---
def lambda_inter_gt_one(+r: B.Q, +hr: B.Q.pos(r), +hgt: B.Q.lt(B.Q.three(), r)) -> B.Q.lt(B.Q.one(), lambda_inter(r)):
  +d3 = B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), r))
  q_lt_by_scale(d3, B.Q.one(), lambda_inter(r), d3, B.Q.mul(B.Q.four(), r), B.Q.sub(r, B.Q.three()),
    three_1pr_pos(r, hr), B.Q.mul_one_r(d3), q_mul_div_cancel(B.Q.mul(B.Q.four(), r), d3, three_1pr_pos(r, hr)),
    R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()}, R.QSub{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}}},
      R.QSub{R.QV{0}, R.QC{B.Q.three()}}, {==}), B.Q.pos_sub_of_lt(B.Q.three(), r, hgt))

def lambda_intra_gt_one(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q, +hmu: B.Q.lt(B.Q.one(), mu)) -> B.Q.lt(B.Q.one(), lambda_intra(r, mu)):
  +s = B.Q.add(B.Q.one(), r)
  q_lt_by_scale(s, B.Q.one(), lambda_intra(r, mu), s, B.Q.add(r, mu), B.Q.sub(mu, B.Q.one()),
    one_plus_r_pos(r, hr), B.Q.mul_one_r(s), q_mul_div_cancel(B.Q.add(r, mu), s, one_plus_r_pos(r, hr)),
    R.Ring.q_eq({Con{r, Con{mu, Nil{}}} : R.QEnv()}, R.QSub{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}},
      R.QSub{R.QV{1}, R.QC{B.Q.one()}}, {==}), B.Q.pos_sub_of_lt(B.Q.one(), mu, hmu))

def rg_gap_supercrit_gt_one(+r: B.Q, +hr: B.Q.pos(r), +hgt: B.Q.lt(B.Q.three(), r), +k: Nat) -> B.Q.lt(B.Q.one(), rg_gap(r, k)):
  match k:
    case 0n: B.Q.lt_of_dec(B.Q.one(), q_four_thirds(), {==})
    case 1n+p: q_min_gt(B.Q.one(), lambda_inter(r), lambda_intra(r, rg_gap(r, p)),
      lambda_inter_gt_one(r, hr, hgt), lambda_intra_gt_one(r, hr, rg_gap(r, p), rg_gap_supercrit_gt_one(r, hr, hgt, p)))

def lambda_intra_lt_of_gt_one(+r: B.Q, +hr: B.Q.pos(r), +mu: B.Q, +hmu: B.Q.lt(B.Q.one(), mu)) -> B.Q.lt(lambda_intra(r, mu), mu):
  +s = B.Q.add(B.Q.one(), r)
  q_lt_by_scale(s, lambda_intra(r, mu), mu, B.Q.add(r, mu), B.Q.mul(s, mu), B.Q.mul(r, B.Q.sub(mu, B.Q.one())),
    one_plus_r_pos(r, hr), q_mul_div_cancel(B.Q.add(r, mu), s, one_plus_r_pos(r, hr)), B.Q.eq_refl(B.Q.mul(s, mu)),
    R.Ring.q_eq({Con{r, Con{mu, Nil{}}} : R.QEnv()}, R.QSub{R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}},
      R.QMul{R.QV{0}, R.QSub{R.QV{1}, R.QC{B.Q.one()}}}, {==}),
    B.Q.pos_mul_pos(r, B.Q.sub(mu, B.Q.one()), hr, B.Q.pos_sub_of_lt(B.Q.one(), mu, hmu)))

def rg_gap_supercrit_strict_dec(+r: B.Q, +hr: B.Q.pos(r), +hgt: B.Q.lt(B.Q.three(), r), +k: Nat) -> B.Q.lt(rg_gap(r, 1n+k), rg_gap(r, k)):
  B.Q.le_lt_trans(rg_gap(r, 1n+k), lambda_intra(r, rg_gap(r, k)), rg_gap(r, k),
    q_min_le_r(lambda_inter(r), lambda_intra(r, rg_gap(r, k))),
    lambda_intra_lt_of_gt_one(r, hr, rg_gap(r, k), rg_gap_supercrit_gt_one(r, hr, hgt, k)))

# ----------------------------------------------------------------------------
# 5. Growing-Size `Sc.ScaleTower`, `Sc.HasUniformContinuumGap` & `beta_crit`
# ----------------------------------------------------------------------------

def rg_gap_pos(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) -> B.Q.pos(rg_gap(r, k)):
  match k:
    case 0n: q_pos_four_thirds()
    case 1n+p:
      q_min_gt(B.Q.zero(), lambda_inter(r), lambda_intra(r, rg_gap(r, p)), lambda_inter_pos(r, hr),
        q_div_pos(B.Q.add(r, rg_gap(r, p)), B.Q.add(B.Q.one(), r), B.Q.pos_add_pos(r, rg_gap(r, p), hr, rg_gap_pos(r, hr, p)), one_plus_r_pos(r, hr)))

def rg_gap_nonneg(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) -> B.Q.nonneg(rg_gap(r, k)): B.Q.le_of_lt(B.Q.zero(), rg_gap(r, k), rg_gap_pos(r, hr, k))

def rg_gap_noninc.subcrit(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three()), +k: Nat) -> B.Q.le(rg_gap(r, 1n+k), rg_gap(r, k)):
  match k:
    case 0n:
      B.Q.le_trans(rg_gap(r, 1n), lambda_inter(r), q_four_thirds(),
        B.Q.le_of_eq(rg_gap(r, 1n), lambda_inter(r), rg_gap_subcrit_fixed_point(r, hr, hr3, 0n)),
        B.Q.le_of_lt(lambda_inter(r), q_four_thirds(), lambda_inter_lt_four_thirds(r, hr)))
    case 1n+p:
      B.Q.le_of_eq(rg_gap(r, 2n+p), rg_gap(r, 1n+p),
        B.Q.eq_trans(rg_gap(r, 2n+p), lambda_inter(r), rg_gap(r, 1n+p),
          rg_gap_subcrit_fixed_point(r, hr, hr3, 1n+p), B.Q.eq_sym(rg_gap(r, 1n+p), lambda_inter(r), rg_gap_subcrit_fixed_point(r, hr, hr3, p))))

def rg_gap_noninc.go(+r: B.Q, +hr: B.Q.pos(r), +k: Nat,
  t: B.POr<&2, &2, B.Q.lt(r, B.Q.three()), B.POr<&2, &2, B.Q.eq(r, B.Q.three()), B.Q.lt(B.Q.three(), r)>>) -> B.Q.le(rg_gap(r, 1n+k), rg_gap(r, k)):
  match t:
    case B.OrL{hlt}: rg_gap_noninc.subcrit(r, hr, B.Q.le_of_lt(r, B.Q.three(), hlt), k)
    case B.OrR{B.OrL{heq}}: rg_gap_noninc.subcrit(r, hr, B.Q.le_of_eq(r, B.Q.three(), heq), k)
    case B.OrR{B.OrR{hgt}}: B.Q.le_of_lt(rg_gap(r, 1n+k), rg_gap(r, k), rg_gap_supercrit_strict_dec(r, hr, hgt, k))

def rg_gap_noninc(+r: B.Q, +hr: B.Q.pos(r), +k: Nat) -> B.Q.le(rg_gap(r, 1n+k), rg_gap(r, k)): rg_gap_noninc.go(r, hr, k, B.Q.tri(r, B.Q.three()))

# Growing-size hierarchical K_4 RG tower (level `k`: size `4^(k+1)`, degree `3*(1+r)^k`, gap `rg_gap(r, k)`).
def k4_rg_tower(+r: B.Q, +hr: B.Q.pos(r)) -> Sc.ScaleTower:
  Sc.ScaleTower{+k => rg_gap(r, k), +k => rg_gap_nonneg(r, hr, k), +k => rg_gap_noninc(r, hr, k)}

def k4_rg_has_all_finite_gaps(+r: B.Q, +hr: B.Q.pos(r)) -> Sc.HasAllFiniteGaps(k4_rg_tower(r, hr)): +k => rg_gap_pos(r, hr, k)

def k4_rg_has_uniform_gap.subcrit_pack(+r: B.Q, +hr: B.Q.pos(r), +hr3: B.Q.le(r, B.Q.three()),
  w: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), lambda_inter(r))>) -> Sc.HasUniformContinuumGap(k4_rg_tower(r, hr)):
  match w:
    case B.ExIntro{+mu0, +heq}:
      B.ExIntro{mu0, +k => B.Q.le_trans(B.Q.of_posq(mu0), lambda_inter(r), rg_gap(r, k),
        B.Q.le_of_eq(B.Q.of_posq(mu0), lambda_inter(r), heq), rg_gap_subcrit_ge_inter(r, hr, hr3, k))}

def k4_rg_has_uniform_gap.go(+r: B.Q, +hr: B.Q.pos(r),
  t: B.POr<&2, &2, B.Q.lt(r, B.Q.three()), B.POr<&2, &2, B.Q.eq(r, B.Q.three()), B.Q.lt(B.Q.three(), r)>>) ->
  Sc.HasUniformContinuumGap(k4_rg_tower(r, hr)):
  match t:
    case B.OrL{hlt}:
      k4_rg_has_uniform_gap.subcrit_pack(r, hr, B.Q.le_of_lt(r, B.Q.three(), hlt), B.Q.pos_of_qpos(lambda_inter(r), lambda_inter_pos(r, hr)))
    case B.OrR{B.OrL{heq}}:
      k4_rg_has_uniform_gap.subcrit_pack(r, hr, B.Q.le_of_eq(r, B.Q.three(), heq), B.Q.pos_of_qpos(lambda_inter(r), lambda_inter_pos(r, hr)))
    case B.OrR{B.OrR{hgt}}:
      B.ExIntro{B.PosQ.one(), +k => B.Q.le_of_lt(B.Q.one(), rg_gap(r, k), rg_gap_supercrit_gt_one(r, hr, hgt, k))}

# UNIVERSAL ESCAPE FROM BARRIER 3: For EVERY `r > 0`, `k4_rg_tower(r, hr)` has a uniform continuum gap!
def k4_rg_has_uniform_gap(+r: B.Q, +hr: B.Q.pos(r)) -> Sc.HasUniformContinuumGap(k4_rg_tower(r, hr)):
  k4_rg_has_uniform_gap.go(r, hr, B.Q.tri(r, B.Q.three()))

# Critical inverse temperature `beta_crit(r) = 3 / mu_*(r) = 9*(1+r) / (4*r)` for `0 < r <= 3`.
def beta_crit(+r: B.Q) -> B.Q: q_div(B.Q.three(), lambda_inter(r))
def beta_crit_closed(+r: B.Q) -> B.Q: q_div(B.Q.mul(q_nine(), B.Q.add(B.Q.one(), r)), B.Q.mul(B.Q.four(), r))

def beta_crit_eq_closed(+r: B.Q, +hr: B.Q.pos(r)) -> B.Q.eq(beta_crit(r), beta_crit_closed(r)):
  +s = B.Q.add(B.Q.one(), r)
  +d3 = B.Q.mul(B.Q.three(), s)
  +bc = beta_crit_closed(r)
  +hL = B.Q.eq_trans(B.Q.mul(d3, B.Q.mul(lambda_inter(r), bc)), B.Q.mul(B.Q.mul(d3, lambda_inter(r)), bc), B.Q.mul(q_nine(), s),
    B.Q.eq_sym(B.Q.mul(B.Q.mul(d3, lambda_inter(r)), bc), B.Q.mul(d3, B.Q.mul(lambda_inter(r), bc)), B.Q.mul_assoc(d3, lambda_inter(r), bc)),
    B.Q.eq_trans(B.Q.mul(B.Q.mul(d3, lambda_inter(r)), bc), B.Q.mul(B.Q.mul(B.Q.four(), r), bc), B.Q.mul(q_nine(), s),
      B.Q.mul_congr(B.Q.mul(d3, lambda_inter(r)), B.Q.mul(B.Q.four(), r), bc, bc,
        q_mul_div_cancel(B.Q.mul(B.Q.four(), r), d3, three_1pr_pos(r, hr)), B.Q.eq_refl(bc)),
      q_mul_div_cancel(B.Q.mul(q_nine(), s), B.Q.mul(B.Q.four(), r), B.Q.pos_mul_pos(B.Q.four(), r, q_pos_four(), hr))))
  +hR = R.Ring.q_eq({Con{s, Nil{}} : R.QEnv()},
    R.QMul{R.QC{q_nine()}, R.QV{0}}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QC{B.Q.three()}}, {==})
  q_div_eq_of_mul(B.Q.three(), lambda_inter(r), bc, lambda_inter_pos(r, hr),
    q_mul_pos_cancel_l(d3, B.Q.mul(lambda_inter(r), bc), B.Q.three(), three_1pr_pos(r, hr),
      B.Q.eq_trans(B.Q.mul(d3, B.Q.mul(lambda_inter(r), bc)), B.Q.mul(q_nine(), s), B.Q.mul(d3, B.Q.three()), hL, hR)))

# Concrete verified critical witnesses (`r = 1/2`, `r = 1`, `r = 3`).
def witness_r_half_mu() -> B.Q.eq(lambda_inter(B.Q.half()), q_four_ninths()): {==}
def witness_r_half_beta() -> B.Q.eq(beta_crit(B.Q.half()), q_twentyseven_quarters()): {==}
def witness_r_half_gap(+k: Nat) -> B.Q.eq(rg_gap(B.Q.half(), 1n+k), q_four_ninths()):
  B.Q.eq_trans(rg_gap(B.Q.half(), 1n+k), lambda_inter(B.Q.half()), q_four_ninths(),
    rg_gap_subcrit_fixed_point(B.Q.half(), B.Q.pos_half(), B.Q.le_of_dec(B.Q.half(), B.Q.three(), {==}), k), witness_r_half_mu())

def witness_r_one_mu() -> B.Q.eq(lambda_inter(B.Q.one()), q_two_thirds()): {==}
def witness_r_one_beta() -> B.Q.eq(beta_crit(B.Q.one()), q_nine_halves()): {==}
def witness_r_one_gap(+k: Nat) -> B.Q.eq(rg_gap(B.Q.one(), 1n+k), q_two_thirds()):
  B.Q.eq_trans(rg_gap(B.Q.one(), 1n+k), lambda_inter(B.Q.one()), q_two_thirds(),
    rg_gap_subcrit_fixed_point(B.Q.one(), B.Q.pos_one(), B.Q.le_of_dec(B.Q.one(), B.Q.three(), {==}), k), witness_r_one_mu())

def witness_r_three_mu() -> B.Q.eq(lambda_inter(B.Q.three()), B.Q.one()): {==}
def witness_r_three_beta() -> B.Q.eq(beta_crit(B.Q.three()), B.Q.three()): {==}
def witness_r_three_gap(+k: Nat) -> B.Q.eq(rg_gap(B.Q.three(), 1n+k), B.Q.one()):
  B.Q.eq_trans(rg_gap(B.Q.three(), 1n+k), lambda_inter(B.Q.three()), B.Q.one(),
    rg_gap_subcrit_fixed_point(B.Q.three(), q_pos_three(), B.Q.le_refl(B.Q.three()), k), witness_r_three_mu())

# ----------------------------------------------------------------------------
# 6. Contrast Theorem: Additive Coupling Collapses (Constructive Barrier 3)
# ----------------------------------------------------------------------------

# Constant inter-block degree `c > 0`: `d_k = 3 + k*c`, `mu_k^add = 4c / (3*(3 + (k+1)*c))`.
def add_degree(+c: B.Q, k: Nat) -> B.Q: B.Q.add(B.Q.three(), B.Q.mul(N.q_of_nat(k), c))
def add_inter_gap(+c: B.Q, +k: Nat) -> B.Q: q_div(B.Q.mul(B.Q.four(), c), B.Q.mul(B.Q.three(), add_degree(c, 1n+k)))

def three_add_deg_pos(+c: B.Q, +hc: B.Q.pos(c), +k: Nat) -> B.Q.pos(B.Q.mul(B.Q.three(), add_degree(c, k))):
  B.Q.pos_mul_pos(B.Q.three(), add_degree(c, k), q_pos_three(),
    B.Q.pos_add_nonneg(B.Q.three(), B.Q.mul(N.q_of_nat(k), c), q_pos_three(),
      B.Q.mul_nonneg(N.q_of_nat(k), c, N.q_of_nat_nonneg(k), B.Q.le_of_lt(B.Q.zero(), c, hc))))

def add_degree_step(+c: B.Q, +k: Nat) -> B.Q.eq(add_degree(c, 1n+k), B.Q.add(add_degree(c, k), c)):
  R.Ring.q_eq_ideal({Con{N.q_of_nat(k), Con{N.q_of_nat(1n+k), Con{c, Nil{}}}} : R.QEnv()},
    R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QV{1}, R.QV{2}}}, R.QAdd{R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{2}}}, R.QV{2}},
    Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, N.q_of_nat_succ_eq(k)}, Nil{}}, {==})

def add_inter_mode_lap_eq(+c: B.Q, +hc: B.Q.pos(c), +k: Nat) ->
  B.Q.eq(B.Q.sub(B.Q.one(), q_div(B.Q.sub(B.Q.mul(B.Q.three(), add_degree(c, k)), c),
    B.Q.mul(B.Q.three(), add_degree(c, 1n+k)))), add_inter_gap(c, k)):
  +dk = add_degree(c, k)
  +dk1 = add_degree(c, 1n+k)
  +d3 = B.Q.mul(B.Q.three(), dk1)
  q_sub_eq_div_by_scale(d3, B.Q.one(), q_div(B.Q.sub(B.Q.mul(B.Q.three(), dk), c), d3), d3,
    B.Q.sub(B.Q.mul(B.Q.three(), dk), c), B.Q.mul(B.Q.four(), c), three_add_deg_pos(c, hc, 1n+k), B.Q.mul_one_r(d3),
    q_mul_div_cancel(B.Q.sub(B.Q.mul(B.Q.three(), dk), c), d3, three_add_deg_pos(c, hc, 1n+k)),
    R.Ring.q_eq_ideal({Con{c, Con{dk, Con{dk1, Nil{}}}} : R.QEnv()},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QV{0}}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}},
      Con{R.EqHyp{R.QC{B.Q.three()}, R.QV{2}, R.QAdd{R.QV{1}, R.QV{0}}, add_degree_step(c, k)}, Nil{}}, {==}))

def add_gap(+c: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n: q_four_thirds()
    case 1n+p: add_inter_gap(c, p)

def add_gap_pos(+c: B.Q, +hc: B.Q.pos(c), +k: Nat) -> B.Q.pos(add_gap(c, k)):
  match k:
    case 0n: q_pos_four_thirds()
    case 1n+p: q_div_pos(B.Q.mul(B.Q.four(), c), B.Q.mul(B.Q.three(), add_degree(c, 1n+p)),
      B.Q.pos_mul_pos(B.Q.four(), c, q_pos_four(), hc), three_add_deg_pos(c, hc, 1n+p))

def add_gap_nonneg(+c: B.Q, +hc: B.Q.pos(c), +k: Nat) -> B.Q.nonneg(add_gap(c, k)): B.Q.le_of_lt(B.Q.zero(), add_gap(c, k), add_gap_pos(c, hc, k))

def add_gap_noninc(+c: B.Q, +hc: B.Q.pos(c), +k: Nat) -> B.Q.le(add_gap(c, 1n+k), add_gap(c, k)):
  match k:
    case 0n:
      +d1 = add_degree(c, 1n)
      +t1 = B.Q.mul(B.Q.three(), d1)
      +hd1 = B.Q.add_congr(B.Q.three(), B.Q.three(), B.Q.mul(B.Q.one(), c), c, B.Q.eq_refl(B.Q.three()), B.Q.mul_one_l(c))
      B.Q.le_of_lt(add_inter_gap(c, 0n), q_four_thirds(),
        q_lt_by_scale(t1, add_inter_gap(c, 0n), q_four_thirds(), B.Q.mul(B.Q.four(), c), B.Q.mul(d1, B.Q.four()), q_twelve(),
          three_add_deg_pos(c, hc, 1n), q_mul_div_cancel(B.Q.mul(B.Q.four(), c), t1, three_add_deg_pos(c, hc, 1n)), q_mul_three_four_thirds(d1),
          R.Ring.q_eq_ideal({Con{c, Con{d1, Nil{}}} : R.QEnv()},
            R.QSub{R.QMul{R.QV{1}, R.QC{B.Q.four()}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}, R.QC{q_twelve()},
            Con{R.EqHyp{R.QC{B.Q.four()}, R.QV{1}, R.QAdd{R.QC{B.Q.three()}, R.QV{0}}, hd1}, Nil{}}, {==}),
          B.Q.lt_of_dec(B.Q.zero(), q_twelve(), {==})))
    case 1n+p:
      +d1 = add_degree(c, 1n+p)
      +d2 = add_degree(c, 2n+p)
      +t1 = B.Q.mul(B.Q.three(), d1)
      +t2 = B.Q.mul(B.Q.three(), d2)
      B.Q.le_of_lt(add_inter_gap(c, 1n+p), add_inter_gap(c, p),
        q_lt_by_scale(B.Q.mul(t1, t2), add_inter_gap(c, 1n+p), add_inter_gap(c, p),
          B.Q.mul(t1, B.Q.mul(B.Q.four(), c)), B.Q.mul(t2, B.Q.mul(B.Q.four(), c)), B.Q.mul(q_twelve(), B.Q.mul(c, c)),
          B.Q.pos_mul_pos(t1, t2, three_add_deg_pos(c, hc, 1n+p), three_add_deg_pos(c, hc, 2n+p)),
          q_mul_scale_div_cancel(t1, B.Q.mul(B.Q.four(), c), t2, three_add_deg_pos(c, hc, 2n+p)),
          q_mul_scale_r_div_cancel(t2, B.Q.mul(B.Q.four(), c), t1, three_add_deg_pos(c, hc, 1n+p)),
          R.Ring.q_eq_ideal({Con{c, Con{d1, Con{d2, Nil{}}}} : R.QEnv()},
            R.QSub{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}},
                   R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}},
            R.QMul{R.QC{q_twelve()}, R.QMul{R.QV{0}, R.QV{0}}},
            Con{R.EqHyp{R.QMul{R.QC{q_twelve()}, R.QV{0}}, R.QV{2}, R.QAdd{R.QV{1}, R.QV{0}}, add_degree_step(c, 1n+p)}, Nil{}}, {==}),
          B.Q.pos_mul_pos(q_twelve(), B.Q.mul(c, c), B.Q.lt_of_dec(B.Q.zero(), q_twelve(), {==}), B.Q.pos_mul_pos(c, c, hc, hc))))

def k4_additive_tower(+c: B.Q, +hc: B.Q.pos(c)) -> Sc.ScaleTower:
  Sc.ScaleTower{+k => add_gap(c, k), +k => add_gap_nonneg(c, hc, k), +k => add_gap_noninc(c, hc, k)}

def k4_additive_tower_has_all_finite_gaps(+c: B.Q, +hc: B.Q.pos(c)) -> Sc.HasAllFiniteGaps(k4_additive_tower(c, hc)):
  +k => add_gap_pos(c, hc, k)

# Constructive Archimedean collapse: for ANY `g = num/den > 0`, `k = pos_to_nat_pred(2*den)` gives `mu_k^add < g`!
def q_den_mul_posq(+num: B.Pos, +den: B.Pos) -> B.Q.eq(B.Q.mul(B.Q.of_pos(den), B.Q.of_posq(B.PosQ{num, den})), B.Q.of_pos(num)):
  B.Q.eq_trans(B.Q.mul(B.Q.of_pos(den), B.Q.of_posq(B.PosQ{num, den})),
    B.Q.mul(B.Q.of_pos(den), B.Q.of_posq(B.PosQ.div(B.PosQ.of_pos(num), B.PosQ.of_pos(den)))), B.Q.of_pos(num),
    B.Q.mul_congr_r(B.Q.of_pos(den), B.Q.of_posq(B.PosQ{num, den}), B.Q.of_posq(B.PosQ{B.Pos.mul(num, B.P1{}), den}),
      B.PosQ.q_eq_of_eq(B.PosQ{num, den}, B.PosQ{B.Pos.mul(num, B.P1{}), den},
        Equal.cong(B.Pos, B.Pos, t => B.Pos.mul(t, den), num, B.Pos.mul(num, B.P1{}), Equal.sym(B.Pos, B.Pos.mul(num, B.P1{}), num, B.Pos.mul_one_r(num))))),
    B.PosQ.q_div_cancel(B.PosQ.of_pos(den), B.PosQ.of_pos(num)))

def add_inter_gap_archimedean(+c: B.Q, +hc: B.Q.pos(c), +g: B.PosQ) ->
  B.PEx<&2, &2, Nat, k => B.Q.lt(add_inter_gap(c, k), B.Q.of_posq(g))>:
  match g:
    case B.PosQ{+num, +den}:
      +k = Sc.pos_to_nat_pred(B.P0{den})
      +q_k1 = N.q_of_nat(1n+k)
      +q_num = B.Q.of_pos(num)
      +q_den = B.Q.of_pos(den)
      +t3 = B.Q.mul(B.Q.three(), add_degree(c, 1n+k))
      +qg = B.Q.of_posq(B.PosQ{num, den})
      +hq_k1 = B.Q.eq_trans(q_k1, B.Q.of_pos(B.P0{den}), B.Q.mul(B.Q.two(), q_den),
        N.q_of_pos_congr(B.Pos.of_nat_succ(k), B.P0{den}, Sc.pos_of_nat_succ_pred(B.P0{den})),
        B.PosQ.q_mul(B.PosQ.two(), B.PosQ.of_pos(den)))
      +hR = B.Q.eq_trans(B.Q.mul(B.Q.mul(q_den, t3), qg), B.Q.mul(t3, B.Q.mul(q_den, qg)), B.Q.mul(t3, q_num),
        q_mul_swap_l(q_den, t3, qg), B.Q.mul_congr_r(t3, B.Q.mul(q_den, qg), q_num, q_den_mul_posq(num, den)))
      +hdc = B.Q.pos_mul_pos(q_den, c, B.PosQ.q_pos(B.PosQ.of_pos(den)), hc)
      +t_mid = B.Q.mul(q_six(), B.Q.mul(B.Q.sub(q_num, B.Q.one()), B.Q.mul(q_den, c)))
      +t_end = B.Q.mul(B.Q.two(), B.Q.mul(q_den, c))
      +hpos = B.Q.pos_add_pos(B.Q.mul(q_nine(), q_num), B.Q.add(t_mid, t_end),
        B.Q.pos_mul_pos(q_nine(), q_num, B.Q.lt_of_dec(B.Q.zero(), q_nine(), {==}), B.PosQ.q_pos(B.PosQ.of_pos(num))),
        B.Q.nonneg_add_pos(t_mid, t_end,
          B.Q.mul_nonneg(q_six(), B.Q.mul(B.Q.sub(q_num, B.Q.one()), B.Q.mul(q_den, c)), B.Q.le_of_dec(B.Q.zero(), q_six(), {==}),
            B.Q.mul_nonneg(B.Q.sub(q_num, B.Q.one()), B.Q.mul(q_den, c),
              B.Q.nonneg_sub_of_le(B.Q.one(), q_num, q_of_pos_ge_one(num)), B.Q.le_of_lt(B.Q.zero(), B.Q.mul(q_den, c), hdc))),
          B.Q.pos_mul_pos(B.Q.two(), B.Q.mul(q_den, c), B.Q.pos_two(), hdc)))
      B.ExIntro{k,
        q_lt_by_scale(B.Q.mul(q_den, t3), add_inter_gap(c, k), qg, B.Q.mul(q_den, B.Q.mul(B.Q.four(), c)), B.Q.mul(t3, q_num),
          B.Q.add(B.Q.mul(q_nine(), q_num), B.Q.add(t_mid, t_end)),
          B.Q.pos_mul_pos(q_den, t3, B.PosQ.q_pos(B.PosQ.of_pos(den)), three_add_deg_pos(c, hc, 1n+k)),
          q_mul_scale_div_cancel(q_den, B.Q.mul(B.Q.four(), c), t3, three_add_deg_pos(c, hc, 1n+k)), hR,
          R.Ring.q_eq_ideal({Con{c, Con{q_num, Con{q_den, Con{q_k1, Nil{}}}}} : R.QEnv()},
            R.QSub{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QV{0}}}}, R.QV{1}},
                   R.QMul{R.QV{2}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}},
            R.QAdd{R.QMul{R.QC{q_nine()}, R.QV{1}},
              R.QAdd{R.QMul{R.QC{q_six()}, R.QMul{R.QSub{R.QV{1}, R.QC{B.Q.one()}}, R.QMul{R.QV{2}, R.QV{0}}}},
                     R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{0}}}}},
            Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QV{3}, R.QMul{R.QC{B.Q.two()}, R.QV{2}}, hq_k1}, Nil{}}, {==}),
          hpos)}

def k4_additive_tower_no_continuum_gap.refute(+c: B.Q, +hc: B.Q.pos(c), +g: B.PosQ,
  hBound: @k: Nat -> B.Q.le(B.Q.of_posq(g), add_gap(c, k)),
  wit: B.PEx<&2, &2, Nat, k => B.Q.lt(add_inter_gap(c, k), B.Q.of_posq(g))>) -> Empty:
  match wit:
    case B.ExIntro{+k, hlt}: B.Q.lt_not_le(add_inter_gap(c, k), B.Q.of_posq(g), hlt, hBound(1n+k))

def k4_additive_tower_no_continuum_gap.go(+c: B.Q, +hc: B.Q.pos(c), h: Sc.HasUniformContinuumGap(k4_additive_tower(c, hc))) -> Empty:
  match h:
    case B.ExIntro{+g, hBound}: k4_additive_tower_no_continuum_gap.refute(c, hc, g, hBound, add_inter_gap_archimedean(c, hc, g))

# CONSTRUCTIVE BARRIER 3 CONTRAST: Additive hierarchical coupling has NO uniform continuum gap!
def k4_additive_tower_no_continuum_gap(+c: B.Q, +hc: B.Q.pos(c)) -> B.Not(Sc.HasUniformContinuumGap(k4_additive_tower(c, hc))):
  h => k4_additive_tower_no_continuum_gap.go(c, hc, h)

# Combined RG Escape vs Additive Collapse Theorem for any positive coupling `p > 0`.
def rg_vs_additive_contrast(+p: B.Q, +hp: B.Q.pos(p)) ->
  B.PAnd<&0, &0, Sc.HasUniformContinuumGap(k4_rg_tower(p, hp)),
    B.PAnd<&0, &0, Sc.HasAllFiniteGaps(k4_additive_tower(p, hp)), B.Not(Sc.HasUniformContinuumGap(k4_additive_tower(p, hp)))>>:
  B.AndIntro{k4_rg_has_uniform_gap(p, hp), B.AndIntro{k4_additive_tower_has_all_finite_gaps(p, hp), k4_additive_tower_no_continuum_gap(p, hp)}}
