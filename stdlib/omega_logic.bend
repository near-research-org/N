import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R
import ../kernel/primes.bend as P
import ../kernel/equidynamics.bend as EC
import ./entropy.bend as E
import ./spin_exchange.bend as SE
import ./compass.bend as K

# ============================================================================
# Theory of N (`ToN`) - Lifted Categorical Constructive ω-Logic (`CatH_ω`)
# (`stdlib/omega_logic.bend`)
#
# Built on `kernel/{rationals,polynomials,primes,equidynamics}.bend` and
# `stdlib/{entropy,spin_exchange,compass}.bend` in 100% pure Bend 2:
# ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`, mandatory
# termination.
#
# Lifts quantitative shell contraction onto ANY `EquiCat` (potential &
# erasure collapse), 4D Hurwitz Spin (`B.HQ.eq` across all 4 coordinates),
# the canonical cycling `(T3, T5, T7)` Euler tower, and multi-place Adelic
# Wallets (`AllPlacesHeatDeath` across every place constructively).
# ============================================================================

# Local rational constants for the canonical cycling `(T3, T5, T7)` squared rates
def qNinth() -> B.Q: B.Q{B.Z.one(), B.Pos.of_nat_succ(8n)}
def qTwoTwoFifth() -> B.Q: B.Q{B.Z.one(), B.Pos.mul(B.Pos.of_nat_succ(14n), B.Pos.of_nat_succ(14n))}
def qNineFortyNinth() -> B.Q: B.Q{B.Z.of_pos(B.Pos.of_nat_succ(8n)), B.Pos.mul(B.Pos.seven(), B.Pos.seven())}

# ----------------------------------------------------------------------------
# Lifted Categorical Constructive ω-Logic (`CatH_ω`) & Shell Collapse
# ----------------------------------------------------------------------------

# THEOREM 5.1 (ARBITRARY `EquiCat` POTENTIAL ω-SHELL COLLAPSE):
# On ANY EquiCat `C`, if two morphisms `f, g : A -> B` have potential discrepancy
# `(phi(f(s)) - phi(g(s)))^2 <= shell_prod(rates, k)` across every shell `k`
# (for any variable contraction tower `0 <= rates(i) <= 1/2`), then
# `phi(f(s)) == phi(g(s))` CONSTRUCTIVELY with ZERO axioms!
def cat_omega_potential_collapse(~C: EC.EquiCat, ~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +A: EC.EquiCat.Obj(C), +B_obj: EC.EquiCat.Obj(C),
  +f: EC.EquiCat.Hom(C, A, B_obj), +g: EC.EquiCat.Hom(C, A, B_obj), +s: EC.EquiCat.State(C, A),
  hBound: @k: Nat -> B.Q.le(
    B.Q.sq(B.Q.sub(EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, f, s)),
                   EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, g, s)))),
    K.shell_prod(~rates, k))) ->
  B.Q.eq(EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, f, s)),
         EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, g, s))):
  +pf = EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, f, s))
  +pg = EC.EquiCat.phi(C, B_obj, EC.EquiCat.apply(C, A, B_obj, g, s))
  +h0 = K.variable_shell_deduces_zero(~rates, ~hr0, ~hr_half, B.Q.sub(pf, pg), hBound)
  R.Ring.q_eq_ideal({Con{pf, Con{pg, Nil{}}} : R.QEnv()}, R.QV{0}, R.QV{1},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, h0}, Nil{}}, {==})

# THEOREM 5.2 (ARBITRARY `EquiCat` ERASURE ω-SHELL COLLAPSE):
# If a morphism `f : A -> B` has `catErased(f; s)^2 <= shell_prod(rates, k)` across all shells `k`,
# then `catErased(f; s) == 0` constructively!
def cat_omega_erasure_collapse(~C: EC.EquiCat, ~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +A: EC.EquiCat.Obj(C), +B_obj: EC.EquiCat.Obj(C),
  +f: EC.EquiCat.Hom(C, A, B_obj), +s: EC.EquiCat.State(C, A),
  hBound: @k: Nat -> B.Q.le(B.Q.sq(EC.catErased(~C, A, B_obj, f, s)), K.shell_prod(~rates, k))) ->
  B.Q.eq(EC.catErased(~C, A, B_obj, f, s), B.Q.zero()):
  K.variable_shell_deduces_zero(~rates, ~hr0, ~hr_half, EC.catErased(~C, A, B_obj, f, s), hBound)

# Helper: if `x^2 + y^2 == 0` in `B.Q`, then `x == 0` AND `y == 0`!
def q_sq_eq_zero_imp_zero.go(+x: B.Q, +hx: B.Q.eq(B.Q.sq(x), B.Q.zero()),
  t: B.POr<&2, &2, B.Q.lt(x, B.Q.zero()), B.POr<&2, &2, B.Q.eq(x, B.Q.zero()), B.Q.lt(B.Q.zero(), x)>>) ->
  B.Q.eq(x, B.Q.zero()):
  match t:
    case B.OrL{hNeg}:
      +hPosNeg = B.Q.pos_of_neg_lt(x, hNeg)
      +hPosSq = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(B.Q.neg(x)), B.Q.sq(x),
        B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(x, x), B.Q.pos_sq(B.Q.neg(x), hPosNeg))
      B.Empty.elim(B.Q.eq(x, B.Q.zero()), B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), hPosSq, B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hx)))
    case B.OrR{B.OrL{hZero}}: hZero
    case B.OrR{B.OrR{hPos}}:
      B.Empty.elim(B.Q.eq(x, B.Q.zero()), B.Q.lt_not_le(B.Q.zero(), B.Q.sq(x), B.Q.pos_sq(x, hPos), B.Q.le_of_eq(B.Q.sq(x), B.Q.zero(), hx)))

def q_sq_eq_zero_imp_zero(+x: B.Q, +hx: B.Q.eq(B.Q.sq(x), B.Q.zero())) -> B.Q.eq(x, B.Q.zero()):
  q_sq_eq_zero_imp_zero.go(x, hx, B.Q.tri(x, B.Q.zero()))

def hq_norm_sq_zero_imp_eq(+v1: B.HQ, +v2: B.HQ, +hz: B.Q.eq(B.HQ.norm_sq(B.HQ.sub(v1, v2)), B.Q.zero())) -> B.HQ.eq(v1, v2):
  match v1 v2 hz:
    case B.HQ{+w1, +x1, +y1, +z1} B.HQ{+w2, +x2, +y2, +z2} +hz:
      +dw = B.Q.sub(w1, w2)
      +dx = B.Q.sub(x1, x2)
      +dy = B.Q.sub(y1, y2)
      +dz = B.Q.sub(z1, z2)
      +hwx_nn = B.Q.add_nonneg(B.Q.sq(dw), B.Q.sq(dx), B.Q.sq_nonneg(dw), B.Q.sq_nonneg(dx))
      +hyz_nn = B.Q.add_nonneg(B.Q.sq(dy), B.Q.sq(dz), B.Q.sq_nonneg(dy), B.Q.sq_nonneg(dz))
      +hwx0 = B.Q.add_nonneg_eq_zero_left(B.Q.add(B.Q.sq(dw), B.Q.sq(dx)), B.Q.add(B.Q.sq(dy), B.Q.sq(dz)), hwx_nn, hyz_nn, hz)
      +hyz0 = B.Q.add_nonneg_eq_zero_right(B.Q.add(B.Q.sq(dw), B.Q.sq(dx)), B.Q.add(B.Q.sq(dy), B.Q.sq(dz)), hwx_nn, hyz_nn, hz)
      +hdw2 = B.Q.add_nonneg_eq_zero_left(B.Q.sq(dw), B.Q.sq(dx), B.Q.sq_nonneg(dw), B.Q.sq_nonneg(dx), hwx0)
      +hdx2 = B.Q.add_nonneg_eq_zero_right(B.Q.sq(dw), B.Q.sq(dx), B.Q.sq_nonneg(dw), B.Q.sq_nonneg(dx), hwx0)
      +hdy2 = B.Q.add_nonneg_eq_zero_left(B.Q.sq(dy), B.Q.sq(dz), B.Q.sq_nonneg(dy), B.Q.sq_nonneg(dz), hyz0)
      +hdz2 = B.Q.add_nonneg_eq_zero_right(B.Q.sq(dy), B.Q.sq(dz), B.Q.sq_nonneg(dy), B.Q.sq_nonneg(dz), hyz0)
      +hw = R.Ring.q_eq_ideal({Con{w1, Con{w2, Nil{}}} : R.QEnv()}, R.QV{0}, R.QV{1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, q_sq_eq_zero_imp_zero(dw, hdw2)}, Nil{}}, {==})
      +hx = R.Ring.q_eq_ideal({Con{x1, Con{x2, Nil{}}} : R.QEnv()}, R.QV{0}, R.QV{1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, q_sq_eq_zero_imp_zero(dx, hdx2)}, Nil{}}, {==})
      +hy = R.Ring.q_eq_ideal({Con{y1, Con{y2, Nil{}}} : R.QEnv()}, R.QV{0}, R.QV{1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, q_sq_eq_zero_imp_zero(dy, hdy2)}, Nil{}}, {==})
      +hzq = R.Ring.q_eq_ideal({Con{z1, Con{z2, Nil{}}} : R.QEnv()}, R.QV{0}, R.QV{1},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QC{B.Q.zero()}, q_sq_eq_zero_imp_zero(dz, hdz2)}, Nil{}}, {==})
      B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hzq}}}

def compass_omega_bloch_collapse.refute(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +d: B.Q,
  hBound: @k: Nat -> B.Q.le(d, K.shell_prod(~rates, k)),
  wit: B.PEx<&2, &2, Nat, k => B.Q.lt(K.Q.pow(B.Q.half(), k), d)>) -> Empty:
  match wit:
    case B.ExIntro{+k, hlt}:
      B.Q.lt_not_le(K.Q.pow(B.Q.half(), k), d, hlt,
        B.Q.le_trans(d, K.shell_prod(~rates, k), K.Q.pow(B.Q.half(), k),
          hBound(k), K.shell_prod_le_half_pow(~rates, ~hr0, ~hr_half, k)))

def compass_omega_bloch_collapse.go(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +v1: B.HQ, +v2: B.HQ,
  hBound: @k: Nat -> B.Q.le(B.HQ.norm_sq(B.HQ.sub(v1, v2)), K.shell_prod(~rates, k)),
  t: B.POr<&2, &2, B.Q.lt(B.HQ.norm_sq(B.HQ.sub(v1, v2)), B.Q.zero()),
       B.POr<&2, &2, B.Q.eq(B.HQ.norm_sq(B.HQ.sub(v1, v2)), B.Q.zero()),
                     B.Q.lt(B.Q.zero(), B.HQ.norm_sq(B.HQ.sub(v1, v2)))>>) -> B.HQ.eq(v1, v2):
  match t:
    case B.OrL{hNeg}:
      B.Empty.elim(B.HQ.eq(v1, v2),
        B.Q.lt_not_le(B.HQ.norm_sq(B.HQ.sub(v1, v2)), B.Q.zero(), hNeg, P.hNormSq_nonneg(B.HQ.sub(v1, v2))))
    case B.OrR{B.OrL{hZero}}:
      hq_norm_sq_zero_imp_eq(v1, v2, hZero)
    case B.OrR{B.OrR{hPos}}:
      B.Empty.elim(B.HQ.eq(v1, v2),
        compass_omega_bloch_collapse.refute(~rates, ~hr0, ~hr_half, B.HQ.norm_sq(B.HQ.sub(v1, v2)), hBound,
          K.Q.contraction_shell_witness(B.Q.half(), B.Q.nonneg_half(), B.Q.le_refl(B.Q.half()),
            B.HQ.norm_sq(B.HQ.sub(v1, v2)), hPos)))

# THEOREM 5.3 (4D HURWITZ SPIN ω-SHELL COLLAPSE):
# If `||v1 - v2||^2 <= shell_prod(rates, k)` across all shells `k` (with `0 <= rates(i) <= 1/2`),
# then `B.HQ.eq(v1, v2)` across ALL FOUR COMPONENTS `(w, x, y, z)` constructively!
def compass_omega_bloch_collapse(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +v1: B.HQ, +v2: B.HQ,
  hBound: @k: Nat -> B.Q.le(B.HQ.norm_sq(B.HQ.sub(v1, v2)), K.shell_prod(~rates, k))) ->
  B.HQ.eq(v1, v2):
  compass_omega_bloch_collapse.go(~rates, ~hr0, ~hr_half, v1, v2, hBound, B.Q.tri(B.HQ.norm_sq(B.HQ.sub(v1, v2)), B.Q.zero()))

# THEOREM 5.4 (CANONICAL CYCLING 3-PRIME `(T3, T5, T7)` EULER TOWER COLLAPSE):
# Squared contraction rates `(1/9, 1/225, 9/49)` are ALL `<= 1/2`!
def t3_t5_t7_rate(i: Nat) -> B.Q:
  match i:
    case 0n: qNinth()
    case 1n: qTwoTwoFifth()
    case 2n: qNineFortyNinth()
    case 3n+k: t3_t5_t7_rate(k)

def t3_t5_t7_rate_nonneg(i: Nat) -> B.Q.nonneg(t3_t5_t7_rate(i)):
  match i:
    case 0n: B.Q.le_of_dec(B.Q.zero(), qNinth(), {==})
    case 1n: B.Q.le_of_dec(B.Q.zero(), qTwoTwoFifth(), {==})
    case 2n: B.Q.le_of_dec(B.Q.zero(), qNineFortyNinth(), {==})
    case 3n+k: t3_t5_t7_rate_nonneg(k)

def t3_t5_t7_rate_le_half(i: Nat) -> B.Q.le(t3_t5_t7_rate(i), B.Q.half()):
  match i:
    case 0n: B.Q.le_of_dec(qNinth(), B.Q.half(), {==})
    case 1n: B.Q.le_of_dec(qTwoTwoFifth(), B.Q.half(), {==})
    case 2n: B.Q.le_of_dec(qNineFortyNinth(), B.Q.half(), {==})
    case 3n+k: t3_t5_t7_rate_le_half(k)

def compass_t3_t5_t7_bloch_collapse(+v1: B.HQ, +v2: B.HQ,
  hBound: @k: Nat -> B.Q.le(B.HQ.norm_sq(B.HQ.sub(v1, v2)), K.shell_prod(~t3_t5_t7_rate, k))) ->
  B.HQ.eq(v1, v2):
  compass_omega_bloch_collapse(~t3_t5_t7_rate, ~t3_t5_t7_rate_nonneg, ~t3_t5_t7_rate_le_half, v1, v2, hBound)

# THEOREM 5.5 (MULTI-PLACE ADELIC WALLET ω-SHELL GLOBAL HEAT DEATH):
# On ANY Adelic Spin-Place Wallet `ws : List<&2, SE.PlaceSpin>`, if
# `adelicNegentropy(~L, ws)^2 <= shell_prod(rates, k)` across all shells `k`,
# then EVERY SINGLE PLACE in the wallet is forced to `r == 0` (`AllPlacesHeatDeath`)!
def adelic_omega_wallet_heat_death(~L: E.LogSystem, ~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +ws: List<&2, SE.PlaceSpin>,
  hBound: @k: Nat -> B.Q.le(B.Q.sq(SE.adelicNegentropy(~L, ws)), K.shell_prod(~rates, k))) ->
  SE.AllPlacesHeatDeath(ws):
  SE.adelic_wallet_zero_forces_global_heat_death(~L, ws,
    K.variable_shell_deduces_zero(~rates, ~hr0, ~hr_half, SE.adelicNegentropy(~L, ws), hBound))

# THEOREM 5.6 (LIFTED CATEGORICAL `H_ω` OVER ARBITRARY `EquiCat` SHELL TOWERS):
# Any universal categorical invariant over an infinite tower of morphisms
# `tower : Nat -> Hom(A, A)` (checked via decidable observable `obs`) is
# constructively derivable in `H_ω` with full soundness & consistency!
def CatPi1(~C: EC.EquiCat, ~A: EC.EquiCat.Obj(C), ~tower: Nat -> EC.EquiCat.Hom(C, A, A),
  ~obs: EC.EquiCat.Hom(C, A, A) -> Bool) -> K.ShellFormula(1n):
  K.Pi1(k => obs(tower(k)))

def cat_h_omega_pi1_complete(~C: EC.EquiCat, ~A: EC.EquiCat.Obj(C), ~tower: Nat -> EC.EquiCat.Hom(C, A, A),
  ~obs: EC.EquiCat.Hom(C, A, A) -> Bool,
  hAll: @k: Nat -> {obs(tower(k)) == True{} : Bool}) ->
  K.Derives(1n, CatPi1(~C, ~A, ~tower, ~obs)):
  K.h_omega_pi1_positive_complete(~(k => obs(tower(k))), hAll)

def cat_h_omega_sound(~C: EC.EquiCat, ~A: EC.EquiCat.Obj(C), ~tower: Nat -> EC.EquiCat.Hom(C, A, A),
  ~obs: EC.EquiCat.Hom(C, A, A) -> Bool,
  d: K.Derives(1n, CatPi1(~C, ~A, ~tower, ~obs))) ->
  K.Holds(1n, CatPi1(~C, ~A, ~tower, ~obs)):
  K.h_omega_sound(1n, CatPi1(~C, ~A, ~tower, ~obs), d)
