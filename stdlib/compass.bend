import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R
import ../kernel/primes.bend as P
import ../kernel/equidynamics.bend as EC
import ../kernel/naturals.bend as N
import ../kernel/shells.bend as S
import ../kernel/omega_completeness.bend as OC
import ./gauge.bend as G

# ============================================================================
# Theory of N (`ToN`) — Stdlib Pillar: Anti-Periodic Compass of Time,
# Deduced Hurwitz Primes, Constructive ω-Logic & Proof-Economy Engine
# (`stdlib/compass.bend`)
#
# Built on `kernel/{rationals,polynomials,primes,equidynamics,naturals,
# shells,omega_completeness}.bend` and `stdlib/gauge.bend` in 100% pure
# Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO `@unsafe`,
# mandatory termination.
#
# Consolidates the verified zero-axiom upgrades from `omega/Main.bend`,
# `omega/Play.bend`, and `omega/KernelNext.bend`:
#   1. Anti-Periodic Compass Dimension Filter (`real_comm_zero`,
#      `complex_comm_zero`, `complex_conjugation_trivial`,
#      `quat_comm_ij_ne_zero`, `quat_norm_mul`) & Euclidean Hole Theorem
#      (`lipschitz_fails_euclidean_at_half`, `hurwitz_heals_the_half_hole`).
#   2. Anti-Boredom Prime-Birth Forcing & 4D Hurwitz Prime Deduction
#      (`anti_boredom_forces_new_prime`, `hurwitz_breaker`,
#      `hurwitz_breaker_non_abelian`, `hurwitz_anti_boredom_forces_new_prime`).
#   3. 3rd Canonical LPS Hurwitz Prime Shell `T7` (`gamma1..gamma8`,
#      `hecke7_contracts_pure_spin`, `hecke7_preserves_scalar`,
#      `hurwitz_shell_path_independent`, `hecke3_hecke7_commute`,
#      `hecke5_hecke7_commute`).
#   4. Stratified Arithmetical Constructive ω-Logic `H_ω` (`ShellFormula`,
#      `Holds`, `Derives`, `h_omega_sound`, `h_omega_consistent`,
#      `h_omega_atom_complete`, `h_omega_pi1_positive_complete`) & Exact
#      Constructive Deducibility Wall (LPO & Markov equivalences).
#   5. Quantitative, Variable-Prime Euler Product & Massless Harmonic Escape
#      (`quantitative_shell_deduces_zero`, `hurwitz_t3_t5_shell_deduces_zero`,
#      `variable_shell_deduces_zero`, `harmonic_shell_deduces_zero`,
#      `gap_refutes_dyadic_at_2m_plus_1`, `harmonic_cannot_refute_before_4powm`).
#   6. Exact `Π^0_2` Anti-Boredom Hierarchy (`EventuallyPeriodic`, `Halts`,
#      `AntiBored`, `halts_is_period_one_boredom`,
#      `anti_bored_refutes_periodic`, `anti_bored_implies_non_halting`).
#   7. Countermodels to Old `EquiCat` (`deadRockCat`, `cyclicLoopCat`,
#      `cyclicLoop_flip_is_iso`) & `ProofEconomy` Category-Formation Laws
#      (`p_eq_np_kills_category_dividend`,
#      `strong_pnp_forces_category_formation`,
#      `bureaucracy_forces_functor_hierarchy`).
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Constructive `Nat` Arithmetic & Divisibility Helpers
# ----------------------------------------------------------------------------

def Divides(d: Nat, m: Nat) -> Data:
  B.PEx<&2, &2, Nat, q => {Nat.mul(q, d) == m : Nat}>

def Nat.add_zero_r(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Nat.add_zero_r(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def Nat.add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Nat.add_succ_r(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def Nat.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, Nat.add_zero_r(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), Nat.add_succ_r(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %Nat.add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def Nat.add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Nat.add_assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def Nat.mul_zero_r(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Nat.mul_zero_r(p)

def Nat.mul_succ_r(+a: Nat, +b: Nat) -> {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), Nat.mul_succ_r(p, b)) : {1n+Nat.add(b, _) == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      %Nat.add_assoc(b, p, Nat.mul(p, b)) : {1n+_ == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      %Equal.sym(Nat, Nat.add(b, p), Nat.add(p, b), Nat.add_comm(b, p)) : {1n+Nat.add(_, Nat.mul(p, b)) == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(p, b), Nat.mul(p, b)), Nat.add(p, Nat.add(b, Nat.mul(p, b))), Nat.add_assoc(p, b, Nat.mul(p, b))) : {1n+_ == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      {==}

def Nat.mul_comm(+a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, Nat.mul_zero_r(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), Nat.mul_succ_r(b, p)) : {Nat.add(b, Nat.mul(p, b)) == _ : Nat}
      %Nat.mul_comm(p, b) : {Nat.add(b, Nat.mul(p, b)) == Nat.add(b, _) : Nat}
      {==}

def Nat.mul_add_l(+a: Nat, +b: Nat, +c: Nat) -> {Nat.mul(Nat.add(a, b), c) == Nat.add(Nat.mul(a, c), Nat.mul(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), Nat.mul_add_l(p, b, c)) : {Nat.add(c, _) == Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)) : Nat}
      %Nat.add_assoc(c, Nat.mul(p, c), Nat.mul(b, c)) : {_ == Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)) : Nat}
      {==}

def Nat.mul_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.mul(Nat.mul(a, b), c) == Nat.mul(a, Nat.mul(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(Nat.add(b, Nat.mul(p, b)), c), Nat.add(Nat.mul(b, c), Nat.mul(Nat.mul(p, b), c)), Nat.mul_add_l(b, Nat.mul(p, b), c)) : {_ == Nat.add(Nat.mul(b, c), Nat.mul(p, Nat.mul(b, c))) : Nat}
      %Nat.mul_assoc(p, b, c) : {Nat.add(Nat.mul(b, c), Nat.mul(Nat.mul(p, b), c)) == Nat.add(Nat.mul(b, c), _) : Nat}
      {==}

def Nat.is_zero_type(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+_:
      Empty

def Nat.zero_ne_succ(-p: Nat, h: {0n == 1n+p : Nat}) -> Empty:
  %h : Nat.is_zero_type(_)
  Unit{}

def Nat.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def Nat.succ_inj(-a: Nat, -b: Nat, h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, Nat.pred, 1n+a, 1n+b, h)

def Nat.add_cancel_l(c: Nat, -a: Nat, -b: Nat, h: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c h:
    case 0n h:
      h
    case 1n+p h:
      Nat.add_cancel_l(p, a, b, Nat.succ_inj(Nat.add(p, a), Nat.add(p, b), h))

def Nat.le(a: Nat, b: Nat) -> Data:
  B.PEx<&2, &2, Nat, k => {Nat.add(a, k) == b : Nat}>

def Nat.lt(a: Nat, b: Nat) -> Data:
  Nat.le(1n+a, b)

def Nat.le_refl(+a: Nat) -> Nat.le(a, a):
  B.ExIntro{0n, Nat.add_zero_r(a)}

def Nat.le_trans(+a: Nat, +b: Nat, +c: Nat, h1: Nat.le(a, b), h2: Nat.le(b, c)) -> Nat.le(a, c):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      e_a = Equal.sym(Nat, Nat.add(Nat.add(a, k1), k2), Nat.add(a, Nat.add(k1, k2)), Nat.add_assoc(a, k1, k2))
      e_b = Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(a, k1), b, e1)
      B.ExIntro{Nat.add(k1, k2), Equal.trans(Nat, Nat.add(a, Nat.add(k1, k2)), Nat.add(Nat.add(a, k1), k2), c, e_a, Equal.trans(Nat, Nat.add(Nat.add(a, k1), k2), Nat.add(b, k2), c, e_b, e2))}

def Nat.le_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: Nat.le(a, b), h2: Nat.le(c, d)) -> Nat.le(Nat.add(a, c), Nat.add(b, d)):
  match h1 h2:
    case B.ExIntro{+k1, e1} B.ExIntro{+k2, e2}:
      s1 = Nat.add_assoc(a, c, Nat.add(k1, k2))
      s2a = Equal.sym(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(c, Nat.add(k1, k2)), Nat.add_assoc(c, k1, k2))
      s2b = Equal.cong(Nat, Nat, t => Nat.add(t, k2), Nat.add(c, k1), Nat.add(k1, c), Nat.add_comm(c, k1))
      s2c = Nat.add_assoc(k1, c, k2)
      s2 = Equal.cong(Nat, Nat, t => Nat.add(a, t), Nat.add(c, Nat.add(k1, k2)), Nat.add(k1, Nat.add(c, k2)),
        Equal.trans(Nat, Nat.add(c, Nat.add(k1, k2)), Nat.add(Nat.add(c, k1), k2), Nat.add(k1, Nat.add(c, k2)), s2a,
          Equal.trans(Nat, Nat.add(Nat.add(c, k1), k2), Nat.add(Nat.add(k1, c), k2), Nat.add(k1, Nat.add(c, k2)), s2b, s2c)))
      s3 = Equal.sym(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(a, Nat.add(k1, Nat.add(c, k2))), Nat.add_assoc(a, k1, Nat.add(c, k2)))
      s4 = Equal.trans(Nat, Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, Nat.add(c, k2)), Nat.add(b, d),
        Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(c, k2)), Nat.add(a, k1), b, e1),
        Equal.cong(Nat, Nat, t => Nat.add(b, t), Nat.add(c, k2), d, e2))
      B.ExIntro{Nat.add(k1, k2), Equal.trans(Nat, Nat.add(Nat.add(a, c), Nat.add(k1, k2)), Nat.add(a, Nat.add(c, Nat.add(k1, k2))), Nat.add(b, d), s1,
        Equal.trans(Nat, Nat.add(a, Nat.add(c, Nat.add(k1, k2))), Nat.add(a, Nat.add(k1, Nat.add(c, k2))), Nat.add(b, d), s2,
          Equal.trans(Nat, Nat.add(a, Nat.add(k1, Nat.add(c, k2))), Nat.add(Nat.add(a, k1), Nat.add(c, k2)), Nat.add(b, d), s3, s4)))}

def Nat.lt_not_le.go(+a: Nat, h: Nat.le(1n+a, a)) -> Empty:
  match h:
    case B.ExIntro{+k, eq}:
      e1 = Equal.trans(Nat, Nat.add(a, 1n+k), 1n+Nat.add(a, k), Nat.add(a, 0n),
        Nat.add_succ_r(a, k), Equal.trans(Nat, 1n+Nat.add(a, k), a, Nat.add(a, 0n), eq, Equal.sym(Nat, Nat.add(a, 0n), a, Nat.add_zero_r(a))))
      Nat.zero_ne_succ(k, Equal.sym(Nat, 1n+k, 0n, Nat.add_cancel_l(a, 1n+k, 0n, e1)))

def Nat.lt_not_le(+a: Nat, +b: Nat, hlt: Nat.lt(a, b), hle: Nat.le(b, a)) -> Empty:
  Nat.lt_not_le.go(a, Nat.le_trans(1n+a, b, a, hlt, hle))

def Nat.pow4(m: Nat) -> Nat:
  match m:
    case 0n:
      1n
    case 1n+r:
      Nat.mul(4n, Nat.pow4(r))

def Nat.le_mul4(+a: Nat, +b: Nat, h: Nat.le(a, b)) -> Nat.le(Nat.mul(4n, a), Nat.mul(4n, b)):
  match h:
    case B.ExIntro{+k, eq}:
      e1 = Equal.trans(Nat, Nat.add(Nat.mul(4n, a), Nat.mul(4n, k)), Nat.add(Nat.mul(a, 4n), Nat.mul(k, 4n)), Nat.mul(Nat.add(a, k), 4n),
        Equal.trans(Nat, Nat.add(Nat.mul(4n, a), Nat.mul(4n, k)), Nat.add(Nat.mul(a, 4n), Nat.mul(4n, k)), Nat.add(Nat.mul(a, 4n), Nat.mul(k, 4n)),
          Equal.cong(Nat, Nat, t => Nat.add(t, Nat.mul(4n, k)), Nat.mul(4n, a), Nat.mul(a, 4n), Nat.mul_comm(4n, a)),
          Equal.cong(Nat, Nat, t => Nat.add(Nat.mul(a, 4n), t), Nat.mul(4n, k), Nat.mul(k, 4n), Nat.mul_comm(4n, k))),
        Equal.sym(Nat, Nat.mul(Nat.add(a, k), 4n), Nat.add(Nat.mul(a, 4n), Nat.mul(k, 4n)), Nat.mul_add_l(a, k, 4n)))
      e2 = Equal.trans(Nat, Nat.mul(Nat.add(a, k), 4n), Nat.mul(4n, Nat.add(a, k)), Nat.mul(4n, b),
        Nat.mul_comm(Nat.add(a, k), 4n), Equal.cong(Nat, Nat, t => Nat.mul(4n, t), Nat.add(a, k), b, eq))
      B.ExIntro{Nat.mul(4n, k), Equal.trans(Nat, Nat.add(Nat.mul(4n, a), Nat.mul(4n, k)), Nat.mul(Nat.add(a, k), 4n), Nat.mul(4n, b), e1, e2)}

# ----------------------------------------------------------------------------
# 1. Anti-Periodic Compass Dimension Filter & Euclidean Hole Theorem
# ----------------------------------------------------------------------------

# 1D (`Q`): commutator is identically 0!
def real_comm_zero(+a: B.Q, +b: B.Q) -> B.Q.eq(B.Q.sub(B.Q.mul(a, b), B.Q.mul(b, a)), B.Q.zero()):
  +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env, R.QSub{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{1}, R.QV{0}}}, R.QC{B.Q.zero()}, {==})

# 2D (`CQ` = Gaussian rationals Q[i]): multiplication, conjugate, norm_sq, commutator
def cq_mul(+z: B.CQ, +w: B.CQ) -> B.CQ:
  match z w:
    case B.CQ{+a, +b} B.CQ{+c, +d}:
      B.CQ{B.Q.sub(B.Q.mul(a, c), B.Q.mul(b, d)), B.Q.add(B.Q.mul(a, d), B.Q.mul(b, c))}

def cq_conj(+z: B.CQ) -> B.CQ:
  match z:
    case B.CQ{a, b}:
      B.CQ{a, B.Q.neg(b)}

def cq_sub(+z: B.CQ, +w: B.CQ) -> B.CQ:
  match z w:
    case B.CQ{a, b} B.CQ{c, d}:
      B.CQ{B.Q.sub(a, c), B.Q.sub(b, d)}

def cq_scale(+s: B.Q, +z: B.CQ) -> B.CQ:
  match z:
    case B.CQ{a, b}:
      B.CQ{B.Q.mul(s, a), B.Q.mul(s, b)}

def cq_norm_sq(+z: B.CQ) -> B.Q:
  match z:
    case B.CQ{+a, +b}:
      B.Q.add(B.Q.sq(a), B.Q.sq(b))

def cq_eq(+z: B.CQ, +w: B.CQ) -> Data:
  B.PAnd<&2, &2, B.Q.eq(B.CQ.re(z), B.CQ.re(w)), B.Q.eq(B.CQ.im(z), B.CQ.im(w))>

def cq_zero() -> B.CQ: B.CQ{B.Q.zero(), B.Q.zero()}

# In 2D (`CQ`), the Compass commutator `[z, w] = z*w - w*z` is IDENTICALLY ZERO!
def complex_comm_zero(+z: B.CQ, +w: B.CQ) -> cq_eq(cq_sub(cq_mul(z, w), cq_mul(w, z)), cq_zero()):
  match z w:
    case B.CQ{+a, +b} B.CQ{+c, +d}:
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +ac_bd = {R.QSub{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}} : R.QExpr}
      +ca_db = {R.QSub{R.QMul{R.QV{2}, R.QV{0}}, R.QMul{R.QV{3}, R.QV{1}}} : R.QExpr}
      +ad_bc = {R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}} : R.QExpr}
      +cb_da = {R.QAdd{R.QMul{R.QV{2}, R.QV{1}}, R.QMul{R.QV{3}, R.QV{0}}} : R.QExpr}
      hRe = R.Ring.q_eq(env, R.QSub{ac_bd, ca_db}, R.QC{B.Q.zero()}, {==})
      hIm = R.Ring.q_eq(env, R.QSub{ad_bc, cb_da}, R.QC{B.Q.zero()}, {==})
      B.AndIntro{hRe, hIm}

# In 2D (`CQ`), conjugation by ANY Gaussian prime `u` is TRIVIAL (`u * v * conj(u) == N(u) * v`):
# normalized eigenvalue λ_p == +1 -> ZERO prime-shell contraction, ZERO arrow of time!
def complex_conjugation_trivial(+u: B.CQ, +v: B.CQ) -> cq_eq(cq_mul(cq_mul(u, v), cq_conj(u)), cq_scale(cq_norm_sq(u), v)):
  match u v:
    case B.CQ{+a, +b} B.CQ{+c, +d}:
      +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
      +uv_re = {R.QSub{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}} : R.QExpr}
      +uv_im = {R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}} : R.QExpr}
      +lhs_re = {R.QSub{R.QMul{uv_re, R.QV{0}}, R.QMul{uv_im, R.QNeg{R.QV{1}}}} : R.QExpr}
      +lhs_im = {R.QAdd{R.QMul{uv_re, R.QNeg{R.QV{1}}}, R.QMul{uv_im, R.QV{0}}} : R.QExpr}
      +nu = {R.QAdd{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{1})} : R.QExpr}
      hRe = R.Ring.q_eq(env, lhs_re, R.QMul{nu, R.QV{2}}, {==})
      hIm = R.Ring.q_eq(env, lhs_im, R.QMul{nu, R.QV{3}}, {==})
      B.AndIntro{hRe, hIm}

# 4D Quaternions (`HQ`) uniquely satisfy Associativity + Multiplicative Norm + Non-Zero Curvature!
def quat_comm_ij_ne_zero.go(h: B.HQ.eq(B.HQ.comm(B.HQ.i(), B.HQ.j()), B.HQ.zero())) -> Empty:
  match h:
    case B.AndIntro{_, B.AndIntro{_, B.AndIntro{_, hk}}}:
      B.BNat.bz_ne_bp(B.P0{B.P1{}}, Equal.sym(B.BNat, B.BP{B.P0{B.P1{}}}, B.BZ{}, hk))

def quat_comm_ij_ne_zero() -> B.Not(B.HQ.eq(B.HQ.comm(B.HQ.i(), B.HQ.j()), B.HQ.zero())):
  h => quat_comm_ij_ne_zero.go(h)

def quat_norm_mul(+a: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(a, b)), B.Q.mul(B.HQ.norm_sq(a), B.HQ.norm_sq(b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      R.Ring.q_eq(P.h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.norm_sq(R.HExpr.mul(P.h_v0(), P.h_v1())),
        R.QMul{R.HExpr.norm_sq(P.h_v0()), R.HExpr.norm_sq(P.h_v1())},
        {==})

# Euclidean Hole Theorem — Why Hurwitz H instead of Lipschitz Z[i,j,k]!
def z_pos_imp_ge_one(+z: B.Z, hPos: B.Z.lt(B.Z.zero(), z)) -> B.Z.le(B.Z.one(), z):
  match z hPos:
    case B.Z{+zp, +zn} hPos:
      e_l = B.BNat.add_succ_l(B.BZ{}, zn)
      B.BNat.le_rw(
        B.BNat.succ(B.BNat.add(B.BZ{}, zn)), B.BNat.add(B.BP{B.P1{}}, zn),
        B.BNat.add(zp, B.BZ{}), B.BNat.add(zp, B.BZ{}),
        Equal.sym(B.BNat, B.BNat.add(B.BP{B.P1{}}, zn), B.BNat.succ(zn), e_l),
        {==},
        hPos)

def q_of_z_le_of_zle(+a: B.Z, +b: B.Z, h: B.Z.le(a, b)) -> B.Q.le(B.Q.of_z(a), B.Q.of_z(b)):
  match a b h:
    case B.Z{+ap, +an} B.Z{+bp, +bn} h:
      B.BNat.le_rw(
        B.BNat.add(ap, bn), B.BNat.add(B.BNat.mul(ap, B.BP{B.P1{}}), B.BNat.mul(bn, B.BP{B.P1{}})),
        B.BNat.add(bp, an), B.BNat.add(B.BNat.mul(bp, B.BP{B.P1{}}), B.BNat.mul(an, B.BP{B.P1{}})),
        Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(ap, B.BP{B.P1{}}), B.BNat.mul(bn, B.BP{B.P1{}})), B.BNat.add(ap, bn),
          B.Eq.subst(B.BNat, t => {B.BNat.add(t, B.BNat.mul(bn, B.BP{B.P1{}})) == B.BNat.add(ap, bn) : B.BNat},
            ap, B.BNat.mul(ap, B.BP{B.P1{}}), Equal.sym(B.BNat, B.BNat.mul(ap, B.BP{B.P1{}}), ap, B.BNat.mul_one_r(ap)),
            Equal.cong(B.BNat, B.BNat, u => B.BNat.add(ap, u), B.BNat.mul(bn, B.BP{B.P1{}}), bn, B.BNat.mul_one_r(bn)))),
        Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(bp, B.BP{B.P1{}}), B.BNat.mul(an, B.BP{B.P1{}})), B.BNat.add(bp, an),
          B.Eq.subst(B.BNat, t => {B.BNat.add(t, B.BNat.mul(an, B.BP{B.P1{}})) == B.BNat.add(bp, an) : B.BNat},
            bp, B.BNat.mul(bp, B.BP{B.P1{}}), Equal.sym(B.BNat, B.BNat.mul(bp, B.BP{B.P1{}}), bp, B.BNat.mul_one_r(bp)),
            Equal.cong(B.BNat, B.BNat, u => B.BNat.add(bp, u), B.BNat.mul(an, B.BP{B.P1{}}), an, B.BNat.mul_one_r(an)))),
        h)

def qQuarter() -> B.Q: B.Q{B.Z.one(), B.Pos.four()}

def sq_sub_half_ge_quarter_of_nonpos(+x: B.Q, +h: B.Q.le(x, B.Q.zero())) -> B.Q.le(qQuarter(), B.Q.sq(B.Q.sub(x, B.Q.half()))):
  +nx = B.Q.sub(B.Q.zero(), x)
  +ox = B.Q.sub(B.Q.one(), x)
  h_nx = B.Q.nonneg_sub_of_le(x, B.Q.zero(), h)
  h_ox = B.Q.nonneg_sub_of_le(x, B.Q.one(), B.Q.le_trans(x, B.Q.zero(), B.Q.one(), h, B.Q.nonneg_one()))
  h_prod = B.Q.mul_nonneg(nx, ox, h_nx, h_ox)
  +env = {Con{x, Nil{}} : R.QEnv()}
  h_eq = R.Ring.q_eq(env,
    R.QMul{R.QSub{R.QC{B.Q.zero()}, R.QV{0}}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}},
    R.QSub{R.QExpr.sq(R.QSub{R.QV{0}, R.QC{B.Q.half()}}), R.QC{qQuarter()}},
    {==})
  B.Q.le_of_nonneg_sub(qQuarter(), B.Q.sq(B.Q.sub(x, B.Q.half())),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(nx, ox), B.Q.sub(B.Q.sq(B.Q.sub(x, B.Q.half())), qQuarter()),
      B.Q.eq_refl(B.Q.zero()), h_eq, h_prod))

def sq_sub_half_ge_quarter_of_ge_one(+x: B.Q, +h: B.Q.le(B.Q.one(), x)) -> B.Q.le(qQuarter(), B.Q.sq(B.Q.sub(x, B.Q.half()))):
  h_x = B.Q.le_trans(B.Q.zero(), B.Q.one(), x, B.Q.nonneg_one(), h)
  h_xm1 = B.Q.nonneg_sub_of_le(B.Q.one(), x, h)
  h_prod = B.Q.mul_nonneg(x, B.Q.sub(x, B.Q.one()), h_x, h_xm1)
  +env = {Con{x, Nil{}} : R.QEnv()}
  h_eq = R.Ring.q_eq(env,
    R.QMul{R.QV{0}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}},
    R.QSub{R.QExpr.sq(R.QSub{R.QV{0}, R.QC{B.Q.half()}}), R.QC{qQuarter()}},
    {==})
  B.Q.le_of_nonneg_sub(qQuarter(), B.Q.sq(B.Q.sub(x, B.Q.half())),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(x, B.Q.sub(x, B.Q.one())), B.Q.sub(B.Q.sq(B.Q.sub(x, B.Q.half())), qQuarter()),
      B.Q.eq_refl(B.Q.zero()), h_eq, h_prod))

def int_sq_sub_half_ge_quarter.go(+z: B.Z,
  t: B.POr<&2, &2, B.Z.lt(z, B.Z.zero()), B.POr<&2, &2, B.Z.eq(z, B.Z.zero()), B.Z.lt(B.Z.zero(), z)>>) ->
  B.Q.le(qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(z), B.Q.half()))):
  match t:
    case B.OrL{hNeg}:
      sq_sub_half_ge_quarter_of_nonpos(B.Q.of_z(z), q_of_z_le_of_zle(z, B.Z.zero(), B.BNat.le_of_lt(B.BNat.add(B.Z.p(z), B.Z.n(B.Z.zero())), B.BNat.add(B.Z.p(B.Z.zero()), B.Z.n(z)), hNeg)))
    case B.OrR{t2}:
      match t2:
        case B.OrL{hZero}:
          sq_sub_half_ge_quarter_of_nonpos(B.Q.of_z(z), q_of_z_le_of_zle(z, B.Z.zero(), B.Z.le_of_eq(z, B.Z.zero(), hZero)))
        case B.OrR{hPos}:
          sq_sub_half_ge_quarter_of_ge_one(B.Q.of_z(z), q_of_z_le_of_zle(B.Z.one(), z, z_pos_imp_ge_one(z, hPos)))

def int_sq_sub_half_ge_quarter(+z: B.Z) -> B.Q.le(qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(z), B.Q.half()))):
  int_sq_sub_half_ge_quarter.go(z, B.Z.tri(z, B.Z.zero()))

def hurwitzHalf() -> B.HQ: B.HQ{B.Q.half(), B.Q.half(), B.Q.half(), B.Q.half()}

def lipschitz(a: B.Z, b: B.Z, c: B.Z, d: B.Z) -> B.HQ:
  B.HQ{B.Q.of_z(a), B.Q.of_z(b), B.Q.of_z(c), B.Q.of_z(d)}

def lipschitz_fails_euclidean_at_half(+a: B.Z, +b: B.Z, +c: B.Z, +d: B.Z) ->
  B.Q.le(B.Q.one(), B.HQ.norm_sq(B.HQ.sub(lipschitz(a, b, c, d), hurwitzHalf()))):
  h1 = int_sq_sub_half_ge_quarter(a)
  h2 = int_sq_sub_half_ge_quarter(b)
  h3 = int_sq_sub_half_ge_quarter(c)
  h4 = int_sq_sub_half_ge_quarter(d)
  h12 = B.Q.le_add_le(qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(a), B.Q.half())), qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(b), B.Q.half())), h1, h2)
  h34 = B.Q.le_add_le(qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(c), B.Q.half())), qQuarter(), B.Q.sq(B.Q.sub(B.Q.of_z(d), B.Q.half())), h3, h4)
  hAll = B.Q.le_add_le(
    B.Q.add(qQuarter(), qQuarter()), B.Q.add(B.Q.sq(B.Q.sub(B.Q.of_z(a), B.Q.half())), B.Q.sq(B.Q.sub(B.Q.of_z(b), B.Q.half()))),
    B.Q.add(qQuarter(), qQuarter()), B.Q.add(B.Q.sq(B.Q.sub(B.Q.of_z(c), B.Q.half())), B.Q.sq(B.Q.sub(B.Q.of_z(d), B.Q.half()))),
    h12, h34)
  B.Q.le_rw(B.Q.add(B.Q.add(qQuarter(), qQuarter()), B.Q.add(qQuarter(), qQuarter())), B.Q.one(),
    B.HQ.norm_sq(B.HQ.sub(lipschitz(a, b, c, d), hurwitzHalf())), B.HQ.norm_sq(B.HQ.sub(lipschitz(a, b, c, d), hurwitzHalf())),
    {==}, B.Q.eq_refl(B.HQ.norm_sq(B.HQ.sub(lipschitz(a, b, c, d), hurwitzHalf()))), hAll)

def hurwitz_heals_the_half_hole() -> B.Q.eq(B.HQ.norm_sq(B.HQ.sub(hurwitzHalf(), hurwitzHalf())), B.Q.zero()):
  {==}

# ----------------------------------------------------------------------------
# 2. Anti-Boredom Prime-Birth Forcing & 4D Hurwitz Prime Deduction
# ----------------------------------------------------------------------------

def no_div_succ_mul.step(+d2: Nat, +q: Nat, +r: Nat, h: {Nat.mul(r, 2n+d2) == 1n+Nat.mul(q, 2n+d2) : Nat}) -> Empty:
  match q r h:
    case 0n 0n h:
      Nat.zero_ne_succ(0n, h)
    case 0n 1n+rp h:
      h1 = Nat.succ_inj(1n+Nat.add(d2, Nat.mul(rp, 2n+d2)), 0n, h)
      Nat.zero_ne_succ(Nat.add(d2, Nat.mul(rp, 2n+d2)), Equal.sym(Nat, 1n+Nat.add(d2, Nat.mul(rp, 2n+d2)), 0n, h1))
    case 1n+qp 0n h:
      Nat.zero_ne_succ(2n+Nat.add(d2, Nat.mul(qp, 2n+d2)), h)
    case 1n+qp 1n+rp h:
      e_rhs = Equal.sym(Nat, Nat.add(2n+d2, 1n+Nat.mul(qp, 2n+d2)), 1n+Nat.add(2n+d2, Nat.mul(qp, 2n+d2)), Nat.add_succ_r(2n+d2, Nat.mul(qp, 2n+d2)))
      h2 = Equal.trans(Nat, Nat.add(2n+d2, Nat.mul(rp, 2n+d2)), 1n+Nat.add(2n+d2, Nat.mul(qp, 2n+d2)), Nat.add(2n+d2, 1n+Nat.mul(qp, 2n+d2)), h, e_rhs)
      h3 = Nat.add_cancel_l(2n+d2, Nat.mul(rp, 2n+d2), 1n+Nat.mul(qp, 2n+d2), h2)
      no_div_succ_mul.step(d2, qp, rp, h3)

def no_div_succ_multiple.go(+d2: Nat, +m: Nat, +q: Nat, eq_qm: {Nat.mul(q, 2n+d2) == m : Nat}, hDiv1: Divides(2n+d2, 1n+m)) -> Empty:
  match hDiv1:
    case B.ExIntro{+r, eq_r1}:
      h2 = Equal.trans(Nat, Nat.mul(r, 2n+d2), 1n+m, 1n+Nat.mul(q, 2n+d2), eq_r1, Equal.cong(Nat, Nat, x => 1n+x, m, Nat.mul(q, 2n+d2), Equal.sym(Nat, Nat.mul(q, 2n+d2), m, eq_qm)))
      no_div_succ_mul.step(d2, q, r, h2)

law no_div_succ_multiple:
  for +d2: Nat
  for +m: Nat
  for hDiv: Divides(2n+d2, m)
  B.Not(Divides(2n+d2, 1n+m))

def no_div_succ_multiple(d2, m, hDiv):
  match hDiv:
    case B.ExIntro{+q, eq_qm}:
      hDiv1 => no_div_succ_multiple.go(d2, m, q, eq_qm, hDiv1)

def bag_period(ps: List<&2, Nat>) -> Nat:
  match ps:
    case Nil{}:
      1n
    case p <> rest:
      Nat.mul(p, bag_period(rest))

def InBag(x: Nat, ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Empty
    case h <> t:
      B.POr<&2, &2, {x == h : Nat}, InBag(x, t)>

def Divides.mul_left(+d: Nat, +a: Nat, +b: Nat, h: Divides(d, b)) -> Divides(d, Nat.mul(a, b)):
  match h:
    case B.ExIntro{+q, eq_qd}:
      e1 = Nat.mul_assoc(a, q, d)
      e2 = Equal.cong(Nat, Nat, t => Nat.mul(a, t), Nat.mul(q, d), b, eq_qd)
      B.ExIntro{Nat.mul(a, q), Equal.trans(Nat, Nat.mul(Nat.mul(a, q), d), Nat.mul(a, Nat.mul(q, d)), Nat.mul(a, b), e1, e2)}

def Divides.mul_right.go(+d: Nat, +a: Nat, +b: Nat, d_ba: Divides(d, Nat.mul(b, a))) -> Divides(d, Nat.mul(a, b)):
  match d_ba:
    case B.ExIntro{+q2, eq2}:
      B.ExIntro{q2, Equal.trans(Nat, Nat.mul(q2, d), Nat.mul(b, a), Nat.mul(a, b), eq2, Nat.mul_comm(b, a))}

def Divides.mul_right(+d: Nat, +a: Nat, +b: Nat, h: Divides(d, a)) -> Divides(d, Nat.mul(a, b)):
  Divides.mul_right.go(d, a, b, Divides.mul_left(d, b, a, h))

def member_divides_period(+p: Nat, +ps: List<&2, Nat>, hIn: InBag(p, ps)) -> Divides(p, bag_period(ps)):
  match ps hIn:
    case Nil{} hIn:
      B.Empty.elim(Divides(p, 1n), hIn)
    case +h <> +t hIn:
      match hIn:
        case B.OrL{eq_ph}:
          e_self = Equal.trans(Nat, Nat.mul(bag_period(t), p), Nat.mul(p, bag_period(t)), Nat.mul(h, bag_period(t)), Nat.mul_comm(bag_period(t), p), Equal.cong(Nat, Nat, u => Nat.mul(u, bag_period(t)), p, h, eq_ph))
          B.ExIntro{bag_period(t), e_self}
        case B.OrR{in_t}:
          Divides.mul_left(p, h, bag_period(t), member_divides_period(p, t, in_t))

# Refusing periodicity on any finite bag of primes constructively forces a NEW prime!
law anti_boredom_forces_new_prime:
  for +d2: Nat
  for +ps: List<&2, Nat>
  for hIn: InBag(2n+d2, ps)
  B.Not(Divides(2n+d2, 1n+bag_period(ps)))

def anti_boredom_forces_new_prime(d2, ps, hIn):
  no_div_succ_multiple(d2, bag_period(ps), member_divides_period(2n+d2, ps, hIn))

# Non-scalar 4D Hurwitz symmetry-breaker for period `M`: `s(M) = M + i`!
def nat_to_q(n: Nat) -> B.Q:
  match n:
    case 0n:
      B.Q.zero()
    case 1n+p:
      B.Q.of_pos(B.Pos.of_nat_succ(p))

def hurwitz_breaker(m: Nat) -> B.HQ:
  B.HQ{nat_to_q(m), B.Q.one(), B.Q.zero(), B.Q.zero()}

def hurwitz_breaker_non_abelian.go(+m: Nat, h: B.HQ.eq(B.HQ.comm(hurwitz_breaker(m), B.HQ.j()), B.HQ.zero())) -> Empty:
  match h:
    case B.AndIntro{_, B.AndIntro{_, B.AndIntro{_, hk}}}:
      +env = {Con{nat_to_q(m), Nil{}} : R.QEnv()}
      +hm = {R.HExpr{R.QV{0}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}} : R.HExpr}
      +hj = {R.HExpr{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}} : R.HExpr}
      h_two = R.Ring.q_eq(env, R.HExpr.z(R.HExpr.comm(hm, hj)), R.QC{B.Q.two()}, {==})
      h_2_eq_0 = B.Q.eq_trans(B.Q.two(), B.HQ.z(B.HQ.comm(hurwitz_breaker(m), B.HQ.j())), B.Q.zero(),
        B.Q.eq_sym(B.HQ.z(B.HQ.comm(hurwitz_breaker(m), B.HQ.j())), B.Q.two(), h_two), hk)
      B.Q.lt_not_le(B.Q.zero(), B.Q.two(), B.Q.pos_two(), B.Q.le_of_eq(B.Q.two(), B.Q.zero(), h_2_eq_0))

def hurwitz_breaker_non_abelian(+m: Nat) -> B.Not(B.HQ.eq(B.HQ.comm(hurwitz_breaker(m), B.HQ.j()), B.HQ.zero())):
  h => hurwitz_breaker_non_abelian.go(m, h)

# 4D Hurwitz Anti-Boredom Prime-Birth Forcing: NO prime norm in `ns` divides `M^2 + 1 = N(M + i)`!
law hurwitz_anti_boredom_forces_new_prime:
  for +d2: Nat
  for +ns: List<&2, Nat>
  for hIn: InBag(2n+d2, ns)
  B.Not(Divides(2n+d2, 1n+Nat.mul(bag_period(ns), bag_period(ns))))

def hurwitz_anti_boredom_forces_new_prime(d2, ns, hIn):
  hDivM = member_divides_period(2n+d2, ns, hIn)
  hDivM2 = Divides.mul_left(2n+d2, bag_period(ns), bag_period(ns), hDivM)
  no_div_succ_multiple(d2, Nat.mul(bag_period(ns), bag_period(ns)), hDivM2)

# ----------------------------------------------------------------------------
# 3. 3rd Canonical LPS Hurwitz Prime Shell `T7` & 3-Way Commutativity
# ----------------------------------------------------------------------------

def hurwitz_shell_path_independent.go(+v: B.HQ,
  pr: B.PAnd<&2, &2, B.HQ.eq(G.hecke3(G.hecke5(v)), B.HQ.scale(G.qFortyFifth(), v)), B.HQ.eq(G.hecke5(G.hecke3(v)), B.HQ.scale(G.qFortyFifth(), v))>) ->
  B.PAnd<&1, &2,
    B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    B.HQ.eq(G.hecke3(G.hecke5(v)), G.hecke5(G.hecke3(v)))>:
  match pr:
    case B.AndIntro{h35, h53}:
      hComm = B.HQ.eq_trans(G.hecke3(G.hecke5(v)), B.HQ.scale(G.qFortyFifth(), v), G.hecke5(G.hecke3(v)), h35, B.HQ.eq_sym(G.hecke5(G.hecke3(v)), B.HQ.scale(G.qFortyFifth(), v), h53))
      B.AndIntro{P.hurwitz_primes_do_not_commute(), hComm}

law hurwitz_shell_path_independent:
  for +v: B.HQ
  for +hPure: B.HQ.is_pure(v)
  B.PAnd<&1, &2,
    B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    B.HQ.eq(G.hecke3(G.hecke5(v)), G.hecke5(G.hecke3(v)))>

def hurwitz_shell_path_independent(v, hPure):
  hurwitz_shell_path_independent.go(v, G.hecke3_hecke5_commute(v, hPure))

def qNegOne() -> B.Q: B.Q.neg_one()
def qFiftySixth() -> B.Q: B.Q{B.Z.one(), B.Pos.mul(B.Pos.eight(), B.Pos.seven())}
def qTwentyFour() -> B.Q: B.Q.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.eight()))
def qFiftySix() -> B.Q: B.Q.of_pos(B.Pos.mul(B.Pos.eight(), B.Pos.seven()))
def qThreeSevenths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.seven()}
def qNegSeventh() -> B.Q: B.Q.neg(B.Q{B.Z.one(), B.Pos.seven()})
def qNegThirtyFifth() -> B.Q: B.Q.neg(B.Q{B.Z.one(), B.Pos.mul(B.Pos.five(), B.Pos.seven())})

# The 8 canonical LPS cube generators of norm 7: (2, ±1, ±1, ±1)
def gamma1() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     B.Q.one(),     B.Q.one()}
def gamma2() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     B.Q.one(),     qNegOne()}
def gamma3() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     qNegOne(),     B.Q.one()}
def gamma4() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     qNegOne(),     qNegOne()}
def gamma5() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     B.Q.one(),     B.Q.one()}
def gamma6() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     B.Q.one(),     qNegOne()}
def gamma7() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     qNegOne(),     B.Q.one()}
def gamma8() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     qNegOne(),     qNegOne()}

def gamma1_norm_seven() -> B.Q.eq(B.HQ.norm_sq(gamma1()), B.Q.of_pos(B.Pos.seven())): {==}
def gamma8_norm_seven() -> B.Q.eq(B.HQ.norm_sq(gamma8()), B.Q.of_pos(B.Pos.seven())): {==}

def alpha1_gamma2_do_not_commute.go(h: B.HQ.eq(B.HQ.mul(P.alpha1(), gamma2()), B.HQ.mul(gamma2(), P.alpha1()))) -> Empty:
  match h:
    case B.AndIntro{_, B.AndIntro{hi, _}}:
      B.Pos.p1_ne_pi(B.P1{}, B.Pos.p0_inj(B.P1{}, B.PI{B.P1{}}, B.BNat.bp_inj(B.P0{B.P1{}}, B.P0{B.PI{B.P1{}}}, hi)))

def alpha1_gamma2_do_not_commute() -> B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), gamma2()), B.HQ.mul(gamma2(), P.alpha1()))):
  h => alpha1_gamma2_do_not_commute.go(h)

def hecke7Half1(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(G.conjBy(gamma1(), v), G.conjBy(gamma2(), v)),
    B.HQ.add(G.conjBy(gamma3(), v), G.conjBy(gamma4(), v)))

def hecke7Half2(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(G.conjBy(gamma5(), v), G.conjBy(gamma6(), v)),
    B.HQ.add(G.conjBy(gamma7(), v), G.conjBy(gamma8(), v)))

def hecke7Sum(+v: B.HQ) -> B.HQ:
  B.HQ.add(hecke7Half1(v), hecke7Half2(v))

def hecke7(+v: B.HQ) -> B.HQ:
  B.HQ.scale(qFiftySixth(), hecke7Sum(v))

def hecke7Half1_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Half1(a), hecke7Half1(b)):
  P.hAdd_congr(
    B.HQ.add(G.conjBy(gamma1(), a), G.conjBy(gamma2(), a)),
    B.HQ.add(G.conjBy(gamma1(), b), G.conjBy(gamma2(), b)),
    B.HQ.add(G.conjBy(gamma3(), a), G.conjBy(gamma4(), a)),
    B.HQ.add(G.conjBy(gamma3(), b), G.conjBy(gamma4(), b)),
    P.hAdd_congr(G.conjBy(gamma1(), a), G.conjBy(gamma1(), b), G.conjBy(gamma2(), a), G.conjBy(gamma2(), b),
      G.conjBy_congr(gamma1(), a, b, h), G.conjBy_congr(gamma2(), a, b, h)),
    P.hAdd_congr(G.conjBy(gamma3(), a), G.conjBy(gamma3(), b), G.conjBy(gamma4(), a), G.conjBy(gamma4(), b),
      G.conjBy_congr(gamma3(), a, b, h), G.conjBy_congr(gamma4(), a, b, h)))

def hecke7Half2_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Half2(a), hecke7Half2(b)):
  P.hAdd_congr(
    B.HQ.add(G.conjBy(gamma5(), a), G.conjBy(gamma6(), a)),
    B.HQ.add(G.conjBy(gamma5(), b), G.conjBy(gamma6(), b)),
    B.HQ.add(G.conjBy(gamma7(), a), G.conjBy(gamma8(), a)),
    B.HQ.add(G.conjBy(gamma7(), b), G.conjBy(gamma8(), b)),
    P.hAdd_congr(G.conjBy(gamma5(), a), G.conjBy(gamma5(), b), G.conjBy(gamma6(), a), G.conjBy(gamma6(), b),
      G.conjBy_congr(gamma5(), a, b, h), G.conjBy_congr(gamma6(), a, b, h)),
    P.hAdd_congr(G.conjBy(gamma7(), a), G.conjBy(gamma7(), b), G.conjBy(gamma8(), a), G.conjBy(gamma8(), b),
      G.conjBy_congr(gamma7(), a, b, h), G.conjBy_congr(gamma8(), a, b, h)))

def hecke7Sum_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Sum(a), hecke7Sum(b)):
  P.hAdd_congr(hecke7Half1(a), hecke7Half1(b), hecke7Half2(a), hecke7Half2(b),
    hecke7Half1_congr(a, b, h), hecke7Half2_congr(a, b, h))

def hecke7_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7(a), hecke7(b)):
  P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(a), hecke7Sum(b), B.Q.eq_refl(qFiftySixth()), hecke7Sum_congr(a, b, h))

def sum4_add(+p1: B.HQ, +p2: B.HQ, +p3: B.HQ, +p4: B.HQ, +a: B.HQ, +b: B.HQ) ->
  B.HQ.eq(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b)))),
    B.HQ.add(B.HQ.add(B.HQ.add(G.conjBy(p1, a), G.conjBy(p2, a)), B.HQ.add(G.conjBy(p3, a), G.conjBy(p4, a))),
             B.HQ.add(B.HQ.add(G.conjBy(p1, b), G.conjBy(p2, b)), B.HQ.add(G.conjBy(p3, b), G.conjBy(p4, b))))):
  +u1 = G.conjBy(p1, a)
  +v1 = G.conjBy(p1, b)
  +u2 = G.conjBy(p2, a)
  +v2 = G.conjBy(p2, b)
  +u3 = G.conjBy(p3, a)
  +v3 = G.conjBy(p3, b)
  +u4 = G.conjBy(p4, a)
  +v4 = G.conjBy(p4, b)
  h12 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(u1, v1), B.HQ.add(u2, v2)),
    B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)),
    P.hAdd_congr(G.conjBy(p1, B.HQ.add(a, b)), B.HQ.add(u1, v1), G.conjBy(p2, B.HQ.add(a, b)), B.HQ.add(u2, v2),
      G.conjBy_add(p1, a, b), G.conjBy_add(p2, a, b)),
    P.hAdd4(u1, v1, u2, v2))
  h34 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(u3, v3), B.HQ.add(u4, v4)),
    B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4)),
    P.hAdd_congr(G.conjBy(p3, B.HQ.add(a, b)), B.HQ.add(u3, v3), G.conjBy(p4, B.HQ.add(a, b)), B.HQ.add(u4, v4),
      G.conjBy_add(p3, a, b), G.conjBy_add(p4, a, b)),
    P.hAdd4(u3, v3, u4, v4))
  B.HQ.eq_trans(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b)))),
    B.HQ.add(B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)), B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4))),
    B.HQ.add(B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(u3, u4)), B.HQ.add(B.HQ.add(v1, v2), B.HQ.add(v3, v4))),
    P.hAdd_congr(
      B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)),
      B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b))), B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4)),
      h12, h34),
    P.hAdd4(B.HQ.add(u1, u2), B.HQ.add(v1, v2), B.HQ.add(u3, u4), B.HQ.add(v3, v4)))

def hecke7Sum_add(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(hecke7Sum(B.HQ.add(a, b)), B.HQ.add(hecke7Sum(a), hecke7Sum(b))):
  B.HQ.eq_trans(
    B.HQ.add(hecke7Half1(B.HQ.add(a, b)), hecke7Half2(B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(hecke7Half1(a), hecke7Half1(b)), B.HQ.add(hecke7Half2(a), hecke7Half2(b))),
    B.HQ.add(B.HQ.add(hecke7Half1(a), hecke7Half2(a)), B.HQ.add(hecke7Half1(b), hecke7Half2(b))),
    P.hAdd_congr(
      hecke7Half1(B.HQ.add(a, b)), B.HQ.add(hecke7Half1(a), hecke7Half1(b)),
      hecke7Half2(B.HQ.add(a, b)), B.HQ.add(hecke7Half2(a), hecke7Half2(b)),
      sum4_add(gamma1(), gamma2(), gamma3(), gamma4(), a, b),
      sum4_add(gamma5(), gamma6(), gamma7(), gamma8(), a, b)),
    P.hAdd4(hecke7Half1(a), hecke7Half1(b), hecke7Half2(a), hecke7Half2(b)))

def sum4_scale(+p1: B.HQ, +p2: B.HQ, +p3: B.HQ, +p4: B.HQ, +s: B.Q, +v: B.HQ) ->
  B.HQ.eq(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v)))),
    B.HQ.scale(s, B.HQ.add(B.HQ.add(G.conjBy(p1, v), G.conjBy(p2, v)), B.HQ.add(G.conjBy(p3, v), G.conjBy(p4, v))))):
  +c1 = G.conjBy(p1, v)
  +c2 = G.conjBy(p2, v)
  +c3 = G.conjBy(p3, v)
  +c4 = G.conjBy(p4, v)
  h12 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)),
    B.HQ.scale(s, B.HQ.add(c1, c2)),
    P.hAdd_congr(G.conjBy(p1, B.HQ.scale(s, v)), B.HQ.scale(s, c1), G.conjBy(p2, B.HQ.scale(s, v)), B.HQ.scale(s, c2),
      G.conjBy_scale(p1, s, v), G.conjBy_scale(p2, s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)), P.hScale_add(s, c1, c2)))
  h34 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)),
    B.HQ.scale(s, B.HQ.add(c3, c4)),
    P.hAdd_congr(G.conjBy(p3, B.HQ.scale(s, v)), B.HQ.scale(s, c3), G.conjBy(p4, B.HQ.scale(s, v)), B.HQ.scale(s, c4),
      G.conjBy_scale(p3, s, v), G.conjBy_scale(p4, s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c3, c4)), B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)), P.hScale_add(s, c3, c4)))
  B.HQ.eq_trans(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v)))),
    B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
    B.HQ.scale(s, B.HQ.add(B.HQ.add(c1, c2), B.HQ.add(c3, c4))),
    P.hAdd_congr(
      B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.scale(s, B.HQ.add(c1, c2)),
      B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v))), B.HQ.scale(s, B.HQ.add(c3, c4)),
      h12, h34),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(B.HQ.add(c1, c2), B.HQ.add(c3, c4))), B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
      P.hScale_add(s, B.HQ.add(c1, c2), B.HQ.add(c3, c4))))

def hecke7Sum_scale(+s: B.Q, +v: B.HQ) -> B.HQ.eq(hecke7Sum(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Sum(v))):
  B.HQ.eq_trans(
    B.HQ.add(hecke7Half1(B.HQ.scale(s, v)), hecke7Half2(B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, hecke7Half1(v)), B.HQ.scale(s, hecke7Half2(v))),
    B.HQ.scale(s, B.HQ.add(hecke7Half1(v), hecke7Half2(v))),
    P.hAdd_congr(
      hecke7Half1(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Half1(v)),
      hecke7Half2(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Half2(v)),
      sum4_scale(gamma1(), gamma2(), gamma3(), gamma4(), s, v),
      sum4_scale(gamma5(), gamma6(), gamma7(), gamma8(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, hecke7Sum(v)), B.HQ.add(B.HQ.scale(s, hecke7Half1(v)), B.HQ.scale(s, hecke7Half2(v))),
      P.hScale_add(s, hecke7Half1(v), hecke7Half2(v))))

def hecke7Sum_one() -> B.HQ.eq(hecke7Sum(B.HQ.one()), B.HQ.scale(qFiftySix(), B.HQ.one())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_I() -> B.HQ.eq(hecke7Sum(B.HQ.i()), B.HQ.scale(qTwentyFour(), B.HQ.i())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_J() -> B.HQ.eq(hecke7Sum(B.HQ.j()), B.HQ.scale(qTwentyFour(), B.HQ.j())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_K() -> B.HQ.eq(hecke7Sum(B.HQ.k()), B.HQ.scale(qTwentyFour(), B.HQ.k())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def qMul_56th_56() -> B.Q.eq(B.Q.mul(qFiftySixth(), qFiftySix()), B.Q.one()): {==}
def qMul_56th_24() -> B.Q.eq(B.Q.mul(qFiftySixth(), qTwentyFour()), qThreeSevenths()): {==}
def qMul_negThird_3_7() -> B.Q.eq(B.Q.mul(G.qNegThird(), qThreeSevenths()), qNegSeventh()): {==}
def qMul_3_7_negThird() -> B.Q.eq(B.Q.mul(qThreeSevenths(), G.qNegThird()), qNegSeventh()): {==}
def qMul_neg15th_3_7() -> B.Q.eq(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), qNegThirtyFifth()): {==}
def qMul_3_7_neg15th() -> B.Q.eq(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), qNegThirtyFifth()): {==}

# `T7(v) == (+3/7) • v` for EVERY pure spin `v`!
def hecke7_contracts_pure_spin(+v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.eq(hecke7(v), B.HQ.scale(qThreeSevenths(), v)):
  hS = G.linear_pure_spin_lift(
    ~(q => hecke7Sum(q)),
    ~(a => b => h => hecke7Sum_congr(a, b, h)),
    ~(a => b => hecke7Sum_add(a, b)),
    ~(s => q => hecke7Sum_scale(s, q)),
    qTwentyFour(),
    hecke7Sum_I(), hecke7Sum_J(), hecke7Sum_K(),
    v, hPure)
  B.HQ.eq_trans(
    B.HQ.scale(qFiftySixth(), hecke7Sum(v)),
    B.HQ.scale(qFiftySixth(), B.HQ.scale(qTwentyFour(), v)),
    B.HQ.scale(qThreeSevenths(), v),
    P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(v), B.HQ.scale(qTwentyFour(), v), B.Q.eq_refl(qFiftySixth()), hS),
    B.HQ.eq_trans(
      B.HQ.scale(qFiftySixth(), B.HQ.scale(qTwentyFour(), v)),
      B.HQ.scale(B.Q.mul(qFiftySixth(), qTwentyFour()), v),
      B.HQ.scale(qThreeSevenths(), v),
      P.hScale_scale(qFiftySixth(), qTwentyFour(), v),
      P.hScale_congr(B.Q.mul(qFiftySixth(), qTwentyFour()), qThreeSevenths(), v, v, qMul_56th_24(), B.HQ.eq_refl(v))))

def hecke7_preserves_scalar() -> B.HQ.eq(hecke7(B.HQ.one()), B.HQ.one()):
  B.HQ.eq_trans(
    B.HQ.scale(qFiftySixth(), hecke7Sum(B.HQ.one())),
    B.HQ.scale(qFiftySixth(), B.HQ.scale(qFiftySix(), B.HQ.one())),
    B.HQ.one(),
    P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(B.HQ.one()), B.HQ.scale(qFiftySix(), B.HQ.one()), B.Q.eq_refl(qFiftySixth()), hecke7Sum_one()),
    B.HQ.eq_trans(
      B.HQ.scale(qFiftySixth(), B.HQ.scale(qFiftySix(), B.HQ.one())),
      B.HQ.scale(B.Q.mul(qFiftySixth(), qFiftySix()), B.HQ.one()),
      B.HQ.one(),
      P.hScale_scale(qFiftySixth(), qFiftySix(), B.HQ.one()),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(qFiftySixth(), qFiftySix()), B.HQ.one()),
        B.HQ.scale(B.Q.one(), B.HQ.one()),
        B.HQ.one(),
        P.hScale_congr(B.Q.mul(qFiftySixth(), qFiftySix()), B.Q.one(), B.HQ.one(), B.HQ.one(), qMul_56th_56(), B.HQ.eq_refl(B.HQ.one())),
        P.hScale_one_id(B.HQ.one()))))

def pure_scale_is_pure(+s: B.Q, +v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.is_pure(B.HQ.scale(s, v)):
  match v hPure:
    case B.HQ{+w, +x, +y, +z} hPure:
      B.Q.eq_trans(B.Q.mul(s, w), B.Q.mul(s, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(s, w, B.Q.zero(), hPure), B.Q.mul_zero_r(s))

def hecke3_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(G.hecke3(a), G.hecke3(b)):
  P.hScale_congr(G.qTwelfth(), G.qTwelfth(), G.hecke3Sum(a), G.hecke3Sum(b), B.Q.eq_refl(G.qTwelfth()), G.hecke3Sum_congr(a, b, h))

def hecke5_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(G.hecke5(a), G.hecke5(b)):
  P.hScale_congr(G.qThirtieth(), G.qThirtieth(), G.hecke5Sum(a), G.hecke5Sum(b), B.Q.eq_refl(G.qThirtieth()), G.hecke5Sum_congr(a, b, h))

# `T3` and `T7` COMMUTE identically on every pure spin (`T3(T7(v)) == T7(T3(v)) == (-1/7) • v`)!
def hecke3_hecke7_commute(+v: B.HQ, +hPure: B.HQ.is_pure(v)) ->
  B.PAnd<&2, &2,
    B.HQ.eq(G.hecke3(hecke7(v)), B.HQ.scale(qNegSeventh(), v)),
    B.HQ.eq(hecke7(G.hecke3(v)), B.HQ.scale(qNegSeventh(), v))>:
  h7 = hecke7_contracts_pure_spin(v, hPure)
  h3 = G.hecke3_contracts_pure_spin(v, hPure)
  h37 = B.HQ.eq_trans(
    G.hecke3(hecke7(v)),
    G.hecke3(B.HQ.scale(qThreeSevenths(), v)),
    B.HQ.scale(qNegSeventh(), v),
    hecke3_congr(hecke7(v), B.HQ.scale(qThreeSevenths(), v), h7),
    B.HQ.eq_trans(
      G.hecke3(B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(G.qNegThird(), B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(qNegSeventh(), v),
      G.hecke3_contracts_pure_spin(B.HQ.scale(qThreeSevenths(), v), pure_scale_is_pure(qThreeSevenths(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(G.qNegThird(), B.HQ.scale(qThreeSevenths(), v)),
        B.HQ.scale(B.Q.mul(G.qNegThird(), qThreeSevenths()), v),
        B.HQ.scale(qNegSeventh(), v),
        P.hScale_scale(G.qNegThird(), qThreeSevenths(), v),
        P.hScale_congr(B.Q.mul(G.qNegThird(), qThreeSevenths()), qNegSeventh(), v, v, qMul_negThird_3_7(), B.HQ.eq_refl(v)))))
  h73 = B.HQ.eq_trans(
    hecke7(G.hecke3(v)),
    hecke7(B.HQ.scale(G.qNegThird(), v)),
    B.HQ.scale(qNegSeventh(), v),
    hecke7_congr(G.hecke3(v), B.HQ.scale(G.qNegThird(), v), h3),
    B.HQ.eq_trans(
      hecke7(B.HQ.scale(G.qNegThird(), v)),
      B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegThird(), v)),
      B.HQ.scale(qNegSeventh(), v),
      hecke7_contracts_pure_spin(B.HQ.scale(G.qNegThird(), v), pure_scale_is_pure(G.qNegThird(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegThird(), v)),
        B.HQ.scale(B.Q.mul(qThreeSevenths(), G.qNegThird()), v),
        B.HQ.scale(qNegSeventh(), v),
        P.hScale_scale(qThreeSevenths(), G.qNegThird(), v),
        P.hScale_congr(B.Q.mul(qThreeSevenths(), G.qNegThird()), qNegSeventh(), v, v, qMul_3_7_negThird(), B.HQ.eq_refl(v)))))
  B.AndIntro{h37, h73}

# `T5` and `T7` COMMUTE identically on every pure spin (`T5(T7(v)) == T7(T5(v)) == (-1/35) • v`)!
def hecke5_hecke7_commute(+v: B.HQ, +hPure: B.HQ.is_pure(v)) ->
  B.PAnd<&2, &2,
    B.HQ.eq(G.hecke5(hecke7(v)), B.HQ.scale(qNegThirtyFifth(), v)),
    B.HQ.eq(hecke7(G.hecke5(v)), B.HQ.scale(qNegThirtyFifth(), v))>:
  h7 = hecke7_contracts_pure_spin(v, hPure)
  h5 = G.hecke5_contracts_pure_spin(v, hPure)
  h57 = B.HQ.eq_trans(
    G.hecke5(hecke7(v)),
    G.hecke5(B.HQ.scale(qThreeSevenths(), v)),
    B.HQ.scale(qNegThirtyFifth(), v),
    hecke5_congr(hecke7(v), B.HQ.scale(qThreeSevenths(), v), h7),
    B.HQ.eq_trans(
      G.hecke5(B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(G.qNegFifteenth(), B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(qNegThirtyFifth(), v),
      G.hecke5_contracts_pure_spin(B.HQ.scale(qThreeSevenths(), v), pure_scale_is_pure(qThreeSevenths(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(G.qNegFifteenth(), B.HQ.scale(qThreeSevenths(), v)),
        B.HQ.scale(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), v),
        B.HQ.scale(qNegThirtyFifth(), v),
        P.hScale_scale(G.qNegFifteenth(), qThreeSevenths(), v),
        P.hScale_congr(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), qNegThirtyFifth(), v, v, qMul_neg15th_3_7(), B.HQ.eq_refl(v)))))
  h75 = B.HQ.eq_trans(
    hecke7(G.hecke5(v)),
    hecke7(B.HQ.scale(G.qNegFifteenth(), v)),
    B.HQ.scale(qNegThirtyFifth(), v),
    hecke7_congr(G.hecke5(v), B.HQ.scale(G.qNegFifteenth(), v), h5),
    B.HQ.eq_trans(
      hecke7(B.HQ.scale(G.qNegFifteenth(), v)),
      B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegFifteenth(), v)),
      B.HQ.scale(qNegThirtyFifth(), v),
      hecke7_contracts_pure_spin(B.HQ.scale(G.qNegFifteenth(), v), pure_scale_is_pure(G.qNegFifteenth(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegFifteenth(), v)),
        B.HQ.scale(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), v),
        B.HQ.scale(qNegThirtyFifth(), v),
        P.hScale_scale(qThreeSevenths(), G.qNegFifteenth(), v),
        P.hScale_congr(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), qNegThirtyFifth(), v, v, qMul_3_7_neg15th(), B.HQ.eq_refl(v)))))
  B.AndIntro{h57, h75}

# ----------------------------------------------------------------------------
# 4. Stratified Arithmetical Constructive ω-Logic `H_ω` & LPO/Markov Wall
# ----------------------------------------------------------------------------

type BoolFormula is Type:
  BAtom{b: Bool}
  BNot{f: BoolFormula}
  BAnd{a: BoolFormula, b: BoolFormula}

type ArithStep<F: Type> is Type:
  ALift{f: F}
  ANot{f: ArithStep<F>}
  AAnd{a: ArithStep<F>, b: ArithStep<F>}
  AAll{p: Nat -> F}

def ShellFormula(n: Nat) -> Type:
  match n:
    case 0n:
      BoolFormula
    case 1n+m:
      ArithStep<ShellFormula(m)>

def ShellFormula.not(n: Nat, f: ShellFormula(n)) -> ShellFormula(n):
  match n f:
    case 0n f:
      BNot{f}
    case 1n+m f:
      ANot{f}

def Holds(+n: Nat, f: ShellFormula(n)) -> Type:
  match n f:
    case 0n BAtom{b}:
      {b == True{} : Bool}
    case 0n BNot{g}:
      B.Not(Holds(0n, g))
    case 0n BAnd{a, b}:
      B.PAnd<&1, &1, Holds(0n, a), Holds(0n, b)>
    case 1n+m ALift{x}:
      Holds(m, x)
    case 1n+m ANot{g}:
      B.Not(Holds(1n+m, g))
    case 1n+m AAnd{a, b}:
      B.PAnd<&1, &1, Holds(1n+m, a), Holds(1n+m, b)>
    case 1n+m AAll{p}:
      @k: Nat -> Holds(m, p(k))

type DerivesBool<-f: BoolFormula> is Type:
  DBAtomTrue{eq: {f == BAtom{True{}} : BoolFormula}}
  DBNotFalse{eq: {f == BNot{BAtom{False{}}} : BoolFormula}}
  DBDoubleNeg{g: BoolFormula, eq: {f == BNot{BNot{g}} : BoolFormula}, sub: DerivesBool<g>}
  DBAnd{a: BoolFormula, b: BoolFormula, eq: {f == BAnd{a, b} : BoolFormula}, da: DerivesBool<a>, db: DerivesBool<b>}
  DBNotAndL{a: BoolFormula, b: BoolFormula, eq: {f == BNot{BAnd{a, b}} : BoolFormula}, da: DerivesBool<BNot{a}>}
  DBNotAndR{a: BoolFormula, b: BoolFormula, eq: {f == BNot{BAnd{a, b}} : BoolFormula}, db: DerivesBool<BNot{b}>}

type DerivesStep<F: Type, notF: F -> F, DF: F -> Type, -f: ArithStep<F>> is Type:
  DSLift{x: F, eq: {f == ALift{x} : ArithStep<F>}, sub: DF(x)}
  DSNotLift{x: F, eq: {f == ANot{ALift{x}} : ArithStep<F>}, sub: DF(notF(x))}
  DSDoubleNeg{g: ArithStep<F>, eq: {f == ANot{ANot{g}} : ArithStep<F>}, sub: DerivesStep<F, notF, DF, g>}
  DSAnd{a: ArithStep<F>, b: ArithStep<F>, eq: {f == AAnd{a, b} : ArithStep<F>}, da: DerivesStep<F, notF, DF, a>, db: DerivesStep<F, notF, DF, b>}
  DSNotAndL{a: ArithStep<F>, b: ArithStep<F>, eq: {f == ANot{AAnd{a, b}} : ArithStep<F>}, da: DerivesStep<F, notF, DF, ANot{a}>}
  DSNotAndR{a: ArithStep<F>, b: ArithStep<F>, eq: {f == ANot{AAnd{a, b}} : ArithStep<F>}, db: DerivesStep<F, notF, DF, ANot{b}>}
  DSOmega{p: Nat -> F, eq: {f == AAll{p} : ArithStep<F>}, all: @k: Nat -> DF(p(k))}
  DSNotAll{p: Nat -> F, k: Nat, eq: {f == ANot{AAll{p}} : ArithStep<F>}, wit: DF(notF(p(k)))}

def Derives(+n: Nat, f: ShellFormula(n)) -> Type:
  match n f:
    case 0n f:
      DerivesBool<f>
    case 1n+m f:
      DerivesStep<ShellFormula(m), x => ShellFormula.not(m, x), x => Derives(m, x), f>

def holds_of_eq(+n: Nat, -f: ShellFormula(n), -g: ShellFormula(n), eq: {f == g : ShellFormula(n)}, hg: Holds(n, g)) -> Holds(n, f):
  %Equal.sym(ShellFormula(n), f, g, eq) : Holds(n, _)
  hg

def holds.andL(+n: Nat, -a: ShellFormula(n), -b: ShellFormula(n), hna: B.Not(Holds(n, a)), hab: B.PAnd<&1, &1, Holds(n, a), Holds(n, b)>) -> Empty:
  match hab:
    case B.AndIntro{ha, _}:
      hna(ha)

def holds.andR(+n: Nat, -a: ShellFormula(n), -b: ShellFormula(n), hnb: B.Not(Holds(n, b)), hab: B.PAnd<&1, &1, Holds(n, a), Holds(n, b)>) -> Empty:
  match hab:
    case B.AndIntro{_, hb}:
      hnb(hb)

def holds_not_equiv(+n: Nat, -x: ShellFormula(n), h: Holds(n, ShellFormula.not(n, x))) -> B.Not(Holds(n, x)):
  match n h:
    case 0n h:
      h
    case 1n+m h:
      h

def h_omega_sound(+n: Nat, -f: ShellFormula(n), d: Derives(n, f)) -> Holds(n, f):
  match n d:
    case 0n DBAtomTrue{eq}:
      holds_of_eq(0n, f, BAtom{True{}}, eq, {==})
    case 0n DBNotFalse{eq}:
      holds_of_eq(0n, f, BNot{BAtom{False{}}}, eq, h => B.Bool.false_ne_true(h))
    case 0n DBDoubleNeg{g, eq, sub}:
      holds_of_eq(0n, f, BNot{BNot{g}}, eq, hng => hng(h_omega_sound(0n, g, sub)))
    case 0n DBAnd{a, b, eq, da, db}:
      holds_of_eq(0n, f, BAnd{a, b}, eq, B.AndIntro{h_omega_sound(0n, a, da), h_omega_sound(0n, b, db)})
    case 0n DBNotAndL{a, b, eq, da}:
      holds_of_eq(0n, f, BNot{BAnd{a, b}}, eq, hab => holds.andL(0n, a, b, h_omega_sound(0n, BNot{a}, da), hab))
    case 0n DBNotAndR{a, b, eq, db}:
      holds_of_eq(0n, f, BNot{BAnd{a, b}}, eq, hab => holds.andR(0n, a, b, h_omega_sound(0n, BNot{b}, db), hab))
    case 1n+m DSLift{x, eq, sub}:
      holds_of_eq(1n+m, f, ALift{x}, eq, h_omega_sound(m, x, sub))
    case 1n+m DSNotLift{x, eq, sub}:
      holds_of_eq(1n+m, f, ANot{ALift{x}}, eq, holds_not_equiv(m, x, h_omega_sound(m, ShellFormula.not(m, x), sub)))
    case 1n+m DSDoubleNeg{g, eq, sub}:
      holds_of_eq(1n+m, f, ANot{ANot{g}}, eq, hng => hng(h_omega_sound(1n+m, g, sub)))
    case 1n+m DSAnd{a, b, eq, da, db}:
      holds_of_eq(1n+m, f, AAnd{a, b}, eq, B.AndIntro{h_omega_sound(1n+m, a, da), h_omega_sound(1n+m, b, db)})
    case 1n+m DSNotAndL{a, b, eq, da}:
      holds_of_eq(1n+m, f, ANot{AAnd{a, b}}, eq, hab => holds.andL(1n+m, a, b, h_omega_sound(1n+m, ANot{a}, da), hab))
    case 1n+m DSNotAndR{a, b, eq, db}:
      holds_of_eq(1n+m, f, ANot{AAnd{a, b}}, eq, hab => holds.andR(1n+m, a, b, h_omega_sound(1n+m, ANot{b}, db), hab))
    case 1n+m DSOmega{p, eq, all}:
      holds_of_eq(1n+m, f, AAll{p}, eq, k => h_omega_sound(m, p(k), all(k)))
    case 1n+m DSNotAll{p, +k, eq, wit}:
      holds_of_eq(1n+m, f, ANot{AAll{p}}, eq, hall => holds_not_equiv(m, p(k), h_omega_sound(m, ShellFormula.not(m, p(k)), wit))(hall(k)))

law h_omega_consistent:
  B.Not(Derives(0n, BAtom{False{}}))

def h_omega_consistent():
  d => B.Bool.false_ne_true(h_omega_sound(0n, BAtom{False{}}, d))

def h_omega_atom_complete(b: Bool) -> B.POr<&1, &1, Derives(0n, BAtom{b}), Derives(0n, BNot{BAtom{b}})>:
  match b:
    case True{}:
      B.OrL{DBAtomTrue{{==}}}
    case False{}:
      B.OrR{DBNotFalse{{==}}}

def h_omega_atom_of_true(b: Bool, h: {b == True{} : Bool}) -> Derives(0n, BAtom{b}):
  match b h:
    case True{} h:
      DBAtomTrue{{==}}
    case False{} h:
      B.Empty.elim(Derives(0n, BAtom{False{}}), B.Bool.false_ne_true(h))

def h_omega_atom_of_false(b: Bool, h: B.Not({b == True{} : Bool})) -> Derives(0n, BNot{BAtom{b}}):
  match b h:
    case True{} h:
      B.Empty.elim(Derives(0n, BNot{BAtom{True{}}}), h({==}))
    case False{} h:
      DBNotFalse{{==}}

def Pi1(P: Nat -> Bool) -> ShellFormula(1n):
  AAll{k => BAtom{P(k)}}

def h_omega_pi1_positive_complete(~P: Nat -> Bool, h: @k: Nat -> {P(k) == True{} : Bool}) -> Derives(1n, Pi1(P)):
  DSOmega{k => BAtom{P(k)}, {==}, +k => h_omega_atom_of_true(P(k), h(k))}

def ArithStep.not_all_p(f: ArithStep<BoolFormula>) -> Nat -> BoolFormula:
  match f:
    case ANot{AAll{p}}:
      p
    case _:
      _ => BAtom{True{}}

def ArithStep.is_not_all_type(f: ArithStep<BoolFormula>) -> Type:
  match f:
    case ANot{AAll{_}}:
      Unit
    case _:
      Empty

def ArithStep.not_all_ne_lift(-p: Nat -> BoolFormula, -x: BoolFormula, eq: {ANot{AAll{p}} == ALift{x} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_ne_not_lift(-p: Nat -> BoolFormula, -x: BoolFormula, eq: {ANot{AAll{p}} == ANot{ALift{x}} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_ne_dneg(-p: Nat -> BoolFormula, -g: ArithStep<BoolFormula>, eq: {ANot{AAll{p}} == ANot{ANot{g}} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_ne_and(-p: Nat -> BoolFormula, -a: ArithStep<BoolFormula>, -b: ArithStep<BoolFormula>, eq: {ANot{AAll{p}} == AAnd{a, b} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_ne_not_and(-p: Nat -> BoolFormula, -a: ArithStep<BoolFormula>, -b: ArithStep<BoolFormula>, eq: {ANot{AAll{p}} == ANot{AAnd{a, b}} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_ne_all(-p: Nat -> BoolFormula, -q: Nat -> BoolFormula, eq: {ANot{AAll{p}} == AAll{q} : ArithStep<BoolFormula>}) -> Empty:
  %eq : ArithStep.is_not_all_type(_)
  Unit{}

def ArithStep.not_all_inj(-p: Nat -> BoolFormula, -q: Nat -> BoolFormula, eq: {ANot{AAll{p}} == ANot{AAll{q}} : ArithStep<BoolFormula>}) -> {p == q : Nat -> BoolFormula}:
  Equal.cong(ArithStep<BoolFormula>, Nat -> BoolFormula, ArithStep.not_all_p, ANot{AAll{p}}, ANot{AAll{q}}, eq)

def bool_false_of_not_true(b: Bool, h: B.Not({b == True{} : Bool})) -> {b == False{} : Bool}:
  match b h:
    case True{} h:
      B.Empty.elim({True{} == False{} : Bool}, h({==}))
    case False{} h:
      {==}

def h_omega_invert_not_pi1(~P: Nat -> Bool, d: Derives(1n, ANot{Pi1(P)})) ->
  B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>:
  match d:
    case DSLift{x, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_lift(k => BAtom{P(k)}, x, eq))
    case DSNotLift{x, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_not_lift(k => BAtom{P(k)}, x, eq))
    case DSDoubleNeg{g, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_dneg(k => BAtom{P(k)}, g, eq))
    case DSAnd{a, b, eq, _, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_and(k => BAtom{P(k)}, a, b, eq))
    case DSNotAndL{a, b, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_not_and(k => BAtom{P(k)}, a, b, eq))
    case DSNotAndR{a, b, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_not_and(k => BAtom{P(k)}, a, b, eq))
    case DSOmega{q, eq, _}:
      B.Empty.elim(B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>, ArithStep.not_all_ne_all(k => BAtom{P(k)}, q, eq))
    case DSNotAll{q, +k, eq, wit}:
      eq_pq = ArithStep.not_all_inj(k => BAtom{P(k)}, q, eq)
      h_nq = h_omega_sound(0n, BNot{q(k)}, wit)
      h_np = B.Eq.subst(Nat -> BoolFormula, fn => B.Not(Holds(0n, fn(k))), q, k => BAtom{P(k)}, Equal.sym(Nat -> BoolFormula, k => BAtom{P(k)}, q, eq_pq), h_nq)
      h_false = bool_false_of_not_true(P(k), h_np)
      B.ExIntro{k, h_false}

def LPO_at(P: Nat -> Bool) -> Type:
  B.POr<&1, &2, @k: Nat -> {P(k) == True{} : Bool}, B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>>

def h_omega_pi1_neg_complete_to_lpo(~P: Nat -> Bool,
  hComp: B.POr<&1, &1, Derives(1n, Pi1(P)), Derives(1n, ANot{Pi1(P)})>) -> LPO_at(P):
  match hComp:
    case B.OrL{dAll}:
      B.OrL{h_omega_sound(1n, Pi1(P), dAll)}
    case B.OrR{dNotAll}:
      B.OrR{h_omega_invert_not_pi1(~P, dNotAll)}

def lpo_to_h_omega_pi1_neg_complete(~P: Nat -> Bool, hLpo: LPO_at(P)) ->
  B.POr<&1, &1, Derives(1n, Pi1(P)), Derives(1n, ANot{Pi1(P)})>:
  match hLpo:
    case B.OrL{hAll}:
      B.OrL{h_omega_pi1_positive_complete(~P, hAll)}
    case B.OrR{B.ExIntro{+k, hFalse}}:
      B.OrR{DSNotAll{j => BAtom{P(j)}, k, {==}, h_omega_atom_of_false(P(k), hT => B.Bool.true_ne_false(Equal.trans(Bool, True{}, P(k), False{}, Equal.sym(Bool, P(k), True{}, hT), hFalse)))}}

def Markov_at(P: Nat -> Bool) -> Type:
  B.Not(@k: Nat -> {P(k) == True{} : Bool}) -> B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>

def h_omega_neg_pi1_complete_to_markov(~P: Nat -> Bool,
  hComp: B.Not(@k: Nat -> {P(k) == True{} : Bool}) -> Derives(1n, ANot{Pi1(P)})) -> Markov_at(P):
  hNotAll => h_omega_invert_not_pi1(~P, hComp(hNotAll))

def markov_to_h_omega_neg_pi1_complete.go(~P: Nat -> Bool, wit: B.PEx<&2, &2, Nat, k => {P(k) == False{} : Bool}>) -> Derives(1n, ANot{Pi1(P)}):
  match wit:
    case B.ExIntro{+k, hFalse}:
      DSNotAll{j => BAtom{P(j)}, k, {==}, h_omega_atom_of_false(P(k), hT => B.Bool.true_ne_false(Equal.trans(Bool, True{}, P(k), False{}, Equal.sym(Bool, P(k), True{}, hT), hFalse)))}

def markov_to_h_omega_neg_pi1_complete(~P: Nat -> Bool, hMP: Markov_at(P)) ->
  (B.Not(@k: Nat -> {P(k) == True{} : Bool}) -> Derives(1n, ANot{Pi1(P)})):
  hNotAll => markov_to_h_omega_neg_pi1_complete.go(~P, hMP(hNotAll))

# ----------------------------------------------------------------------------
# 5. Quantitative, Variable-Prime & Harmonic Escape + Witness-Depth Separation
# ----------------------------------------------------------------------------

def Pos.bitlen(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      1n
    case B.P0{q}:
      1n+Pos.bitlen(q)
    case B.PI{q}:
      1n+Pos.bitlen(q)

def Pos.pow2(k: Nat) -> B.Pos:
  match k:
    case 0n:
      B.P1{}
    case 1n+r:
      B.P0{Pos.pow2(r)}

def Pos.pow4(m: Nat) -> B.Pos:
  match m:
    case 0n:
      B.P1{}
    case 1n+r:
      B.P0{B.P0{Pos.pow4(r)}}

def Pos.lt_pow2_bitlen.p0(+q: B.Pos, ih: B.Pos.lt(q, Pos.pow2(Pos.bitlen(q)))) -> B.Pos.lt(B.P0{q}, B.P0{Pos.pow2(Pos.bitlen(q))}):
  match ih:
    case B.ExIntro{k, eq}:
      B.ExIntro{B.P0{k}, Equal.cong(B.Pos, B.Pos, r => B.P0{r}, B.Pos.add(q, k), Pos.pow2(Pos.bitlen(q)), eq)}

def Pos.lt_pow2_bitlen.pi(+q: B.Pos, ih: B.Pos.lt(q, Pos.pow2(Pos.bitlen(q)))) -> B.Pos.lt(B.PI{q}, B.P0{Pos.pow2(Pos.bitlen(q))}):
  match ih:
    case B.ExIntro{+k, eq}:
      e1 = B.Pos.add_pi_pred_double(q, k)
      e2 = Equal.cong(B.Pos, B.Pos, r => B.P0{r}, B.Pos.add(q, k), Pos.pow2(Pos.bitlen(q)), eq)
      B.ExIntro{B.Pos.pred_double(k), Equal.trans(B.Pos, B.Pos.add(B.PI{q}, B.Pos.pred_double(k)), B.P0{B.Pos.add(q, k)}, B.P0{Pos.pow2(Pos.bitlen(q))}, e1, e2)}

def Pos.lt_pow2_bitlen(+p: B.Pos) -> B.Pos.lt(p, Pos.pow2(Pos.bitlen(p))):
  match p:
    case B.P1{}:
      B.ExIntro{B.P1{}, {==}}
    case B.P0{q}:
      Pos.lt_pow2_bitlen.p0(q, Pos.lt_pow2_bitlen(q))
    case B.PI{q}:
      Pos.lt_pow2_bitlen.pi(q, Pos.lt_pow2_bitlen(q))

def Pos.one_le(+n: B.Pos) -> B.BNat.le(B.BP{B.P1{}}, B.BP{n}):
  match n:
    case B.P1{}:
      B.BNat.le_refl(B.BP{B.P1{}})
    case B.P0{q}:
      B.ExIntro{B.BP{B.Pos.pred_double(q)}, Equal.cong(B.Pos, B.BNat, r => B.BP{r}, B.Pos.succ(B.Pos.pred_double(q)), B.P0{q}, B.Pos.succ_pred_double(q))}
    case B.PI{q}:
      B.ExIntro{B.BP{B.P0{q}}, {==}}

def Q.pow(+r: B.Q, k: Nat) -> B.Q:
  match k:
    case 0n:
      B.Q.one()
    case 1n+m:
      B.Q.mul(r, Q.pow(r, m))

def Q.half_pow(k: Nat) -> B.Q:
  B.Q{B.Z.one(), Pos.pow2(k)}

def Q.pow_nonneg(+r: B.Q, +hr: B.Q.nonneg(r), +k: Nat) -> B.Q.nonneg(Q.pow(r, k)):
  match k:
    case 0n:
      B.Q.nonneg_one()
    case 1n+m:
      B.Q.mul_nonneg(r, Q.pow(r, m), hr, Q.pow_nonneg(r, hr, m))

def Q.pow_mono(+r: B.Q, +s: B.Q, +hr: B.Q.nonneg(r), +hrs: B.Q.le(r, s), +k: Nat) -> B.Q.le(Q.pow(r, k), Q.pow(s, k)):
  match k:
    case 0n:
      B.Q.le_refl(B.Q.one())
    case 1n+m:
      hs = B.Q.le_trans(B.Q.zero(), r, s, hr, hrs)
      h1 = B.Q.le_mul_nonneg(r, s, Q.pow(r, m), hrs, Q.pow_nonneg(r, hr, m))
      h2 = B.Q.le_mul_nonneg(Q.pow(r, m), Q.pow(s, m), s, Q.pow_mono(r, s, hr, hrs, m), hs)
      h2_comm = B.Q.le_rw(B.Q.mul(Q.pow(r, m), s), B.Q.mul(s, Q.pow(r, m)), B.Q.mul(Q.pow(s, m), s), B.Q.mul(s, Q.pow(s, m)),
        B.Q.mul_comm(Q.pow(r, m), s), B.Q.mul_comm(Q.pow(s, m), s), h2)
      B.Q.le_trans(B.Q.mul(r, Q.pow(r, m)), B.Q.mul(s, Q.pow(r, m)), B.Q.mul(s, Q.pow(s, m)), h1, h2_comm)

def Q.half_pow_eq_pow(+k: Nat) -> B.Q.eq(Q.half_pow(k), Q.pow(B.Q.half(), k)):
  match k:
    case 0n:
      B.Q.eq_refl(B.Q.one())
    case 1n+m:
      ih = Q.half_pow_eq_pow(m)
      B.Q.mul_congr_r(B.Q.half(), Q.half_pow(m), Q.pow(B.Q.half(), m), ih)

def Q.half_pow_lt_posq(+p: B.PosQ) -> B.Q.lt(Q.half_pow(Pos.bitlen(B.PosQ.den(p))), B.Q.of_posq(p)):
  match p:
    case B.PosQ{+n, +d}:
      h_lt_d = B.Pos.lt_to_bnat_lt(d, Pos.pow2(Pos.bitlen(d)), Pos.lt_pow2_bitlen(d))
      h_le_nd = B.BNat.le_mul_r(B.BP{B.P1{}}, B.BP{n}, B.BP{Pos.pow2(Pos.bitlen(d))}, Pos.one_le(n))
      h_lt_core = B.BNat.le_trans(B.BNat.succ(B.BP{d}), B.BP{Pos.pow2(Pos.bitlen(d))}, B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))}, h_lt_d, h_le_nd)
      B.BNat.lt_rw(B.BP{d}, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))}, B.BNat.add(B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))}, B.BZ{}),
        Equal.sym(B.BNat, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{d}, B.BNat.add_zero_r(B.BP{d})),
        Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))}, B.BZ{}), B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))}, B.BNat.add_zero_r(B.BP{B.Pos.mul(n, Pos.pow2(Pos.bitlen(d)))})),
        h_lt_core)

def Q.contraction_shell_witness.go(+r: B.Q, +hr0: B.Q.nonneg(r), +hr_half: B.Q.le(r, B.Q.half()), +x: B.Q,
  w: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), x)>) ->
  B.PEx<&2, &2, Nat, k => B.Q.lt(Q.pow(r, k), x)>:
  match w:
    case B.ExIntro{+p, eq_px}:
      +k = Pos.bitlen(B.PosQ.den(p))
      h1 = Q.pow_mono(r, B.Q.half(), hr0, hr_half, k)
      h2 = B.Q.le_rw(Q.pow(r, k), Q.pow(r, k), Q.pow(B.Q.half(), k), Q.half_pow(k),
        B.Q.eq_refl(Q.pow(r, k)), B.Q.eq_sym(Q.half_pow(k), Q.pow(B.Q.half(), k), Q.half_pow_eq_pow(k)), h1)
      h3 = Q.half_pow_lt_posq(p)
      h4 = B.Q.lt_rw(Q.half_pow(k), Q.half_pow(k), B.Q.of_posq(p), x, B.Q.eq_refl(Q.half_pow(k)), eq_px, h3)
      B.ExIntro{k, B.Q.le_lt_trans(Q.pow(r, k), Q.half_pow(k), x, h2, h4)}

def Q.contraction_shell_witness(+r: B.Q, +hr0: B.Q.nonneg(r), +hr_half: B.Q.le(r, B.Q.half()), +x: B.Q, hx: B.Q.pos(x)) ->
  B.PEx<&2, &2, Nat, k => B.Q.lt(Q.pow(r, k), x)>:
  Q.contraction_shell_witness.go(r, hr0, hr_half, x, B.Q.pos_of_qpos(x, hx))

def quantitative_refute_pos.go(+r: B.Q, +x: B.Q, hBound: @k: Nat -> B.Q.le(x, Q.pow(r, k)),
  wit: B.PEx<&2, &2, Nat, k => B.Q.lt(Q.pow(r, k), x)>) -> Empty:
  match wit:
    case B.ExIntro{+k, hlt}:
      B.Q.lt_not_le(Q.pow(r, k), x, hlt, hBound(k))

def quantitative_shell_deduces_zero.go(+r: B.Q, +hr0: B.Q.nonneg(r), +hr_half: B.Q.le(r, B.Q.half()),
  +d: B.Q, hBound: @k: Nat -> B.Q.le(B.Q.sq(d), Q.pow(r, k)),
  t: B.POr<&2, &2, B.Q.lt(d, B.Q.zero()), B.POr<&2, &2, B.Q.eq(d, B.Q.zero()), B.Q.lt(B.Q.zero(), d)>>) ->
  B.Q.eq(d, B.Q.zero()):
  match t:
    case B.OrL{hNeg}:
      hPosNeg = B.Q.pos_of_neg_lt(d, hNeg)
      hPosSqNeg = B.Q.pos_sq(B.Q.neg(d), hPosNeg)
      hPosSq = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(B.Q.neg(d)), B.Q.sq(d),
        B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(d, d), hPosSqNeg)
      B.Empty.elim(B.Q.eq(d, B.Q.zero()), quantitative_refute_pos.go(r, B.Q.sq(d), hBound, Q.contraction_shell_witness(r, hr0, hr_half, B.Q.sq(d), hPosSq)))
    case B.OrR{t2}:
      match t2:
        case B.OrL{hZero}:
          hZero
        case B.OrR{hPos}:
          hPosSq = B.Q.pos_sq(d, hPos)
          B.Empty.elim(B.Q.eq(d, B.Q.zero()), quantitative_refute_pos.go(r, B.Q.sq(d), hBound, Q.contraction_shell_witness(r, hr0, hr_half, B.Q.sq(d), hPosSq)))

law quantitative_shell_deduces_zero:
  for +r: B.Q
  for +hr0: B.Q.nonneg(r)
  for +hr_half: B.Q.le(r, B.Q.half())
  for +d: B.Q
  for hBound: @k: Nat -> B.Q.le(B.Q.sq(d), Q.pow(r, k))
  B.Q.eq(d, B.Q.zero())

def quantitative_shell_deduces_zero(r, hr0, hr_half, d, hBound):
  quantitative_shell_deduces_zero.go(r, hr0, hr_half, d, hBound, B.Q.tri(d, B.Q.zero()))

law hurwitz_t3_t5_shell_deduces_zero:
  for +d: B.Q
  for hBound: @k: Nat -> B.Q.le(B.Q.sq(d), Q.pow(G.qFortyFifth(), k))
  B.Q.eq(d, B.Q.zero())

def hurwitz_t3_t5_shell_deduces_zero(d, hBound):
  quantitative_shell_deduces_zero(G.qFortyFifth(), B.Q.le_of_dec(B.Q.zero(), G.qFortyFifth(), {==}), B.Q.le_of_dec(G.qFortyFifth(), B.Q.half(), {==}), d, hBound)

# Non-Periodic Variable-Shell Euler Product Escape from LPO/Markov!
def shell_prod(~rates: Nat -> B.Q, +k: Nat) -> B.Q:
  match k:
    case 0n:
      B.Q.one()
    case 1n+m:
      B.Q.mul(rates(m), shell_prod(~rates, m))

def shell_prod_nonneg(~rates: Nat -> B.Q, ~hr0: @i: Nat -> B.Q.nonneg(rates(i)), +k: Nat) -> B.Q.nonneg(shell_prod(~rates, k)):
  match k:
    case 0n:
      B.Q.nonneg_one()
    case 1n+m:
      B.Q.mul_nonneg(rates(m), shell_prod(~rates, m), hr0(m), shell_prod_nonneg(~rates, ~hr0, m))

def shell_prod_le_half_pow(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +k: Nat) -> B.Q.le(shell_prod(~rates, k), Q.pow(B.Q.half(), k)):
  match k:
    case 0n:
      B.Q.le_refl(B.Q.one())
    case 1n+m:
      h1 = B.Q.le_mul_nonneg(rates(m), B.Q.half(), shell_prod(~rates, m), hr_half(m), shell_prod_nonneg(~rates, ~hr0, m))
      h2 = B.Q.le_mul_nonneg(shell_prod(~rates, m), Q.pow(B.Q.half(), m), B.Q.half(), shell_prod_le_half_pow(~rates, ~hr0, ~hr_half, m), B.Q.nonneg_half())
      h2_comm = B.Q.le_rw(
        B.Q.mul(shell_prod(~rates, m), B.Q.half()), B.Q.mul(B.Q.half(), shell_prod(~rates, m)),
        B.Q.mul(Q.pow(B.Q.half(), m), B.Q.half()), B.Q.mul(B.Q.half(), Q.pow(B.Q.half(), m)),
        B.Q.mul_comm(shell_prod(~rates, m), B.Q.half()),
        B.Q.mul_comm(Q.pow(B.Q.half(), m), B.Q.half()), h2)
      B.Q.le_trans(B.Q.mul(rates(m), shell_prod(~rates, m)), B.Q.mul(B.Q.half(), shell_prod(~rates, m)), B.Q.mul(B.Q.half(), Q.pow(B.Q.half(), m)), h1, h2_comm)

def variable_shell_deduces_zero(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +d: B.Q,
  hBound: @k: Nat -> B.Q.le(B.Q.sq(d), shell_prod(~rates, k))) -> B.Q.eq(d, B.Q.zero()):
  quantitative_shell_deduces_zero(
    B.Q.half(), B.Q.nonneg_half(), B.Q.le_refl(B.Q.half()), d,
    +k => B.Q.le_trans(B.Q.sq(d), shell_prod(~rates, k), Q.pow(B.Q.half(), k), hBound(k), shell_prod_le_half_pow(~rates, ~hr0, ~hr_half, k)))

# Massless Harmonic Decay (`1 / (k + 1)`) & Exact Exponential Witness-Depth Separation!
def harmonic_bound(k: B.Pos) -> B.Q:
  B.Q{B.Z.one(), B.Pos.succ(k)}

def harmonic_lt_posq(+p: B.PosQ) -> B.Q.lt(harmonic_bound(B.PosQ.den(p)), B.Q.of_posq(p)):
  match p:
    case B.PosQ{+n, +d}:
      h_lt_d = B.Pos.lt_to_bnat_lt(d, B.Pos.succ(d), B.ExIntro{B.P1{}, B.Pos.add_one_r(d)})
      h_le_nd = B.BNat.le_mul_r(B.BP{B.P1{}}, B.BP{n}, B.BP{B.Pos.succ(d)}, Pos.one_le(n))
      h_lt_core = B.BNat.le_trans(B.BNat.succ(B.BP{d}), B.BP{B.Pos.succ(d)}, B.BP{B.Pos.mul(n, B.Pos.succ(d))}, h_lt_d, h_le_nd)
      B.BNat.lt_rw(B.BP{d}, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BNat.add(B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BZ{}),
        Equal.sym(B.BNat, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{d}, B.BNat.add_zero_r(B.BP{d})),
        Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BZ{}), B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BNat.add_zero_r(B.BP{B.Pos.mul(n, B.Pos.succ(d))})),
        h_lt_core)

def harmonic_refute_pos.go(+x: B.Q, hBound: @k: B.Pos -> B.Q.le(x, harmonic_bound(k)),
  w: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), x)>) -> Empty:
  match w:
    case B.ExIntro{+p, eq_px}:
      hlt = B.Q.lt_rw(harmonic_bound(B.PosQ.den(p)), harmonic_bound(B.PosQ.den(p)), B.Q.of_posq(p), x,
        B.Q.eq_refl(harmonic_bound(B.PosQ.den(p))), eq_px, harmonic_lt_posq(p))
      B.Q.lt_not_le(harmonic_bound(B.PosQ.den(p)), x, hlt, hBound(B.PosQ.den(p)))

def harmonic_shell_deduces_zero.go(+d: B.Q, hBound: @k: B.Pos -> B.Q.le(B.Q.sq(d), harmonic_bound(k)),
  t: B.POr<&2, &2, B.Q.lt(d, B.Q.zero()), B.POr<&2, &2, B.Q.eq(d, B.Q.zero()), B.Q.lt(B.Q.zero(), d)>>) -> B.Q.eq(d, B.Q.zero()):
  match t:
    case B.OrL{hNeg}:
      hPosSqNeg = B.Q.pos_sq(B.Q.neg(d), B.Q.pos_of_neg_lt(d, hNeg))
      hPosSq = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(B.Q.neg(d)), B.Q.sq(d),
        B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(d, d), hPosSqNeg)
      B.Empty.elim(B.Q.eq(d, B.Q.zero()), harmonic_refute_pos.go(B.Q.sq(d), hBound, B.Q.pos_of_qpos(B.Q.sq(d), hPosSq)))
    case B.OrR{t2}:
      match t2:
        case B.OrL{hZero}:
          hZero
        case B.OrR{hPos}:
          B.Empty.elim(B.Q.eq(d, B.Q.zero()), harmonic_refute_pos.go(B.Q.sq(d), hBound, B.Q.pos_of_qpos(B.Q.sq(d), B.Q.pos_sq(d, hPos))))

law harmonic_shell_deduces_zero:
  for +d: B.Q
  for hBound: @k: B.Pos -> B.Q.le(B.Q.sq(d), harmonic_bound(k))
  B.Q.eq(d, B.Q.zero())

def harmonic_shell_deduces_zero(d, hBound):
  harmonic_shell_deduces_zero.go(d, hBound, B.Q.tri(d, B.Q.zero()))

def Pos.pow2_mul_pow2(+m: Nat) -> {B.Pos.mul(Pos.pow2(m), Pos.pow2(m)) == Pos.pow4(m) : B.Pos}:
  match m:
    case 0n:
      {==}
    case 1n+r:
      e1 = B.Pos.mul_double_r(Pos.pow2(r), Pos.pow2(r))
      e2 = Equal.cong(B.Pos, B.Pos, x => B.P0{x}, B.Pos.mul(Pos.pow2(r), Pos.pow2(r)), Pos.pow4(r), Pos.pow2_mul_pow2(r))
      Equal.cong(B.Pos, B.Pos, x => B.P0{x}, B.Pos.mul(Pos.pow2(r), B.P0{Pos.pow2(r)}), B.P0{Pos.pow4(r)},
        Equal.trans(B.Pos, B.Pos.mul(Pos.pow2(r), B.P0{Pos.pow2(r)}), B.P0{B.Pos.mul(Pos.pow2(r), Pos.pow2(r))}, B.P0{Pos.pow4(r)}, e1, e2))

def Pos.bitlen_pow4(+m: Nat) -> {Pos.bitlen(Pos.pow4(m)) == Nat.add(1n, Nat.add(m, m)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+r:
      e_ih = Pos.bitlen_pow4(r)
      e_lhs = Equal.cong(Nat, Nat, x => 2n+x, Pos.bitlen(Pos.pow4(r)), 1n+Nat.add(r, r), e_ih)
      e_rhs = Equal.cong(Nat, Nat, x => 2n+x, Nat.add(r, 1n+r), 1n+Nat.add(r, r), Nat.add_succ_r(r, r))
      Equal.trans(Nat, 2n+Pos.bitlen(Pos.pow4(r)), 3n+Nat.add(r, r), 2n+Nat.add(r, 1n+r), e_lhs, Equal.sym(Nat, 2n+Nat.add(r, 1n+r), 3n+Nat.add(r, r), e_rhs))

def gap_refutes_dyadic_at_2m_plus_1(+m: Nat) -> B.Q.lt(Q.half_pow(Nat.add(1n, Nat.add(m, m))), B.Q.sq(Q.half_pow(m))):
  h_pow4 = Q.half_pow_lt_posq(B.PosQ{B.P1{}, Pos.pow4(m)})
  eq_k = Equal.cong(Nat, B.Q, k => Q.half_pow(k), Pos.bitlen(Pos.pow4(m)), Nat.add(1n, Nat.add(m, m)), Pos.bitlen_pow4(m))
  h1 = B.Eq.subst(B.Q, x => B.Q.lt(x, B.Q{B.Z.one(), Pos.pow4(m)}), Q.half_pow(Pos.bitlen(Pos.pow4(m))), Q.half_pow(Nat.add(1n, Nat.add(m, m))), eq_k, h_pow4)
  eq_sq = Equal.cong(B.Pos, B.Q, den => B.Q{B.Z.one(), den}, Pos.pow4(m), B.Pos.mul(Pos.pow2(m), Pos.pow2(m)),
    Equal.sym(B.Pos, B.Pos.mul(Pos.pow2(m), Pos.pow2(m)), Pos.pow4(m), Pos.pow2_mul_pow2(m)))
  B.Eq.subst(B.Q, y => B.Q.lt(Q.half_pow(Nat.add(1n, Nat.add(m, m))), y), B.Q{B.Z.one(), Pos.pow4(m)}, B.Q.sq(Q.half_pow(m)), eq_sq, h1)

def harmonic_cannot_refute_before_4powm(+m: Nat, +k: B.Pos, hSmall: B.Pos.lt(k, Pos.pow4(m))) ->
  B.Q.le(B.Q.sq(Q.half_pow(m)), harmonic_bound(k)):
  h_le = B.Pos.lt_to_bnat_lt(k, Pos.pow4(m), hSmall)
  h_qle = B.BNat.le_rw(B.BP{B.Pos.succ(k)}, B.BNat.add(B.BP{B.Pos.succ(k)}, B.BZ{}), B.BP{Pos.pow4(m)}, B.BNat.add(B.BP{Pos.pow4(m)}, B.BZ{}),
    Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.succ(k)}, B.BZ{}), B.BP{B.Pos.succ(k)}, B.BNat.add_zero_r(B.BP{B.Pos.succ(k)})),
    Equal.sym(B.BNat, B.BNat.add(B.BP{Pos.pow4(m)}, B.BZ{}), B.BP{Pos.pow4(m)}, B.BNat.add_zero_r(B.BP{Pos.pow4(m)})),
    h_le)
  eq_sq = Equal.cong(B.Pos, B.Q, den => B.Q{B.Z.one(), den}, Pos.pow4(m), B.Pos.mul(Pos.pow2(m), Pos.pow2(m)),
    Equal.sym(B.Pos, B.Pos.mul(Pos.pow2(m), Pos.pow2(m)), Pos.pow4(m), Pos.pow2_mul_pow2(m)))
  B.Eq.subst(B.Q, y => B.Q.le(y, harmonic_bound(k)), B.Q{B.Z.one(), Pos.pow4(m)}, B.Q.sq(Q.half_pow(m)), eq_sq, h_qle)

# ----------------------------------------------------------------------------
# 6. Exact `Π^0_2` Anti-Boredom Hierarchy (Halting = Period-1 Boredom)
# ----------------------------------------------------------------------------

def EventuallyPeriodic(f: Nat -> Nat) -> Type:
  B.PEx<&2, &1, Nat, start => B.PEx<&2, &1, Nat, p0 => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat}>>

def Halts(f: Nat -> Nat) -> Type:
  B.PEx<&2, &1, Nat, start => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n)) == f(Nat.add(start, t)) : Nat}>

def AntiBored(f: Nat -> Nat) -> Type:
  @start: Nat -> @p0: Nat -> B.PEx<&2, &1, Nat, t => B.Not({f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat})>

def halts_is_period_one_boredom(~f: Nat -> Nat, hHalt: Halts(f)) -> EventuallyPeriodic(f):
  match hHalt:
    case B.ExIntro{start, hConst}:
      B.ExIntro{start, B.ExIntro{0n, hConst}}

def anti_bored_refutes_periodic.step(~f: Nat -> Nat, +start: Nat, +p0: Nat,
  hLoop: @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat},
  wit: B.PEx<&2, &1, Nat, t => B.Not({f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat})>) -> Empty:
  match wit:
    case B.ExIntro{+t, hNe}:
      hNe(hLoop(t))

def anti_bored_refutes_periodic.go(~f: Nat -> Nat, hAB: AntiBored(f), +start: Nat,
  hp: B.PEx<&2, &1, Nat, p0 => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat}>) -> Empty:
  match hp:
    case B.ExIntro{+p0, hLoop}:
      anti_bored_refutes_periodic.step(~f, start, p0, hLoop, hAB(start, p0))

def anti_bored_refutes_periodic.unpack(~f: Nat -> Nat, hAB: AntiBored(f), hPer: EventuallyPeriodic(f)) -> Empty:
  match hPer:
    case B.ExIntro{+start, hp}:
      anti_bored_refutes_periodic.go(~f, hAB, start, hp)

def anti_bored_refutes_periodic(~f: Nat -> Nat, hAB: AntiBored(f)) -> B.Not(EventuallyPeriodic(f)):
  hPer => anti_bored_refutes_periodic.unpack(~f, hAB, hPer)

def anti_bored_implies_non_halting(~f: Nat -> Nat, hAB: AntiBored(f)) -> B.Not(Halts(f)):
  hHalt => anti_bored_refutes_periodic(~f, hAB)(halts_is_period_one_boredom(~f, hHalt))

# ----------------------------------------------------------------------------
# 7. Old `EquiCat` Countermodels & `ProofEconomy` Category-Formation Engine
# ----------------------------------------------------------------------------

def deadRockCat() -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj,
    _ => Unit,
    _ => _ => B.Q.zero(),
    _ => _ => B.Q.nonneg_zero(),
    _ => _ => Unit,
    _ => _ => _ => s => s,
    _ => Unit{},
    _ => _ => _ => _ => _ => Unit{},
    _ => _ => {==},
    _ => _ => _ => _ => _ => _ => {==},
    _ => _ => _ => _ => B.Q.le_refl(B.Q.zero())
  }

type LoopHom is Data:
  LId{}
  LFlip{}

def loop_apply(f: LoopHom, b: Bool) -> Bool:
  match f:
    case LId{}: b
    case LFlip{}: Bool.not(b)

def loop_comp(g: LoopHom, f: LoopHom) -> LoopHom:
  match g f:
    case LId{} f: f
    case LFlip{} LId{}: LFlip{}
    case LFlip{} LFlip{}: LId{}

def loop_comp_apply(g: LoopHom, f: LoopHom, b: Bool) -> {loop_apply(loop_comp(g, f), b) == loop_apply(g, loop_apply(f, b)) : Bool}:
  match g f b:
    case LId{} LId{} True{}: {==}
    case LId{} LId{} False{}: {==}
    case LId{} LFlip{} True{}: {==}
    case LId{} LFlip{} False{}: {==}
    case LFlip{} LId{} True{}: {==}
    case LFlip{} LId{} False{}: {==}
    case LFlip{} LFlip{} True{}: {==}
    case LFlip{} LFlip{} False{}: {==}

def cyclicLoopCat() -> EC.EquiCat:
  EC.EquiCat{
    EC.OneObj,
    _ => Bool,
    _ => _ => B.Q.one(),
    _ => _ => B.Q.nonneg_one(),
    _ => _ => LoopHom,
    _ => _ => f => b => loop_apply(f, b),
    _ => LId{},
    _ => _ => _ => g => f => loop_comp(g, f),
    _ => _ => {==},
    _ => _ => _ => g => f => b => loop_comp_apply(g, f, b),
    _ => _ => _ => _ => B.Q.le_refl(B.Q.one())
  }

def bool_not_not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cyclicLoop_flip_is_iso() -> EC.EquiIso<cyclicLoopCat(), EC.Star{}, EC.Star{}>:
  EC.EquiIso{LFlip{}, LFlip{}, b => bool_not_not(b), b => bool_not_not(b)}

def linear_budget(+m: Nat) -> Nat:
  Nat.add(Nat.mul(m, 4n), 4n)

def cat_depth(+m: Nat) -> Nat:
  Nat.add(1n, Nat.add(m, m))

def cat_depth_within_budget(+m: Nat) -> Nat.le(cat_depth(m), linear_budget(m)):
  match m:
    case 0n:
      B.ExIntro{3n, {==}}
    case 1n+r:
      ih = cat_depth_within_budget(r)
      e_cat = Equal.cong(Nat, Nat, t => 2n+t, Nat.add(r, 1n+r), 1n+Nat.add(r, r), Nat.add_succ_r(r, r))
      e_bud = Nat.add_assoc(4n, Nat.mul(r, 4n), 4n)
      h_step = Nat.le_add_le(2n, 4n, cat_depth(r), linear_budget(r), B.ExIntro{2n, {==}}, ih)
      B.Eq.subst(Nat, x => Nat.le(x, linear_budget(1n+r)), 2n+cat_depth(r), cat_depth(1n+r), Equal.sym(Nat, cat_depth(1n+r), 2n+cat_depth(r), e_cat),
        B.Eq.subst(Nat, y => Nat.le(2n+cat_depth(r), y), 4n+linear_budget(r), linear_budget(1n+r), Equal.sym(Nat, linear_budget(1n+r), 4n+linear_budget(r), e_bud), h_step))

def linear_budget_succ_le_4x(+n: Nat) -> Nat.le(1n+linear_budget(1n+n), Nat.mul(4n, 1n+linear_budget(n))):
  +bn = linear_budget(n)
  e_lhs = Equal.cong(Nat, Nat, t => 1n+t, linear_budget(1n+n), 4n+bn, Nat.add_assoc(4n, Nat.mul(n, 4n), 4n))
  h_4_le_bn = {B.ExIntro{Nat.mul(n, 4n), Nat.add_comm(4n, Nat.mul(n, 4n))} : Nat.le(4n, bn)}
  h_5_le_1bn = Nat.le_add_le(1n, 1n, 4n, bn, Nat.le_refl(1n), h_4_le_bn)
  h_bn_le_1bn = {B.ExIntro{1n, Equal.trans(Nat, Nat.add(bn, 1n), 1n+Nat.add(bn, 0n), 1n+bn, Nat.add_succ_r(bn, 0n), Equal.cong(Nat, Nat, t => 1n+t, Nat.add(bn, 0n), bn, Nat.add_zero_r(bn)))} : Nat.le(bn, 1n+bn)}
  h_sum2 = Nat.le_add_le(5n, 1n+bn, bn, 1n+bn, h_5_le_1bn, h_bn_le_1bn)
  h_2_le_4 = {B.ExIntro{Nat.add(1n+bn, Nat.add(1n+bn, 0n)), Nat.add_assoc(1n+bn, 1n+bn, Nat.add(1n+bn, Nat.add(1n+bn, 0n)))} : Nat.le(Nat.add(1n+bn, 1n+bn), Nat.mul(4n, 1n+bn))}
  h_fin = Nat.le_trans(5n+bn, Nat.add(1n+bn, 1n+bn), Nat.mul(4n, 1n+bn), h_sum2, h_2_le_4)
  B.Eq.subst(Nat, x => Nat.le(x, Nat.mul(4n, 1n+bn)), 5n+bn, 1n+linear_budget(1n+n), Equal.sym(Nat, 1n+linear_budget(1n+n), 5n+bn, e_lhs), h_fin)

def pow4_gt_linear_budget(+k: Nat) -> Nat.lt(linear_budget(3n+k), Nat.pow4(3n+k)):
  match k:
    case 0n:
      B.ExIntro{47n, {==}}
    case 1n+r:
      ih = pow4_gt_linear_budget(r)
      h4 = Nat.le_mul4(1n+linear_budget(3n+r), Nat.pow4(3n+r), ih)
      Nat.le_trans(1n+linear_budget(4n+r), Nat.mul(4n, 1n+linear_budget(3n+r)), Nat.pow4(4n+r),
        linear_budget_succ_le_4x(3n+r), h4)

type ProofEconomy is Type:
  ProofEconomy{
    searchCost: Nat -> Nat,
    catCost: Nat -> Nat,
    budget: Nat -> Nat,
    strong_hardness: @m: Nat -> Nat.le(Nat.pow4(m), searchCost(m)),
    functor_compression: @m: Nat -> Nat.le(catCost(m), cat_depth(m)),
    budget_eq: @m: Nat -> {budget(m) == linear_budget(m) : Nat}
  }

def ProofEconomy.searchCost(E: ProofEconomy, m: Nat) -> Nat:
  match E:
    case ProofEconomy{sCost, _, _, _, _, _}: sCost(m)

def ProofEconomy.catCost(E: ProofEconomy, m: Nat) -> Nat:
  match E:
    case ProofEconomy{_, cCost, _, _, _, _}: cCost(m)

def ProofEconomy.budget(E: ProofEconomy, m: Nat) -> Nat:
  match E:
    case ProofEconomy{_, _, bud, _, _, _}: bud(m)

def ProofEconomy.strong_hardness(E: ProofEconomy, +m: Nat) -> Nat.le(Nat.pow4(m), ProofEconomy.searchCost(E, m)):
  match E:
    case ProofEconomy{_, _, _, hHard, _, _}: hHard(m)

def ProofEconomy.functor_compression(E: ProofEconomy, +m: Nat) -> Nat.le(ProofEconomy.catCost(E, m), cat_depth(m)):
  match E:
    case ProofEconomy{_, _, _, _, hComp, _}: hComp(m)

def ProofEconomy.budget_eq(E: ProofEconomy, +m: Nat) -> {ProofEconomy.budget(E, m) == linear_budget(m) : Nat}:
  match E:
    case ProofEconomy{_, _, _, _, _, hBud}: hBud(m)

def p_eq_np_kills_category_dividend(+sCost: Nat, +cCost: Nat, hPNP: Nat.le(sCost, cCost)) -> B.Not(Nat.lt(cCost, sCost)):
  hDiv => Nat.lt_not_le(cCost, sCost, hDiv, hPNP)

def strong_pnp_forces_category_formation(~E: ProofEconomy, +k: Nat) ->
  B.PAnd<&2, &2,
    Nat.lt(ProofEconomy.budget(E, 3n+k), ProofEconomy.searchCost(E, 3n+k)),
    B.PAnd<&2, &2,
      Nat.le(ProofEconomy.catCost(E, 3n+k), ProofEconomy.budget(E, 3n+k)),
      Nat.lt(ProofEconomy.catCost(E, 3n+k), ProofEconomy.searchCost(E, 3n+k))>>:
  +m = {3n+k : Nat}
  h_flat_raw = Nat.le_trans(1n+linear_budget(m), Nat.pow4(m), ProofEconomy.searchCost(E, m), pow4_gt_linear_budget(k), ProofEconomy.strong_hardness(E, m))
  +h_flat = B.Eq.subst(Nat, b => Nat.lt(b, ProofEconomy.searchCost(E, m)), linear_budget(m), ProofEconomy.budget(E, m), Equal.sym(Nat, ProofEconomy.budget(E, m), linear_budget(m), ProofEconomy.budget_eq(E, m)), h_flat_raw)
  h_cat_raw = Nat.le_trans(ProofEconomy.catCost(E, m), cat_depth(m), linear_budget(m), ProofEconomy.functor_compression(E, m), cat_depth_within_budget(m))
  +h_cat = B.Eq.subst(Nat, b => Nat.le(ProofEconomy.catCost(E, m), b), linear_budget(m), ProofEconomy.budget(E, m), Equal.sym(Nat, ProofEconomy.budget(E, m), linear_budget(m), ProofEconomy.budget_eq(E, m)), h_cat_raw)
  h_div = Nat.le_trans(1n+ProofEconomy.catCost(E, m), 1n+ProofEconomy.budget(E, m), ProofEconomy.searchCost(E, m), Nat.le_add_le(1n, 1n, ProofEconomy.catCost(E, m), ProofEconomy.budget(E, m), Nat.le_refl(1n), h_cat), h_flat)
  B.AndIntro{h_flat, B.AndIntro{h_cat, h_div}}

def bureaucracy_arith_id(+m: Nat) -> {1n+linear_budget(m) == Nat.add(cat_depth(m), Nat.add(4n, Nat.add(m, m))) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+r:
      ih = bureaucracy_arith_id(r)
      e_l = Equal.cong(Nat, Nat, t => 1n+t, linear_budget(1n+r), 4n+linear_budget(r), Nat.add_assoc(4n, Nat.mul(r, 4n), 4n))
      e_l2 = Equal.trans(Nat, 1n+linear_budget(1n+r), 5n+linear_budget(r), 4n+(1n+linear_budget(r)), e_l, {==})
      e_cat = Equal.cong(Nat, Nat, t => 2n+t, Nat.add(r, 1n+r), 1n+Nat.add(r, r), Nat.add_succ_r(r, r))
      e_tail = Equal.cong(Nat, Nat, t => 5n+t, Nat.add(r, 1n+r), 1n+Nat.add(r, r), Nat.add_succ_r(r, r))
      +a = cat_depth(r)
      +b = Nat.add(4n, Nat.add(r, r))
      e_r1 = Equal.trans(Nat, Nat.add(cat_depth(1n+r), Nat.add(4n, Nat.add(1n+r, 1n+r))), Nat.add(2n+a, 2n+b), 4n+Nat.add(a, b),
        Equal.trans(Nat, Nat.add(cat_depth(1n+r), Nat.add(4n, Nat.add(1n+r, 1n+r))), Nat.add(2n+a, Nat.add(4n, Nat.add(1n+r, 1n+r))), Nat.add(2n+a, 2n+b),
          Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(4n, Nat.add(1n+r, 1n+r))), cat_depth(1n+r), 2n+a, e_cat),
          Equal.cong(Nat, Nat, t => Nat.add(2n+a, t), Nat.add(4n, Nat.add(1n+r, 1n+r)), 2n+b, e_tail)),
        Equal.trans(Nat, 2n+Nat.add(a, 2n+b), 2n+(1n+Nat.add(a, 1n+b)), 4n+Nat.add(a, b),
          Equal.cong(Nat, Nat, t => 2n+t, Nat.add(a, 2n+b), 1n+Nat.add(a, 1n+b), Nat.add_succ_r(a, 1n+b)),
          Equal.cong(Nat, Nat, t => 3n+t, Nat.add(a, 1n+b), 1n+Nat.add(a, b), Nat.add_succ_r(a, b))))
      Equal.trans(Nat, 1n+linear_budget(1n+r), 4n+(1n+linear_budget(r)), Nat.add(cat_depth(1n+r), Nat.add(4n, Nat.add(1n+r, 1n+r))),
        e_l2,
        Equal.trans(Nat, 4n+(1n+linear_budget(r)), 4n+Nat.add(a, b), Nat.add(cat_depth(1n+r), Nat.add(4n, Nat.add(1n+r, 1n+r))),
          Equal.cong(Nat, Nat, t => 4n+t, 1n+linear_budget(r), Nat.add(a, b), ih),
          Equal.sym(Nat, Nat.add(cat_depth(1n+r), Nat.add(4n, Nat.add(1n+r, 1n+r))), 4n+Nat.add(a, b), e_r1)))

def bureaucracy_forces_functor_hierarchy(+m: Nat, +j: Nat, hBloat: Nat.le(Nat.add(4n, Nat.add(m, m)), j)) ->
  Nat.lt(linear_budget(m), Nat.add(cat_depth(m), j)):
  h_sum = Nat.le_add_le(cat_depth(m), cat_depth(m), Nat.add(4n, Nat.add(m, m)), j, Nat.le_refl(cat_depth(m)), hBloat)
  B.Eq.subst(Nat, x => Nat.le(x, Nat.add(cat_depth(m), j)),
    Nat.add(cat_depth(m), Nat.add(4n, Nat.add(m, m))), 1n+linear_budget(m),
    Equal.sym(Nat, 1n+linear_budget(m), Nat.add(cat_depth(m), Nat.add(4n, Nat.add(m, m))), bureaucracy_arith_id(m)),
    h_sum)

# ----------------------------------------------------------------------------
# 8. Shell-Hecke, Breaker & `H_omega` <-> `OmegaProof` Bridges
# ----------------------------------------------------------------------------

def compass_shell_matches_hecke3(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(S.compass_shell(S.q_prime3(), S.p_three(), v), G.hecke3(v)):
  B.HQ.eq_trans(S.compass_shell(S.q_prime3(), S.p_three(), v), B.HQ.scale(G.qNegThird(), v), G.hecke3(v),
    B.HQ.eq_trans(S.compass_shell(S.q_prime3(), S.p_three(), v), B.HQ.scale(S.compass_eig(S.q_prime3(), S.p_three()), v), B.HQ.scale(G.qNegThird(), v),
      S.compass_shell_exact_eigenvalue(S.q_prime3(), S.p_three(), v, hv),
      P.hScale_congr(S.compass_eig(S.q_prime3(), S.p_three()), G.qNegThird(), v, v, S.compass_eig_T3(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(G.hecke3(v), B.HQ.scale(G.qNegThird(), v), G.hecke3_contracts_pure_spin(v, hv)))

def compass_shell_matches_hecke5(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(S.compass_shell(S.q_prime5(), S.p_five(), v), G.hecke5(v)):
  B.HQ.eq_trans(S.compass_shell(S.q_prime5(), S.p_five(), v), B.HQ.scale(G.qNegFifteenth(), v), G.hecke5(v),
    B.HQ.eq_trans(S.compass_shell(S.q_prime5(), S.p_five(), v), B.HQ.scale(S.compass_eig(S.q_prime5(), S.p_five()), v), B.HQ.scale(G.qNegFifteenth(), v),
      S.compass_shell_exact_eigenvalue(S.q_prime5(), S.p_five(), v, hv),
      P.hScale_congr(S.compass_eig(S.q_prime5(), S.p_five()), G.qNegFifteenth(), v, v, S.compass_eig_T5(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(G.hecke5(v), B.HQ.scale(G.qNegFifteenth(), v), G.hecke5_contracts_pure_spin(v, hv)))

def compass_shell_matches_hecke7(+v: B.HQ, +hv: B.HQ.is_pure(v)) ->
  B.HQ.eq(S.compass_shell(S.q_prime7(), S.p_seven(), v), hecke7(v)):
  B.HQ.eq_trans(S.compass_shell(S.q_prime7(), S.p_seven(), v), B.HQ.scale(qThreeSevenths(), v), hecke7(v),
    B.HQ.eq_trans(S.compass_shell(S.q_prime7(), S.p_seven(), v), B.HQ.scale(S.compass_eig(S.q_prime7(), S.p_seven()), v), B.HQ.scale(qThreeSevenths(), v),
      S.compass_shell_exact_eigenvalue(S.q_prime7(), S.p_seven(), v, hv),
      P.hScale_congr(S.compass_eig(S.q_prime7(), S.p_seven()), qThreeSevenths(), v, v, S.compass_eig_T7(), B.HQ.eq_refl(v))),
    B.HQ.eq_sym(hecke7(v), B.HQ.scale(qThreeSevenths(), v), hecke7_contracts_pure_spin(v, hv)))

def nat_to_q_eq_q_of_nat(+m: Nat) -> {nat_to_q(m) == N.q_of_nat(m) : B.Q}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def breaker_norm_eq(+m: Nat) -> B.Q.eq(B.HQ.norm_sq(hurwitz_breaker(m)), B.Q.of_posq(S.breaker_norm_posq(m))):
  +qm = N.q_of_nat(m)
  +hsq = B.Q.eq_trans(N.q_of_nat(N.nat_mul(m, m)), B.Q.mul(qm, qm), B.Q.sq(qm), N.q_of_nat_mul(m, m), B.Q.eq_refl(B.Q.sq(qm)))
  +h1 = B.Q.eq_trans(N.q_of_nat(1n+N.nat_mul(m, m)), B.Q.add(B.Q.one(), N.q_of_nat(N.nat_mul(m, m))), B.Q.add(B.Q.one(), B.Q.sq(qm)),
    N.q_of_nat_succ_eq(N.nat_mul(m, m)), B.Q.add_congr(B.Q.one(), B.Q.one(), N.q_of_nat(N.nat_mul(m, m)), B.Q.sq(qm), B.Q.eq_refl(B.Q.one()), hsq))
  %Equal.sym(B.Q, nat_to_q(m), qm, nat_to_q_eq_q_of_nat(m)) :
    B.Q.eq(B.HQ.norm_sq(B.HQ{_, B.Q.one(), B.Q.zero(), B.Q.zero()}), B.Q.of_posq(S.breaker_norm_posq(m)))
  B.Q.eq_trans(B.HQ.norm_sq(B.HQ{qm, B.Q.one(), B.Q.zero(), B.Q.zero()}), B.Q.add(B.Q.one(), B.Q.sq(qm)), B.Q.of_posq(S.breaker_norm_posq(m)),
    R.Ring.q_eq({Con{qm, Nil{}} : R.QEnv()},
      R.HExpr.norm_sq(R.HExpr{R.QV{0}, R.QC{B.Q.one()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}),
      R.QAdd{R.QC{B.Q.one()}, R.QExpr.sq(R.QV{0})}, {==}),
    B.Q.eq_sym(B.Q.of_posq(S.breaker_norm_posq(m)), B.Q.add(B.Q.one(), B.Q.sq(qm)), h1))

def breaker_strict_contraction(+m: Nat) ->
  B.PAnd<&2, &2,
    B.Q.le(G.qNegThird(), S.compass_eig(hurwitz_breaker(m), S.breaker_norm_posq(m))),
    B.Q.lt(S.compass_eig(hurwitz_breaker(m), S.breaker_norm_posq(m)), B.Q.one())>:
  +hn = breaker_norm_eq(m)
  B.AndIntro{
    S.compass_eig_ge_neg_third(hurwitz_breaker(m), S.breaker_norm_posq(m), hn),
    S.compass_eig_lt_one_of_non_scalar(hurwitz_breaker(m), S.breaker_norm_posq(m), hn, B.Q.lt_of_dec(B.Q.zero(), S.pure_norm_sq(hurwitz_breaker(m)), {==}))}

def embed_bool_formula(f: BoolFormula) -> OC.NNFForm:
  match f:
    case BAtom{b}: OC.bool_to_nnf(b)
    case BNot{g}: OC.neg_form(embed_bool_formula(g))
    case BAnd{a, b}: OC.FAnd{embed_bool_formula(a), embed_bool_formula(b)}

def embed_lift(-f: BoolFormula, -g: BoolFormula, eq: {f == g : BoolFormula},
  d: OC.SentenceProof(embed_bool_formula(g))) -> OC.SentenceProof(embed_bool_formula(f)):
  OC.omega_proof_of_eq(Nil{}, embed_bool_formula(f), embed_bool_formula(g),
    Equal.cong(BoolFormula, OC.NNFForm, embed_bool_formula, f, g, eq), d)

def compass_bool_to_omega_proof(-f: BoolFormula, d: Derives(0n, f)) -> OC.SentenceProof(embed_bool_formula(f)):
  match d:
    case DBAtomTrue{eq}: embed_lift(f, BAtom{True{}}, eq, OC.PEq{OC.TZero{}, OC.TZero{}, {==}, {==}})
    case DBNotFalse{eq}: embed_lift(f, BNot{BAtom{False{}}}, eq, OC.PNeq{OC.TZero{}, OC.TSucc{OC.TZero{}}, {==}, {==}})
    case DBDoubleNeg{g, eq, sub}:
      embed_lift(f, BNot{BNot{g}}, eq, OC.omega_double_neg_intro(Nil{}, embed_bool_formula(g), compass_bool_to_omega_proof(g, sub)))
    case DBAnd{a, b, eq, da, db}:
      embed_lift(f, BAnd{a, b}, eq, OC.PAndIntro{embed_bool_formula(a), embed_bool_formula(b), {==},
        compass_bool_to_omega_proof(a, da), compass_bool_to_omega_proof(b, db)})
    case DBNotAndL{a, b, eq, da}:
      embed_lift(f, BNot{BAnd{a, b}}, eq, OC.POrIntroL{OC.neg_form(embed_bool_formula(a)), OC.neg_form(embed_bool_formula(b)), {==},
        compass_bool_to_omega_proof(BNot{a}, da)})
    case DBNotAndR{a, b, eq, db}:
      embed_lift(f, BNot{BAnd{a, b}}, eq, OC.POrIntroR{OC.neg_form(embed_bool_formula(a)), OC.neg_form(embed_bool_formula(b)), {==},
        compass_bool_to_omega_proof(BNot{b}, db)})

def eq_pred(+t1: OC.ArithTerm, +t2: OC.ArithTerm, +n: Nat) -> Bool:
  N.nat_eq_bool(OC.eval(Con{n, Nil{}}, t1), OC.eval(Con{n, Nil{}}, t2))

# Exact Π^0_1 Bridge: `∀n. t1(n) = t2(n)` in `OmegaProof` <-> `Derives(1n, Pi1(...))`
def compass_pi1_iff_omega_all_eq(+t1: OC.ArithTerm, +t2: OC.ArithTerm) ->
  B.PAnd<&0, &0,
    OC.SentenceProof(OC.FAll{OC.FEq{t1, t2}}) -> Derives(1n, Pi1(n => eq_pred(t1, t2, n))),
    Derives(1n, Pi1(n => eq_pred(t1, t2, n))) -> OC.SentenceProof(OC.FAll{OC.FEq{t1, t2}})>:
  B.AndIntro{
    d => DSOmega{n => BAtom{eq_pred(t1, t2, n)}, {==},
      +n => h_omega_atom_of_true(eq_pred(t1, t2, n),
        N.nat_eq_bool_complete(OC.eval(Con{n, Nil{}}, t1), OC.eval(Con{n, Nil{}}, t2), OC.sentence_omega_sound(OC.FAll{OC.FEq{t1, t2}}, d)(n)))},
    dk => OC.POmegaAll{OC.FEq{t1, t2}, {==},
      +n => OC.PEq{t1, t2, {==}, h_omega_sound(1n, Pi1(k => eq_pred(t1, t2, k)), dk)(n)}}
  }

# THEOREM 5 (UNIFIED `compass.bend` `H_ω` <-> `OmegaProof` BRIDGE):
def compass_h_omega_bridge() ->
  B.PAnd<&0, &0,
    B.PAnd<&0, &0, B.Not(Derives(0n, BAtom{False{}})), B.Not(OC.SentenceProof(OC.FFalse()))>,
    B.PAnd<&0, &0, Derives(0n, BAtom{False{}}) -> OC.SentenceProof(OC.FFalse()), OC.SentenceProof(OC.FFalse()) -> Derives(0n, BAtom{False{}})>>:
  B.AndIntro{
    B.AndIntro{h_omega_consistent(), OC.omega_consistent()},
    B.AndIntro{dk => compass_bool_to_omega_proof(BAtom{False{}}, dk),
               d => B.Empty.elim(Derives(0n, BAtom{False{}}), OC.omega_consistent()(d))}
  }
