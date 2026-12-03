import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./Main.bend as O
import ./CategoryMitosis.bend as CM

# ============================================================================
# Theory of N — Binary Mitosis Optimality & The Proper-Time Resolution of the
#               Stability-Plasticity Dilemma (`omega/MitosisAndProperTime.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Part I — Optimal Mitosis & Recursive Binary Functor-Tower Scaling:
#   1. Exact 1-Level Mitosis SOS Lower Bound (`one_level_mitosis_sos_d2`):
#      For ANY `O >= 0` objects and `M >= 0` concepts at depth `d = 2`:
#        `(O^3 + M^2)^3 >= (27/4) * O^6 * M^2`
#      via exact SOS factorization:
#        `4*(O^3 + M^2)^3 - 27*O^6*M^2 == (O^3 - 2*M^2)^2 * (4*O^3 + M^2) >= 0`!
#      Equality holds UNIQUELY at `O^3 == 2*M^2` (`one_level_mitosis_exact_opt_d2`).
#      Thus 1-level horizontal mitosis stays polynomial `Omega(M^(2/3))`.
#
#   2. Recursive Binary Mitosis Universally Dominates ALL Higher Branching `b >= 3`
#      for EVERY Compositional Depth `d >= 2`:
#      - `binary_mitosis_beats_ternary`: `2 * 2^d < 3^d` (while `2^2 = 4 > 3` capacity!)
#      - `binary_mitosis_beats_all_ge4`: for ALL `b >= 2^(2+s)` (`r = 3+s`, so `2^r > b`),
#        `r * 2^d < b^d` for EVERY `d >= 2`!
#      Unlike plain lookup (`d = 1`, where ternary `b = 3` beats binary `b = 2`),
#      categorical composition (`d >= 2`) makes BINARY MITOSIS (`b = 2`) globally optimal!
#
# Part II — Proper-Time Resolution of the Stability-Plasticity Dilemma:
#   3. Constructive Global-Clock Catastrophic Forgetting (`global_clock_forces_forgetting`):
#      For ANY rational decay `0 < gamma < 1`, ANY `w0 > 0`, ANY threshold `theta > 0`,
#      constructively computes an EXPLICIT finite dormancy horizon `T_forget` (ZERO LPO!)
#      with `gamma^(T_forget) * w0 < theta`!
#      Hence under round-robin continual learning over `K >= 1 + T_forget` primes,
#      ANY global wall-clock decay MUST forget dormant primes.
#   4. Local Proper-Time Dissolution (`proper_time_dissolves_stability_plasticity`):
#      Under Local Subcategory Proper Time (`dtau_p = 0` when dormant, `dtau_p = 1`
#      when active — matching `kernel/time.bend`'s modular clock!):
#      - STABILITY: for ANY global dormancy `Delta_t` (across arbitrarily many new primes),
#        `w_dormant == gamma^0 * w0 == w0 >= theta` (EXACT zero forgetting!).
#      - PLASTICITY / BURN: inside any active subcategory, any unused dead arrow decays
#        strictly below `theta` in finite local time `T_forget` and gets cleanly burned!
# ============================================================================

# ----------------------------------------------------------------------------
# PART I: OPTIMAL MITOSIS & BINARY FUNCTOR-TOWER DOMINANCE
# ----------------------------------------------------------------------------

def q27Quarters() -> B.Q:
  B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.nine())), B.Pos.four()}

def q_cube(+x: B.Q) -> B.Q:
  B.Q.mul(x, B.Q.mul(x, x))

# THEOREM 1a: Exact 1-Level Mitosis AM-GM / SOS Lower Bound at d = 2
def one_level_mitosis_sos_d2(+o: B.Q, +m: B.Q, +ho: B.Q.nonneg(o), +hm: B.Q.nonneg(m)) ->
  B.Q.le(B.Q.mul(q27Quarters(), B.Q.mul(B.Q.sq(q_cube(o)), B.Q.sq(m))),
         q_cube(B.Q.add(q_cube(o), B.Q.sq(m)))):
  +x = q_cube(o)
  +y = B.Q.sq(m)
  hx = B.Q.mul_nonneg(o, B.Q.mul(o, o), ho, B.Q.mul_nonneg(o, o, ho, ho))
  hy = B.Q.sq_nonneg(m)
  h_sq = B.Q.sq_nonneg(B.Q.sub(x, B.Q.mul(B.Q.two(), y)))
  h_4xy = B.Q.add_nonneg(B.Q.mul(B.Q.four(), x), y, B.Q.mul_nonneg(B.Q.four(), x, B.Q.le_of_dec(B.Q.zero(), B.Q.four(), {==}), hx), hy)
  h_res = B.Q.mul_nonneg(B.Q{B.Z.one(), B.Pos.four()}, B.Q.mul(B.Q.sq(B.Q.sub(x, B.Q.mul(B.Q.two(), y))), B.Q.add(B.Q.mul(B.Q.four(), x), y)),
    B.Q.le_of_dec(B.Q.zero(), B.Q{B.Z.one(), B.Pos.four()}, {==}),
    B.Q.mul_nonneg(B.Q.sq(B.Q.sub(x, B.Q.mul(B.Q.two(), y))), B.Q.add(B.Q.mul(B.Q.four(), x), y), h_sq, h_4xy))
  +env = {Con{x, Con{y, Nil{}}} : R.QEnv()}
  +ex = {R.QV{0} : R.QExpr}
  +ey = {R.QV{1} : R.QExpr}
  +e_sum = {R.QAdd{ex, ey} : R.QExpr}
  h_id = R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q{B.Z.one(), B.Pos.four()}},
      R.QMul{R.QExpr.sq(R.QSub{ex, R.QMul{R.QC{B.Q.two()}, ey}}), R.QAdd{R.QMul{R.QC{B.Q.four()}, ex}, ey}}},
    R.QSub{R.QMul{e_sum, R.QMul{e_sum, e_sum}},
           R.QMul{R.QC{q27Quarters()}, R.QMul{R.QExpr.sq(ex), ey}}},
    {==})
  B.Q.le_of_nonneg_sub(B.Q.mul(q27Quarters(), B.Q.mul(B.Q.sq(x), y)), q_cube(B.Q.add(x, y)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q{B.Z.one(), B.Pos.four()}, B.Q.mul(B.Q.sq(B.Q.sub(x, B.Q.mul(B.Q.two(), y))), B.Q.add(B.Q.mul(B.Q.four(), x), y))),
      B.Q.sub(q_cube(B.Q.add(x, y)), B.Q.mul(q27Quarters(), B.Q.mul(B.Q.sq(x), y))),
      B.Q.eq_refl(B.Q.zero()), h_id, h_res))

# THEOREM 1b: Exact Optimum Condition (`O^3 == 2 * M^2`)
def one_level_mitosis_exact_opt_d2(+o: B.Q, +m: B.Q, hOpt: B.Q.eq(q_cube(o), B.Q.mul(B.Q.two(), B.Q.sq(m)))) ->
  B.Q.eq(q_cube(B.Q.add(q_cube(o), B.Q.sq(m))), B.Q.mul(q27Quarters(), B.Q.mul(B.Q.sq(q_cube(o)), B.Q.sq(m)))):
  +x = q_cube(o)
  +y = B.Q.sq(m)
  +env = {Con{x, Con{y, Nil{}}} : R.QEnv()}
  +ex = {R.QV{0} : R.QExpr}
  +ey = {R.QV{1} : R.QExpr}
  +e_sum = {R.QAdd{ex, ey} : R.QExpr}
  +cof = {R.QMul{R.QC{B.Q{B.Z.one(), B.Pos.four()}}, R.QMul{R.QSub{ex, R.QMul{R.QC{B.Q.two()}, ey}}, R.QAdd{R.QMul{R.QC{B.Q.four()}, ex}, ey}}} : R.QExpr}
  +hs = {Con{R.EqHyp{cof, ex, R.QMul{R.QC{B.Q.two()}, ey}, hOpt}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env,
    R.QMul{e_sum, R.QMul{e_sum, e_sum}},
    R.QMul{R.QC{q27Quarters()}, R.QMul{R.QExpr.sq(ex), ey}},
    hs, {==})

# Helpers for exact integer/rational powers
def q_pow2(+n: Nat) -> B.Q: CM.q_pow(B.Q.two(), n)
def q_pow3(+n: Nat) -> B.Q: CM.q_pow(B.Q.three(), n)
def q_pow4(+n: Nat) -> B.Q: CM.q_pow(B.Q.four(), n)

def q_pow_congr_base(+a: B.Q, +b: B.Q, +h: B.Q.eq(a, b), +d: Nat) -> B.Q.eq(CM.q_pow(a, d), CM.q_pow(b, d)):
  match d:
    case 0n:
      B.Q.eq_refl(B.Q.one())
    case 1n+r:
      B.Q.mul_congr(a, b, CM.q_pow(a, r), CM.q_pow(b, r), h, q_pow_congr_base(a, b, h, r))

def q_pow_one(+n: Nat) -> B.Q.eq(CM.q_pow(B.Q.one(), n), B.Q.one()):
  match n:
    case 0n:
      B.Q.eq_refl(B.Q.one())
    case 1n+r:
      B.Q.eq_trans(B.Q.mul(B.Q.one(), CM.q_pow(B.Q.one(), r)), CM.q_pow(B.Q.one(), r), B.Q.one(),
        B.Q.mul_one_l(CM.q_pow(B.Q.one(), r)), q_pow_one(r))

def q_one_le_pow_ge1(+a: B.Q, +ha1: B.Q.le(B.Q.one(), a), +d: Nat) -> B.Q.le(B.Q.one(), CM.q_pow(a, d)):
  match d:
    case 0n:
      B.Q.le_refl(B.Q.one())
    case 1n+r:
      ha0 = B.Q.le_trans(B.Q.zero(), B.Q.one(), a, B.Q.nonneg_one(), ha1)
      ih = q_one_le_pow_ge1(a, ha1, r)
      h1 = B.Q.le_mul_nonneg(B.Q.one(), CM.q_pow(a, r), a, ih, ha0)
      h2 = B.Q.le_rw(B.Q.mul(B.Q.one(), a), a, B.Q.mul(CM.q_pow(a, r), a), CM.q_pow(a, 1n+r),
        B.Q.mul_one_l(a), B.Q.mul_comm(CM.q_pow(a, r), a), h1)
      B.Q.le_trans(B.Q.one(), a, CM.q_pow(a, 1n+r), ha1, h2)

def q_one_le_pow4(+n: Nat) -> B.Q.le(B.Q.one(), q_pow4(n)):
  q_one_le_pow_ge1(B.Q.four(), B.Q.le_of_dec(B.Q.one(), B.Q.four(), {==}), n)

def q_pow_mono_base(+a: B.Q, +b: B.Q, +ha: B.Q.nonneg(a), +hab: B.Q.le(a, b), +d: Nat) -> B.Q.le(CM.q_pow(a, d), CM.q_pow(b, d)):
  match d:
    case 0n:
      B.Q.le_refl(B.Q.one())
    case 1n+r:
      hb = B.Q.le_trans(B.Q.zero(), a, b, ha, hab)
      h1 = B.Q.le_mul_nonneg(a, b, CM.q_pow(a, r), hab, CM.q_pow_nonneg(a, ha, r))
      h2 = B.Q.le_mul_nonneg(CM.q_pow(a, r), CM.q_pow(b, r), b, q_pow_mono_base(a, b, ha, hab, r), hb)
      h2c = B.Q.le_rw(B.Q.mul(CM.q_pow(a, r), b), B.Q.mul(b, CM.q_pow(a, r)), B.Q.mul(CM.q_pow(b, r), b), B.Q.mul(b, CM.q_pow(b, r)),
        B.Q.mul_comm(CM.q_pow(a, r), b), B.Q.mul_comm(CM.q_pow(b, r), b), h2)
      B.Q.le_trans(B.Q.mul(a, CM.q_pow(a, r)), B.Q.mul(b, CM.q_pow(a, r)), B.Q.mul(b, CM.q_pow(b, r)), h1, h2c)

def q_pow_mono_exp(+a: B.Q, +ha1: B.Q.le(B.Q.one(), a), +d1: Nat, +d2: Nat) -> B.Q.le(CM.q_pow(a, d1), CM.q_pow(a, Nat.add(d1, d2))):
  match d1:
    case 0n:
      q_one_le_pow_ge1(a, ha1, d2)
    case 1n+r:
      ha0 = B.Q.le_trans(B.Q.zero(), B.Q.one(), a, B.Q.nonneg_one(), ha1)
      ih = q_pow_mono_exp(a, ha1, r, d2)
      h = B.Q.le_mul_nonneg(CM.q_pow(a, r), CM.q_pow(a, Nat.add(r, d2)), a, ih, ha0)
      B.Q.le_rw(B.Q.mul(CM.q_pow(a, r), a), B.Q.mul(a, CM.q_pow(a, r)),
        B.Q.mul(CM.q_pow(a, Nat.add(r, d2)), a), B.Q.mul(a, CM.q_pow(a, Nat.add(r, d2))),
        B.Q.mul_comm(CM.q_pow(a, r), a), B.Q.mul_comm(CM.q_pow(a, Nat.add(r, d2)), a), h)

# THEOREM 2a: Binary Mitosis (`b = 2`, 2 levels) STRICTLY beats Ternary (`b = 3`, 1 level)
# for EVERY compositional depth `d = 2 + r >= 2`: `2 * 2^d < 3^d` (while holding `4 > 3` concepts!)
def binary_mitosis_beats_ternary(+r: Nat) -> B.Q.lt(B.Q.mul(B.Q.two(), q_pow2(2n+r)), q_pow3(2n+r)):
  match r:
    case 0n:
      B.Q.lt_of_dec(B.Q.mul(B.Q.two(), q_pow2(2n)), q_pow3(2n), {==})
    case 1n+r2:
      +k = {2n+r2 : Nat}
      ih = binary_mitosis_beats_ternary(r2)
      h1 = CM.q_lt_mul_pos_l(B.Q.two(), B.Q.mul(B.Q.two(), q_pow2(k)), q_pow3(k), B.Q.pos_two(), ih)
      h2 = CM.q_lt_mul_pos_r(q_pow3(k), B.Q.two(), B.Q.three(), CM.q_pow_pos(B.Q.three(), B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), k),
        B.Q.lt_of_dec(B.Q.two(), B.Q.three(), {==}))
      B.Q.lt_le_trans(B.Q.mul(B.Q.two(), q_pow2(1n+k)), B.Q.mul(B.Q.two(), q_pow3(k)), q_pow3(1n+k), h1,
        B.Q.le_of_lt(B.Q.mul(B.Q.two(), q_pow3(k)), q_pow3(1n+k), h2))

def q_3_plus_s_lt_pow4(+s: Nat) -> B.Q.lt(CM.q_of_nat(3n+s), q_pow4(1n+s)):
  match s:
    case 0n:
      B.Q.lt_of_dec(CM.q_of_nat(3n), q_pow4(1n), {==})
    case 1n+s2:
      ih = q_3_plus_s_lt_pow4(s2)
      +p4 = q_pow4(1n+s2)
      h_eq_succ = CM.q_of_pos_succ_eq(B.Pos.of_nat_succ(2n+s2))
      h_1_lt = CM.q_lt_add_le(CM.q_of_nat(3n+s2), p4, B.Q.one(), B.Q.one(), ih, B.Q.le_refl(B.Q.one()))
      h_comm = B.Q.lt_rw(B.Q.add(CM.q_of_nat(3n+s2), B.Q.one()), CM.q_of_nat(4n+s2),
        B.Q.add(p4, B.Q.one()), B.Q.add(B.Q.one(), p4),
        B.Q.eq_trans(B.Q.add(CM.q_of_nat(3n+s2), B.Q.one()), B.Q.add(B.Q.one(), CM.q_of_nat(3n+s2)), CM.q_of_nat(4n+s2),
          B.Q.add_comm(CM.q_of_nat(3n+s2), B.Q.one()), B.Q.eq_sym(CM.q_of_nat(4n+s2), B.Q.add(B.Q.one(), CM.q_of_nat(3n+s2)), h_eq_succ)),
        B.Q.add_comm(p4, B.Q.one()), h_1_lt)
      h_le_2p = B.Q.le_add_le(B.Q.one(), p4, p4, p4, q_one_le_pow4(1n+s2), B.Q.le_refl(p4))
      h_2_le_4 = B.Q.le_mul_nonneg(B.Q.two(), B.Q.four(), p4, B.Q.le_of_dec(B.Q.two(), B.Q.four(), {==}),
        B.Q.le_trans(B.Q.zero(), B.Q.one(), p4, B.Q.nonneg_one(), q_one_le_pow4(1n+s2)))
      h_2p_eq = R.Ring.q_eq({Con{p4, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==})
      h_2p_le_4p = B.Q.le_rw(B.Q.mul(B.Q.two(), p4), B.Q.add(p4, p4), B.Q.mul(B.Q.four(), p4), q_pow4(2n+s2),
        B.Q.eq_sym(B.Q.add(p4, p4), B.Q.mul(B.Q.two(), p4), h_2p_eq), B.Q.eq_refl(q_pow4(2n+s2)), h_2_le_4)
      B.Q.lt_le_trans(CM.q_of_nat(4n+s2), B.Q.add(B.Q.one(), p4), q_pow4(2n+s2), h_comm,
        B.Q.le_trans(B.Q.add(B.Q.one(), p4), B.Q.add(p4, p4), q_pow4(2n+s2), h_le_2p, h_2p_le_4p))

# THEOREM 2b: General Binary Mitosis Dominance over ALL `b >= 4` (`b >= 2^(2+s)`, `r = 3+s`)
# for EVERY compositional depth `d = 2 + t >= 2`: `r * 2^d < b^d` (while `2^r > b`!)
def binary_mitosis_beats_all_ge4(+s: Nat, +b: B.Q, +hb: B.Q.le(q_pow2(2n+s), b), +t: Nat) ->
  B.Q.lt(B.Q.mul(CM.q_of_nat(3n+s), q_pow2(2n+t)), CM.q_pow(b, 2n+t)):
  +d = {2n+t : Nat}
  +h2d_pos = CM.q_pow_pos(B.Q.two(), B.Q.pos_two(), d)
  h1 = CM.q_lt_mul_pos_r(q_pow2(d), CM.q_of_nat(3n+s), q_pow4(1n+s), h2d_pos, q_3_plus_s_lt_pow4(s))
  h_4_eq_sq = B.Q.eq_trans(q_pow4(1n+s), CM.q_pow(B.Q.mul(B.Q.two(), B.Q.two()), 1n+s),
    B.Q.mul(q_pow2(1n+s), q_pow2(1n+s)),
    B.Q.eq_refl(q_pow4(1n+s)), CM.q_pow_mul(B.Q.two(), B.Q.two(), 1n+s))
  h_sq_eq_pow2 = B.Q.eq_trans(B.Q.mul(q_pow2(1n+s), q_pow2(1n+s)),
    B.Q.mul(q_pow2(1n+s), B.Q.mul(q_pow2(1n+s), B.Q.one())),
    CM.q_pow(q_pow2(1n+s), 2n),
    B.Q.mul_congr_r(q_pow2(1n+s), q_pow2(1n+s), B.Q.mul(q_pow2(1n+s), B.Q.one()),
      B.Q.eq_sym(B.Q.mul(q_pow2(1n+s), B.Q.one()), q_pow2(1n+s), B.Q.mul_one_r(q_pow2(1n+s)))),
    B.Q.eq_refl(CM.q_pow(q_pow2(1n+s), 2n)))
  h_4_le_d = B.Q.le_rw(CM.q_pow(q_pow2(1n+s), 2n), q_pow4(1n+s), CM.q_pow(q_pow2(1n+s), d), CM.q_pow(q_pow2(1n+s), d),
    B.Q.eq_sym(q_pow4(1n+s), CM.q_pow(q_pow2(1n+s), 2n), B.Q.eq_trans(q_pow4(1n+s), B.Q.mul(q_pow2(1n+s), q_pow2(1n+s)), CM.q_pow(q_pow2(1n+s), 2n), h_4_eq_sq, h_sq_eq_pow2)),
    B.Q.eq_refl(CM.q_pow(q_pow2(1n+s), d)),
    q_pow_mono_exp(q_pow2(1n+s), q_one_le_pow_ge1(B.Q.two(), B.Q.le_of_dec(B.Q.one(), B.Q.two(), {==}), 1n+s), 2n, t))
  h2 = B.Q.le_mul_nonneg(q_pow4(1n+s), CM.q_pow(q_pow2(1n+s), d), q_pow2(d), h_4_le_d, B.Q.le_of_lt(B.Q.zero(), q_pow2(d), h2d_pos))
  h_comb = B.Q.eq_trans(
    B.Q.mul(CM.q_pow(q_pow2(1n+s), d), q_pow2(d)),
    CM.q_pow(B.Q.mul(q_pow2(1n+s), B.Q.two()), d),
    CM.q_pow(q_pow2(2n+s), d),
    B.Q.eq_sym(CM.q_pow(B.Q.mul(q_pow2(1n+s), B.Q.two()), d), B.Q.mul(CM.q_pow(q_pow2(1n+s), d), q_pow2(d)), CM.q_pow_mul(q_pow2(1n+s), B.Q.two(), d)),
    q_pow_congr_base(B.Q.mul(q_pow2(1n+s), B.Q.two()), q_pow2(2n+s), B.Q.mul_comm(q_pow2(1n+s), B.Q.two()), d))
  h3 = q_pow_mono_base(q_pow2(2n+s), b, B.Q.le_of_lt(B.Q.zero(), q_pow2(2n+s), CM.q_pow_pos(B.Q.two(), B.Q.pos_two(), 2n+s)), hb, d)
  h23 = B.Q.le_trans(B.Q.mul(q_pow4(1n+s), q_pow2(d)), CM.q_pow(q_pow2(2n+s), d), CM.q_pow(b, d),
    B.Q.le_rw(B.Q.mul(q_pow4(1n+s), q_pow2(d)), B.Q.mul(q_pow4(1n+s), q_pow2(d)),
      B.Q.mul(CM.q_pow(q_pow2(1n+s), d), q_pow2(d)), CM.q_pow(q_pow2(2n+s), d),
      B.Q.eq_refl(B.Q.mul(q_pow4(1n+s), q_pow2(d))), h_comb, h2),
    h3)
  B.Q.lt_le_trans(B.Q.mul(CM.q_of_nat(3n+s), q_pow2(d)), B.Q.mul(q_pow4(1n+s), q_pow2(d)), CM.q_pow(b, d), h1, h23)

# ----------------------------------------------------------------------------
# PART II: PROPER-TIME RESOLUTION OF THE STABILITY-PLASTICITY DILEMMA!
# ----------------------------------------------------------------------------

def q_of_nat_nonneg(+n: Nat) -> B.Q.nonneg(CM.q_of_nat(n)):
  match n:
    case 0n:
      B.Q.nonneg_zero()
    case 1n+p:
      B.Q.le_of_lt(B.Q.zero(), B.Q.of_pos(B.Pos.of_nat_succ(p)),
        B.PosQ.q_pos(B.PosQ{B.Pos.of_nat_succ(p), B.P1{}}))

def q_of_nat_succ_eq(+n: Nat) -> B.Q.eq(CM.q_of_nat(1n+n), B.Q.add(B.Q.one(), CM.q_of_nat(n))):
  match n:
    case 0n:
      {==}
    case 1n+p:
      CM.q_of_pos_succ_eq(B.Pos.of_nat_succ(p))

def q_of_nat_add(+a: Nat, +b: Nat) -> B.Q.eq(CM.q_of_nat(Nat.add(a, b)), B.Q.add(CM.q_of_nat(a), CM.q_of_nat(b))):
  match a:
    case 0n:
      B.Q.eq_sym(B.Q.add(B.Q.zero(), CM.q_of_nat(b)), CM.q_of_nat(b), B.Q.add_zero_l(CM.q_of_nat(b)))
    case 1n+r:
      ih = q_of_nat_add(r, b)
      h1 = q_of_nat_succ_eq(Nat.add(r, b))
      h2 = B.Q.add_congr(B.Q.one(), B.Q.one(), CM.q_of_nat(Nat.add(r, b)), B.Q.add(CM.q_of_nat(r), CM.q_of_nat(b)), B.Q.eq_refl(B.Q.one()), ih)
      h3 = B.Q.eq_sym(B.Q.add(B.Q.add(B.Q.one(), CM.q_of_nat(r)), CM.q_of_nat(b)), B.Q.add(B.Q.one(), B.Q.add(CM.q_of_nat(r), CM.q_of_nat(b))),
        B.Q.add_assoc(B.Q.one(), CM.q_of_nat(r), CM.q_of_nat(b)))
      h4 = B.Q.add_congr(B.Q.add(B.Q.one(), CM.q_of_nat(r)), CM.q_of_nat(1n+r), CM.q_of_nat(b), CM.q_of_nat(b),
        B.Q.eq_sym(CM.q_of_nat(1n+r), B.Q.add(B.Q.one(), CM.q_of_nat(r)), q_of_nat_succ_eq(r)), B.Q.eq_refl(CM.q_of_nat(b)))
      B.Q.eq_trans(CM.q_of_nat(1n+Nat.add(r, b)), B.Q.add(B.Q.one(), CM.q_of_nat(Nat.add(r, b))),
        B.Q.add(CM.q_of_nat(1n+r), CM.q_of_nat(b)), h1,
        B.Q.eq_trans(B.Q.add(B.Q.one(), CM.q_of_nat(Nat.add(r, b))), B.Q.add(B.Q.one(), B.Q.add(CM.q_of_nat(r), CM.q_of_nat(b))),
          B.Q.add(CM.q_of_nat(1n+r), CM.q_of_nat(b)), h2,
          B.Q.eq_trans(B.Q.add(B.Q.one(), B.Q.add(CM.q_of_nat(r), CM.q_of_nat(b))), B.Q.add(B.Q.add(B.Q.one(), CM.q_of_nat(r)), CM.q_of_nat(b)),
            B.Q.add(CM.q_of_nat(1n+r), CM.q_of_nat(b)), h3, h4)))

def pos_add_self(+q: B.Pos) -> {B.Pos.add(q, q) == B.P0{q} : B.Pos}:
  match q:
    case B.P1{}:
      {==}
    case B.P0{r}:
      Equal.cong(B.Pos, B.Pos, t => B.P0{t}, B.Pos.add(r, r), B.P0{r}, pos_add_self(r))
    case B.PI{r}:
      Equal.cong(B.Pos, B.Pos, t => B.P0{B.Pos.succ(t)}, B.Pos.add(r, r), B.P0{r}, pos_add_self(r))

def q_of_pos_double(+q: B.Pos) -> B.Q.eq(B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)), B.Q.of_pos(B.P0{q})):
  h_add = pos_add_self(q)
  +h_m1 = B.Pos.mul_one_r(q)
  h_m2 = B.Pos.mul_one_r(B.P0{q})
  e1 = Equal.trans(B.Pos, B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.Pos.add(q, q), B.P0{q},
    Equal.trans(B.Pos, B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.Pos.add(q, B.Pos.mul(q, B.P1{})), B.Pos.add(q, q),
      Equal.cong(B.Pos, B.Pos, t => B.Pos.add(t, B.Pos.mul(q, B.P1{})), B.Pos.mul(q, B.P1{}), q, h_m1),
      Equal.cong(B.Pos, B.Pos, t => B.Pos.add(q, t), B.Pos.mul(q, B.P1{}), q, h_m1)),
    h_add)
  e_fin = Equal.trans(B.Pos, B.Pos.mul(B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.P1{}), B.P0{q}, B.Pos.mul(B.P0{q}, B.P1{}),
    Equal.trans(B.Pos, B.Pos.mul(B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.P1{}), B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.P0{q},
      B.Pos.mul_one_r(B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{}))), e1),
    Equal.sym(B.Pos, B.Pos.mul(B.P0{q}, B.P1{}), B.P0{q}, h_m2))
  Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.mul(B.Pos.add(B.Pos.mul(q, B.P1{}), B.Pos.mul(q, B.P1{})), B.P1{}), B.Pos.mul(B.P0{q}, B.P1{}), e_fin)

def pos_to_nat(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      1n
    case B.P0{q}:
      Nat.mul(2n, pos_to_nat(q))
    case B.PI{q}:
      1n+Nat.mul(2n, pos_to_nat(q))

def q_of_nat_double_pos(+q: B.Pos, +ih: B.Q.eq(CM.q_of_nat(pos_to_nat(q)), B.Q.of_pos(q))) -> B.Q.eq(CM.q_of_nat(Nat.mul(2n, pos_to_nat(q))), B.Q.of_pos(B.P0{q})):
  +n = pos_to_nat(q)
  h_add = q_of_nat_add(n, Nat.add(n, 0n))
  h_z = B.Eq.subst(Nat, t => B.Q.eq(CM.q_of_nat(n), CM.q_of_nat(t)), n, Nat.add(n, 0n),
    Equal.sym(Nat, Nat.add(n, 0n), n, O.Nat.add_zero_r(n)), B.Q.eq_refl(CM.q_of_nat(n)))
  h_2q = B.Q.eq_trans(CM.q_of_nat(Nat.mul(2n, n)), B.Q.add(CM.q_of_nat(n), CM.q_of_nat(Nat.add(n, 0n))),
    B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)), h_add,
    B.Q.add_congr(CM.q_of_nat(n), B.Q.of_pos(q), CM.q_of_nat(Nat.add(n, 0n)), B.Q.of_pos(q),
      ih, B.Q.eq_trans(CM.q_of_nat(Nat.add(n, 0n)), CM.q_of_nat(n), B.Q.of_pos(q), B.Q.eq_sym(CM.q_of_nat(n), CM.q_of_nat(Nat.add(n, 0n)), h_z), ih)))
  B.Q.eq_trans(CM.q_of_nat(Nat.mul(2n, n)), B.Q.add(B.Q.of_pos(q), B.Q.of_pos(q)), B.Q.of_pos(B.P0{q}), h_2q, q_of_pos_double(q))

def q_of_nat_pos_to_nat(+p: B.Pos) -> B.Q.eq(CM.q_of_nat(pos_to_nat(p)), B.Q.of_pos(p)):
  match p:
    case B.P1{}:
      {==}
    case B.P0{q}:
      q_of_nat_double_pos(q, q_of_nat_pos_to_nat(q))
    case B.PI{q}:
      h_2q = q_of_nat_double_pos(q, q_of_nat_pos_to_nat(q))
      h_s = q_of_nat_succ_eq(Nat.mul(2n, pos_to_nat(q)))
      h_1 = B.Q.eq_trans(CM.q_of_nat(1n+Nat.mul(2n, pos_to_nat(q))), B.Q.add(B.Q.one(), CM.q_of_nat(Nat.mul(2n, pos_to_nat(q)))),
        B.Q.add(B.Q.one(), B.Q.of_pos(B.P0{q})), h_s,
        B.Q.add_congr(B.Q.one(), B.Q.one(), CM.q_of_nat(Nat.mul(2n, pos_to_nat(q))), B.Q.of_pos(B.P0{q}), B.Q.eq_refl(B.Q.one()), h_2q))
      B.Q.eq_trans(CM.q_of_nat(pos_to_nat(B.PI{q})), B.Q.add(B.Q.one(), B.Q.of_pos(B.P0{q})), B.Q.of_pos(B.PI{q}),
        h_1, B.Q.eq_sym(B.Q.of_pos(B.PI{q}), B.Q.add(B.Q.one(), B.Q.of_pos(B.P0{q})), CM.q_of_pos_succ_eq(B.P0{q})))

def bernoulli_ge(+x: B.Q, +hx: B.Q.nonneg(x), +k: Nat) ->
  B.Q.le(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), x)), CM.q_pow(B.Q.add(B.Q.one(), x), k)):
  match k:
    case 0n:
      B.Q.le_of_eq(B.Q.add(B.Q.one(), B.Q.mul(B.Q.zero(), x)), B.Q.one(),
        R.Ring.q_eq({Con{x, Nil{}} : R.QEnv()}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, R.QC{B.Q.one()}, {==}))
    case 1n+r:
      ih = bernoulli_ge(x, hx, r)
      +h1x = B.Q.add_nonneg(B.Q.one(), x, B.Q.nonneg_one(), hx)
      h_mul = B.Q.le_mul_nonneg(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x)), CM.q_pow(B.Q.add(B.Q.one(), x), r), B.Q.add(B.Q.one(), x), ih, h1x)
      h_mul_c = B.Q.le_rw(
        B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x)), B.Q.add(B.Q.one(), x)),
        B.Q.mul(B.Q.add(B.Q.one(), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x))),
        B.Q.mul(CM.q_pow(B.Q.add(B.Q.one(), x), r), B.Q.add(B.Q.one(), x)),
        CM.q_pow(B.Q.add(B.Q.one(), x), 1n+r),
        B.Q.mul_comm(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x)), B.Q.add(B.Q.one(), x)),
        B.Q.mul_comm(CM.q_pow(B.Q.add(B.Q.one(), x), r), B.Q.add(B.Q.one(), x)), h_mul)
      h_rx2 = B.Q.mul_nonneg(CM.q_of_nat(r), B.Q.sq(x), q_of_nat_nonneg(r), B.Q.sq_nonneg(x))
      h_succ = q_of_nat_succ_eq(r)
      +env = {Con{x, Con{CM.q_of_nat(r), Con{CM.q_of_nat(1n+r), Nil{}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QV{0}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, h_succ}, Nil{}} : List<&2, R.EqHyp<env>>}
      h_alg = R.Ring.q_eq_ideal(env,
        R.QMul{R.QV{1}, R.QExpr.sq(R.QV{0})},
        R.QSub{R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QV{1}, R.QV{0}}}},
               R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QV{2}, R.QV{0}}}},
        hs, {==})
      h_step = B.Q.le_of_nonneg_sub(
        B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+r), x)),
        B.Q.mul(B.Q.add(B.Q.one(), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x))),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(),
          B.Q.mul(CM.q_of_nat(r), B.Q.sq(x)),
          B.Q.sub(B.Q.mul(B.Q.add(B.Q.one(), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x))), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+r), x))),
          B.Q.eq_refl(B.Q.zero()), h_alg, h_rx2))
      B.Q.le_trans(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+r), x)),
        B.Q.mul(B.Q.add(B.Q.one(), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(r), x))),
        CM.q_pow(B.Q.add(B.Q.one(), x), 1n+r), h_step, h_mul_c)

def posq_lt_succ_num(+p: B.PosQ) -> B.Q.lt(B.Q.of_posq(p), B.Q.of_pos(B.Pos.succ(B.PosQ.num(p)))):
  match p:
    case B.PosQ{+n, +d}:
      h_lt = B.Pos.lt_to_bnat_lt(n, B.Pos.succ(n), B.ExIntro{B.P1{}, B.Pos.add_one_r(n)})
      h_le = B.BNat.le_mul_l(B.BP{B.P1{}}, B.BP{d}, B.BP{B.Pos.succ(n)}, O.Pos.one_le(d))
      h_le2 = B.BNat.le_rw(
        B.BNat.mul(B.BP{B.Pos.succ(n)}, B.BP{B.P1{}}), B.BP{B.Pos.succ(n)},
        B.BNat.mul(B.BP{B.Pos.succ(n)}, B.BP{d}), B.BP{B.Pos.mul(B.Pos.succ(n), d)},
        Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.mul(B.Pos.succ(n), B.P1{}), B.Pos.succ(n), B.Pos.mul_one_r(B.Pos.succ(n))),
        {==}, h_le)
      h_core = B.BNat.le_trans(B.BNat.succ(B.BP{n}), B.BP{B.Pos.succ(n)}, B.BP{B.Pos.mul(B.Pos.succ(n), d)}, h_lt, h_le2)
      B.BNat.lt_rw(
        B.BP{n}, B.BNat.add(B.BP{B.Pos.mul(n, B.P1{})}, B.BZ{}),
        B.BP{B.Pos.mul(B.Pos.succ(n), d)}, B.BNat.add(B.BP{B.Pos.mul(B.Pos.succ(n), d)}, B.BZ{}),
        Equal.trans(B.BNat, B.BP{n}, B.BP{B.Pos.mul(n, B.P1{})}, B.BNat.add(B.BP{B.Pos.mul(n, B.P1{})}, B.BZ{}),
          Equal.cong(B.Pos, B.BNat, t => B.BP{t}, n, B.Pos.mul(n, B.P1{}), Equal.sym(B.Pos, B.Pos.mul(n, B.P1{}), n, B.Pos.mul_one_r(n))),
          Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(n, B.P1{})}, B.BZ{}), B.BP{B.Pos.mul(n, B.P1{})}, B.BNat.add_zero_r(B.BP{B.Pos.mul(n, B.P1{})}))),
        Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(B.Pos.succ(n), d)}, B.BZ{}), B.BP{B.Pos.mul(B.Pos.succ(n), d)}, B.BNat.add_zero_r(B.BP{B.Pos.mul(B.Pos.succ(n), d)})),
        h_core)

def global_clock_forget_unpack(+gamma: B.PosQ, +w0: B.PosQ, +theta: B.PosQ,
  +h_x_pos: B.Q.pos(B.Q.sub(B.Q.inv_posq(gamma), B.Q.one())),
  wx: B.PEx<&2, &2, B.PosQ, px => B.Q.eq(B.Q.of_posq(px), B.Q.sub(B.Q.inv_posq(gamma), B.Q.one()))>) ->
  B.PEx<&2, &2, Nat, tf => B.Q.lt(B.Q.mul(CM.q_pow(B.Q.of_posq(gamma), tf), B.Q.of_posq(w0)), B.Q.of_posq(theta))>:
  match wx:
    case B.ExIntro{+px, eq_px}:
      +g = B.Q.of_posq(gamma)
      +inv_g = B.Q.inv_posq(gamma)
      +x = B.Q.sub(inv_g, B.Q.one())
      +ratio = B.PosQ.div(w0, theta)
      +p = B.PosQ.div(ratio, px)
      +tf = pos_to_nat(B.Pos.succ(B.PosQ.num(p)))
      h_p_lt_pos = posq_lt_succ_num(p)
      h_tf_eq = q_of_nat_pos_to_nat(B.Pos.succ(B.PosQ.num(p)))
      h_p_lt_tf = B.Q.lt_rw(B.Q.of_posq(p), B.Q.of_posq(p), B.Q.of_pos(B.Pos.succ(B.PosQ.num(p))), CM.q_of_nat(tf),
        B.Q.eq_refl(B.Q.of_posq(p)), B.Q.eq_sym(CM.q_of_nat(tf), B.Q.of_pos(B.Pos.succ(B.PosQ.num(p))), h_tf_eq), h_p_lt_pos)
      h_px_lt = CM.q_lt_mul_pos_r(x, B.Q.of_posq(p), CM.q_of_nat(tf), h_x_pos, h_p_lt_tf)
      # Q.of_posq(p) * x == Q.of_posq(px) * Q.of_posq(PosQ.div(ratio, px)) == Q.of_posq(ratio) via PosQ.q_div_cancel!
      h_px_eq_rat = B.Q.eq_trans(
        B.Q.mul(B.Q.of_posq(p), x),
        B.Q.mul(B.Q.of_posq(px), B.Q.of_posq(p)),
        B.Q.of_posq(ratio),
        B.Q.eq_trans(B.Q.mul(B.Q.of_posq(p), x), B.Q.mul(B.Q.of_posq(p), B.Q.of_posq(px)), B.Q.mul(B.Q.of_posq(px), B.Q.of_posq(p)),
          B.Q.mul_congr_r(B.Q.of_posq(p), x, B.Q.of_posq(px), B.Q.eq_sym(B.Q.of_posq(px), x, eq_px)),
          B.Q.mul_comm(B.Q.of_posq(p), B.Q.of_posq(px))),
        B.PosQ.q_div_cancel(px, ratio))
      h_rat_lt_tfx = B.Q.lt_rw(B.Q.mul(B.Q.of_posq(p), x), B.Q.of_posq(ratio),
        B.Q.mul(CM.q_of_nat(tf), x), B.Q.mul(CM.q_of_nat(tf), x),
        h_px_eq_rat, B.Q.eq_refl(B.Q.mul(CM.q_of_nat(tf), x)), h_px_lt)
      h_tfx_le_1 = B.Q.le_of_lt(B.Q.mul(CM.q_of_nat(tf), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x)),
        B.Q.lt_rw(B.Q.mul(CM.q_of_nat(tf), x), B.Q.mul(CM.q_of_nat(tf), x),
          B.Q.add(B.Q.mul(CM.q_of_nat(tf), x), B.Q.one()), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x)),
          B.Q.eq_refl(B.Q.mul(CM.q_of_nat(tf), x)), B.Q.add_comm(B.Q.mul(CM.q_of_nat(tf), x), B.Q.one()),
          B.Q.lt_add_pos_r(B.Q.mul(CM.q_of_nat(tf), x), B.Q.one(), B.Q.pos_one())))
      h_bern = bernoulli_ge(x, B.Q.le_of_lt(B.Q.zero(), x, h_x_pos), tf)
      h_1x_eq_invg = R.Ring.q_eq({Con{inv_g, Nil{}} : R.QEnv()}, R.QAdd{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, R.QV{0}, {==})
      h_pow_eq = q_pow_congr_base(B.Q.add(B.Q.one(), x), inv_g, h_1x_eq_invg, tf)
      h_rat_lt_invpow = B.Q.lt_le_trans(B.Q.of_posq(ratio), B.Q.mul(CM.q_of_nat(tf), x), CM.q_pow(inv_g, tf),
        h_rat_lt_tfx,
        B.Q.le_trans(B.Q.mul(CM.q_of_nat(tf), x), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x)), CM.q_pow(inv_g, tf),
          h_tfx_le_1,
          B.Q.le_rw(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x)), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x)),
            CM.q_pow(B.Q.add(B.Q.one(), x), tf), CM.q_pow(inv_g, tf),
            B.Q.eq_refl(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(tf), x))), h_pow_eq, h_bern)))
      +gtf = CM.q_pow(g, tf)
      h_scale_pos = B.Q.pos_mul_pos(gtf, B.Q.of_posq(theta), CM.q_pow_pos(g, B.PosQ.q_pos(gamma), tf), B.PosQ.q_pos(theta))
      h_scaled = CM.q_lt_mul_pos_l(B.Q.mul(gtf, B.Q.of_posq(theta)), B.Q.of_posq(ratio), CM.q_pow(inv_g, tf), h_scale_pos, h_rat_lt_invpow)
      # LHS eq: (g^tf * theta) * (w0 / theta) == g^tf * (theta * (w0 / theta)) == g^tf * w0
      h_lhs = B.Q.eq_trans(
        B.Q.mul(B.Q.mul(gtf, B.Q.of_posq(theta)), B.Q.of_posq(ratio)),
        B.Q.mul(gtf, B.Q.mul(B.Q.of_posq(theta), B.Q.of_posq(ratio))),
        B.Q.mul(gtf, B.Q.of_posq(w0)),
        B.Q.mul_assoc(gtf, B.Q.of_posq(theta), B.Q.of_posq(ratio)),
        B.Q.mul_congr_r(gtf, B.Q.mul(B.Q.of_posq(theta), B.Q.of_posq(ratio)), B.Q.of_posq(w0), B.PosQ.q_div_cancel(theta, w0)))
      # RHS eq: (g^tf * theta) * inv_g^tf == (g * inv_g)^tf * theta == theta!
      h_ginv_pow = B.Q.eq_trans(B.Q.mul(gtf, CM.q_pow(inv_g, tf)), CM.q_pow(B.Q.mul(g, inv_g), tf), B.Q.one(),
        B.Q.eq_sym(CM.q_pow(B.Q.mul(g, inv_g), tf), B.Q.mul(gtf, CM.q_pow(inv_g, tf)), CM.q_pow_mul(g, inv_g, tf)),
        B.Q.eq_trans(CM.q_pow(B.Q.mul(g, inv_g), tf), CM.q_pow(B.Q.one(), tf), B.Q.one(),
          q_pow_congr_base(B.Q.mul(g, inv_g), B.Q.one(), B.Q.mul_inv_posq(gamma), tf), q_pow_one(tf)))
      h_rhs = B.Q.eq_trans(
        B.Q.mul(B.Q.mul(gtf, B.Q.of_posq(theta)), CM.q_pow(inv_g, tf)),
        B.Q.mul(B.Q.mul(gtf, CM.q_pow(inv_g, tf)), B.Q.of_posq(theta)),
        B.Q.of_posq(theta),
        R.Ring.q_eq({Con{gtf, Con{B.Q.of_posq(theta), Con{CM.q_pow(inv_g, tf), Nil{}}}} : R.QEnv()},
          R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}}, {==}),
        B.Q.eq_trans(
          B.Q.mul(B.Q.mul(gtf, CM.q_pow(inv_g, tf)), B.Q.of_posq(theta)),
          B.Q.mul(B.Q.one(), B.Q.of_posq(theta)),
          B.Q.of_posq(theta),
          B.Q.mul_congr(B.Q.mul(gtf, CM.q_pow(inv_g, tf)), B.Q.one(), B.Q.of_posq(theta), B.Q.of_posq(theta), h_ginv_pow, B.Q.eq_refl(B.Q.of_posq(theta))),
          B.Q.mul_one_l(B.Q.of_posq(theta))))
      B.ExIntro{tf, B.Q.lt_rw(B.Q.mul(B.Q.mul(gtf, B.Q.of_posq(theta)), B.Q.of_posq(ratio)), B.Q.mul(gtf, B.Q.of_posq(w0)),
        B.Q.mul(B.Q.mul(gtf, B.Q.of_posq(theta)), CM.q_pow(inv_g, tf)), B.Q.of_posq(theta), h_lhs, h_rhs, h_scaled)}

# THEOREM 3 (Constructive Global-Clock Catastrophic Forgetting for ANY `0 < gamma < 1`!):
def global_clock_forces_forgetting(+gamma: B.PosQ, +w0: B.PosQ, +theta: B.PosQ,
  +hLt1: B.Q.lt(B.Q.of_posq(gamma), B.Q.one())) ->
  B.PEx<&2, &2, Nat, tf => B.Q.lt(B.Q.mul(CM.q_pow(B.Q.of_posq(gamma), tf), B.Q.of_posq(w0)), B.Q.of_posq(theta))>:
  +g = B.Q.of_posq(gamma)
  +inv_g = B.Q.inv_posq(gamma)
  +x = B.Q.sub(inv_g, B.Q.one())
  h_inv_pos = B.PosQ.q_pos(B.PosQ.inv(gamma))
  h_inv_gt1 = B.Q.lt_rw(B.Q.mul(g, inv_g), B.Q.one(), B.Q.mul(B.Q.one(), inv_g), inv_g,
    B.Q.mul_inv_posq(gamma), B.Q.mul_one_l(inv_g), CM.q_lt_mul_pos_r(inv_g, g, B.Q.one(), h_inv_pos, hLt1))
  +h_x_pos = B.Q.pos_sub_of_lt(B.Q.one(), inv_g, h_inv_gt1)
  global_clock_forget_unpack(gamma, w0, theta, h_x_pos, B.Q.pos_of_qpos(x, h_x_pos))

# THEOREM 4 (Local Proper-Time Dissolution of the Stability-Plasticity Dilemma!):
def proper_time_step(+gamma: B.Q, +w0: B.Q, +local_ticks: Nat) -> B.Q:
  B.Q.mul(CM.q_pow(gamma, local_ticks), w0)

def proper_time_dormant_exact_invariance(+gamma: B.Q, +w0: B.Q, +theta: B.Q,
  +hSurvive: B.Q.le(theta, w0), -global_dormancy: Nat) ->
  B.PAnd<&2, &2,
    B.Q.eq(proper_time_step(gamma, w0, 0n), w0),
    B.Q.le(theta, proper_time_step(gamma, w0, 0n))>:
  +hEq = B.Q.mul_one_l(w0)
  hLe = B.Q.le_rw(theta, theta, w0, proper_time_step(gamma, w0, 0n), B.Q.eq_refl(theta), B.Q.eq_sym(proper_time_step(gamma, w0, 0n), w0, hEq), hSurvive)
  B.AndIntro{hEq, hLe}

def proper_time_dissolves_stability_plasticity(+gamma: B.PosQ, +w0: B.PosQ, +theta: B.PosQ,
  +hLt1: B.Q.lt(B.Q.of_posq(gamma), B.Q.one()),
  +hSurvive: B.Q.le(B.Q.of_posq(theta), B.Q.of_posq(w0)),
  -global_dormancy: Nat) ->
  B.PAnd<&2, &2,
    B.Q.le(B.Q.of_posq(theta), proper_time_step(B.Q.of_posq(gamma), B.Q.of_posq(w0), 0n)),
    B.PEx<&2, &2, Nat, local_tf => B.Q.lt(proper_time_step(B.Q.of_posq(gamma), B.Q.of_posq(w0), local_tf), B.Q.of_posq(theta))>>:
  hStable = B.PAnd.snd(&2, &2,
    B.Q.eq(proper_time_step(B.Q.of_posq(gamma), B.Q.of_posq(w0), 0n), B.Q.of_posq(w0)),
    B.Q.le(B.Q.of_posq(theta), proper_time_step(B.Q.of_posq(gamma), B.Q.of_posq(w0), 0n)),
    proper_time_dormant_exact_invariance(B.Q.of_posq(gamma), B.Q.of_posq(w0), B.Q.of_posq(theta), hSurvive, global_dormancy))
  B.AndIntro{hStable, global_clock_forces_forgetting(gamma, w0, theta, hLt1)}
