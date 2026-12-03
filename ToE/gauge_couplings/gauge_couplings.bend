import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/naturals.bend as N
import ../../kernel/hurwitz.bend as H
import ../data/measurement.bend as M
import ../electron/electron.bend as El
import ../gluon/gluon.bend as Gl
import ../up_quark/up_quark.bend as Up
import ../loops/loops.bend as Lp

# ============================================================================
# ToE Layer 3 — Category 1: Gauge Coupling Dynamics [NOT DONE / NEEDS REDO]
# (`ToE/gauge_couplings/gauge_couplings.bend`)
#
# STATUS: INCOMPLETE / PAUSED FOR STRATEGY CHANGE.
# This module certifies structural theorems only and does NOT close any of the
# 3 continuous gauge couplings (`alpha`, `sin^2(theta_W)`, `alpha_s`) to data:
#   - OPEN 1: No dynamical bridge from Combinatorial Hierarchy `137` to
#             `1/alpha(0) = 137.035999206(11)` or its `+0.035999206` shift
#             (1-loop QED gives `+0.0192` at `Q = m_e`, `+0.0615` at `Q = 2*m_e`,
#             crossing `+0.036` only at `Q = 1.429*m_e`).
#   - OPEN 2: No derivation of `sin^2(theta_W)(M_Z) = 0.23122` or
#             `alpha_s(M_Z) = 0.1180` (minimal SM misses unification by 86 sigma;
#             Pati-Salam with `M_GUT` locked to `M_Pl` / `M_Pl_red` fails with
#             `sin^2(theta_W) >= 0.269`, so closing it still floats 3 UV scales).
#   - OPEN 3: 2-loop+ QFT running (`+0.0105` in 3-lepton `Delta(1/alpha)`) paused.
#
# Built strictly on top of frozen `kernel/` and `ToE/` with ZERO edits to
# `kernel/`, ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, mandatory termination.
# ZERO smuggled beta coefficients, ZERO hardcoded `pi` or `ln` decimals!
#
# Unifies our recovered zero-axiom Combinatorial Hierarchy foundation (upgraded
# from commit `59a7357:Hierarchy.lean` + deterministic `F_2` operator proofs)
# with first-principles Standard Model Gauge Coupling Dynamics from `kernel/`,
# `ToE/up_quark/`, `ToE/gluon/`, and `ToE/loops/loops.bend`:
#
#   1. COMBINATORIAL HIERARCHY UNIQUENESS THEOREM (Zero-Axiom over ALL `Nat`):
#      - Binary discrimination closure map `next(n) = 2^n - 1` fitting matrix
#        room `d^2` (with `d_{k+1} = d_k^2`, `d_0 = s`).
#      - `s = 1` stalls forever (`2^1 - 1 == 1`).
#      - EVERY `s >= 3` strictly overflows room at Step 2 (`s^4 < 2^(2^s - 1) - 1`,
#        proved universally over all `k : Nat` with `s = 3 + k`!).
#      - Therefore `s = 2` (the binary spin / `dim(C) = 2`) is the UNIQUE seed
#        in all of `Nat`, forcing exact levels `3, 7, 127` (fitting rooms
#        `4, 16, 256`), cumulative counts `3, 10, 137`, and hard Level-4
#        termination (`256^2 = 65536 < 2^127 - 1`, proved in binary `B.Pos`!).
#   2. DETERMINISTIC `F_2` DISCRIMINATION-CLOSURE OPERATOR CONSTRUCTION:
#      - Upgrades `hierarchy.py`'s random search to 100% deterministic zero-axiom
#        proofs over `F_2`:
#        * Level 1: 3 explicit `2 x 2` `F_2` matrices `M1, M2, M3` whose exact
#          fixed-point sets match the 3 nonempty closed subsets of `F_2^2`, with
#          universal `∀ c1, c2, c3 : Bool` linear independence (`rank == 3` in `F_2^4`).
#        * Level 2: 7 explicit `4 x 4` `F_2` matrices `A1..A7` whose exact
#          fixed-point sets over all 15 nonzero vectors of `F_2^4` match all 7
#          nonempty closed subsets of `{M1, M2, M3}`, with universal
#          `∀ c1..c7 : Bool` triangular linear independence (`rank == 7` in `F_2^16`,
#          constructively certifying `2^7 - 1 == 127` Level-3 closed subsets!).
#   3. DEMOCRATIC 1-GENERATION TRACE NORMALIZATION (`k_Y == 5/3`, `s2w(UV) == 3/8`):
#      - Directly from Rung 10's anomaly-unique fermion charges (`Up.*`):
#        `Tr_gen(T_a^2) == 2`, `Tr_gen(T_3^2) == 2`, `Tr_gen(Y^2) == 10/3`,
#        `Tr_gen(Q^2) == 16/3`, `Tr_gen(T_3 * Y) == 0`.
#      - Forces `k_Y == 5/3` and `sin^2(theta_W)(UV) == 3/8` WITHOUT assuming `SU(5)`!
#   4. COMPLETE 1-LOOP SM GAUGE BETA VECTOR & UNIVERSAL FERMION CANCELLATION:
#      - Built strictly from `Lp.b0_gauge_unit()` (`11/3`), `Lp.b0_dirac_unit()` (`-4/3`),
#        `Lp.b0_complex_scalar_unit()` (`-1/3`), `Gl` Casimirs, and derived `k_Y = 5/3`.
#      - Proves every complete SM generation contributes identically `+4/3` to ALL
#        THREE gauge beta functions (`b_gen_1 == b_gen_2 == b_gen_3 == +4/3`), so
#        ALL 24 fermions cancel identically out of `(b_1 - b_2)` and `(b_2 - b_3)`!
#      - Certifies `b_1 == 41/10`, `b_2 == -19/6`, `b_3 == -7`, `b_3 < b_2 < 0 < b_1`,
#        and universal `SU(2)_L` asymptotic freedom for all `ng <= 5` (broken at `ng = 6`).
#   5. EXACT 1-LOOP RG INVARIANCE, UNIFICATION TRIANGLE `115/218`, & PATI-SALAM:
#      - Proves `rg_inv_123(x1 - b1*t, x2 - b2*t, x3 - b3*t) == rg_inv_123(x1, x2, x3)`
#        identically for all `t : B.Q`.
#      - Proves pure-gauge Casimir B-ratio `== 1/2`, minimal SM B-ratio `== 115/218`,
#        IR ordering (`1/a3 < 1/a2 < 1/a1` & `s2w(IR) < 3/8` from UV equality), and
#        Pati-Salam `SU(4)_c x SU(2)_L x SU(2)_R` matching `1/a1 = (3/5)/a2R + (2/5)/a4`.
#   6. CONSTRUCTIVE 1-LOOP QED RUNNING (`M_Z -> m_e` & `M_Z -> 193 GeV`) & HONEST
#      AUDIT CANDIDATES (`137` bare vs Morel 2020 + Static Controls):
#      - Uses ONLY `Lp.pi_const()`, `Lp.ln_reduced`, and `Lp.b0_dirac_unit()`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Binary `2^n` over `B.Pos` & Combinatorial Hierarchy Uniqueness Theorem
# ----------------------------------------------------------------------------

# Exact `2^n` as a binary `B.Pos` (`O(n)` nodes — evaluates `2^127` in < 1ms!):
def pow2_pos(n: Nat) -> B.Pos:
  match n:
    case 0n:
      B.P1{}
    case 1n+k:
      B.P0{pow2_pos(k)}

def pow2_q(n: Nat) -> B.Q:
  B.Q.of_pos(pow2_pos(n))

def ch_next_q(n: Nat) -> B.Q:
  B.Q.sub(pow2_q(n), B.Q.one())

# Exact doubling step: `pow2_q(1n+k) == 2 * pow2_q(k)`!
def pow2_q_succ(+k: Nat) -> B.Q.eq(pow2_q(1n+k), B.Q.mul(B.Q.two(), pow2_q(k))):
  B.PosQ.q_mul(B.PosQ.two(), B.PosQ.of_pos(pow2_pos(k)))

def pow2_q_pos(+k: Nat) -> B.Q.pos(pow2_q(k)):
  B.PosQ.q_pos(B.PosQ.of_pos(pow2_pos(k)))

# Monotonicity of `pow2_q`: `a <= b -> 2^a <= 2^b`!
def pow2_q_le_succ(+k: Nat) -> B.Q.le(pow2_q(k), pow2_q(1n+k)):
  +p = pow2_q(k)
  +hnn = B.Q.le_of_lt(B.Q.zero(), p, pow2_q_pos(k))
  +heq = pow2_q_succ(k)
  +env = {Con{p, Con{pow2_q(1n+k), Nil{}}} : R.QEnv()}
  R.Ring.q_le_farkas(env, R.QV{0}, R.QV{1}, B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.zero()}, R.QV{0}, hnn}, Nil{}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, heq}, Nil{}},
    Nil{}, {==})

def pow2_q_le_add(+a: Nat, +d: Nat) -> B.Q.le(pow2_q(a), pow2_q(Nat.add(a, d))):
  match d:
    case 0n:
      B.Q.le_of_eq(pow2_q(a), pow2_q(Nat.add(a, 0n)),
        B.Eq.subst(Nat, t => B.Q.eq(pow2_q(a), pow2_q(t)), a, Nat.add(a, 0n),
          Equal.sym(Nat, Nat.add(a, 0n), a, N.nat_add_zero_r(a)), B.Q.eq_refl(pow2_q(a))))
    case 1n+d1:
      +ih = pow2_q_le_add(a, d1)
      +hstep = B.Q.le_trans(pow2_q(a), pow2_q(Nat.add(a, d1)), pow2_q(1n+Nat.add(a, d1)),
        ih, pow2_q_le_succ(Nat.add(a, d1)))
      B.Eq.subst(Nat, t => B.Q.le(pow2_q(a), pow2_q(t)), 1n+Nat.add(a, d1), Nat.add(a, 1n+d1),
        Equal.sym(Nat, Nat.add(a, 1n+d1), 1n+Nat.add(a, d1), N.nat_add_succ_r(a, d1)), hstep)

def pow2_q_mono(+a: Nat, +b: Nat, hle: N.NatLe(a, b)) -> B.Q.le(pow2_q(a), pow2_q(b)):
  match hle:
    case B.ExIntro{+d, hd}:
      B.Eq.subst(Nat, t => B.Q.le(pow2_q(a), pow2_q(t)), Nat.add(a, d), b, hd, pow2_q_le_add(a, d))

# Exact Combinatorial Hierarchy Levels starting from `s = 2`:
def ch_l1() -> B.Q: ch_next_q(2n)
def ch_l2() -> B.Q: ch_next_q(3n)
def ch_l3() -> B.Q: ch_next_q(7n)
def ch_l4() -> B.Q: ch_next_q(127n)

def q_127() -> B.Q: B.Q.of_pos(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.two()), B.Pos.seven()))
def q_137() -> B.Q: B.Q.of_pos(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.three()), B.Pos.seven()))
def q_256() -> B.Q: B.Q.of_pos(M.pos_d(M.pos_d(B.Pos.two(), B.Pos.five()), B.Pos.six()))
def q_65536() -> B.Q: B.Q.sq(q_256())

def ch_cum1() -> B.Q: ch_l1()
def ch_cum2() -> B.Q: B.Q.add(ch_l1(), ch_l2())
def ch_cum3() -> B.Q: B.Q.add(ch_cum2(), ch_l3())

# Concrete certified Level 1..4 facts (`3, 7, 127` fit `4, 16, 256`; sum == `137`; Level 4 overflows `65536`!):
def ch_l1_eq_3() -> B.Q.eq(ch_l1(), B.Q.three()): {==}
def ch_l2_eq_7() -> B.Q.eq(ch_l2(), B.Q.seven()): {==}
def ch_l3_eq_127() -> B.Q.eq(ch_l3(), q_127()): {==}
def ch_cum2_eq_10() -> B.Q.eq(ch_cum2(), B.Q.ten()): {==}
def ch_cum3_eq_137() -> B.Q.eq(ch_cum3(), q_137()): {==}

def ch_l1_fits_room4() -> B.Q.le(ch_l1(), B.Q.sq(B.Q.two())): B.Q.le_of_dec(ch_l1(), B.Q.sq(B.Q.two()), {==})
def ch_l2_fits_room16() -> B.Q.le(ch_l2(), B.Q.sq(B.Q.four())): B.Q.le_of_dec(ch_l2(), B.Q.sq(B.Q.four()), {==})
def ch_l3_fits_room256() -> B.Q.le(ch_l3(), q_256()): B.Q.le_of_dec(ch_l3(), q_256(), {==})
def ch_l4_overflows_room65536() -> B.Q.lt(q_65536(), ch_l4()): B.Q.lt_of_dec(q_65536(), ch_l4(), {==})

# Seed `s = 1` stalls forever (`2^1 - 1 == 1`):
def ch_seed_one_stalls() -> B.Q.eq(ch_next_q(1n), B.Q.one()): {==}

# UNIVERSAL UNIQUENESS OF SEED `s = 2`:
# For EVERY `k : Nat` (`s = 3 + k >= 3`), Step 2 STRICTLY overflows matrix room `s^4`:
#   `(s^2)^2 < 2^(2^s - 1) - 1`!

# Lemma 1a: `2 <= H.pow2(3n+k)` for all `k : Nat`:
def pow2_ge2_of_ge3.step(+p: Nat, ih: N.NatLe(2n, H.pow2(3n+p))) -> N.NatLe(2n, H.pow2(4n+p)):
  match ih:
    case B.ExIntro{+d, hd}:
      +hadd = Equal.cong(Nat, Nat, t => Nat.add(t, H.pow2(3n+p)), Nat.add(2n, d), H.pow2(3n+p), hd)
      B.ExIntro{Nat.add(d, H.pow2(3n+p)),
        Equal.trans(Nat, Nat.add(2n, Nat.add(d, H.pow2(3n+p))), Nat.add(Nat.add(2n, d), H.pow2(3n+p)),
          Nat.add(H.pow2(3n+p), H.pow2(3n+p)),
          Equal.sym(Nat, Nat.add(Nat.add(2n, d), H.pow2(3n+p)), Nat.add(2n, Nat.add(d, H.pow2(3n+p))),
            N.nat_add_assoc(2n, d, H.pow2(3n+p))),
          hadd)}

def pow2_ge2_of_ge3(+k: Nat) -> N.NatLe(2n, H.pow2(3n+k)):
  match k:
    case 0n:
      B.ExIntro{6n, {==}}
    case 1n+p:
      pow2_ge2_of_ge3.step(p, pow2_ge2_of_ge3(p))

# Lemma 1b: For every `k : Nat`, `2*(3+k) + 2 <= H.pow2(3n+k)` (so `2*(3+k) + 1 <= H.pow2(3n+k) - 1`)!
def two_pow_ge_linear(+k: Nat) -> N.NatLe(Nat.add(8n, Nat.add(k, k)), H.pow2(3n+k)):
  match k:
    case 0n:
      B.ExIntro{0n, {==}}
    case 1n+p:
      +ih = two_pow_ge_linear(p)
      +h2 = pow2_ge2_of_ge3(p)
      +hsum = N.nat_le_add_both(Nat.add(8n, Nat.add(p, p)), H.pow2(3n+p), 2n, H.pow2(3n+p), ih, h2)
      # Rewrite LHS: `Nat.add(Nat.add(8n, Nat.add(p, p)), 2n) == Nat.add(8n, Nat.add(1n+p, 1n+p))`
      +e_pp = Equal.trans(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), 1n+Nat.add(p, p), N.nat_add_succ_r(p, p), {==})
      +e_r = Equal.trans(Nat,
        Nat.add(Nat.add(8n, Nat.add(p, p)), 2n),
        Nat.add(8n, Nat.add(Nat.add(p, p), 2n)),
        Nat.add(8n, Nat.add(1n+p, 1n+p)),
        N.nat_add_assoc(8n, Nat.add(p, p), 2n),
        Equal.cong(Nat, Nat, t => Nat.add(8n, t), Nat.add(Nat.add(p, p), 2n), Nat.add(1n+p, 1n+p),
          Equal.trans(Nat, Nat.add(Nat.add(p, p), 2n), Nat.add(2n, Nat.add(p, p)), Nat.add(1n+p, 1n+p),
            N.nat_add_comm(Nat.add(p, p), 2n),
            Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(p, p), Nat.add(p, 1n+p),
              Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), e_pp)))))
      N.nat_le_rew_l(Nat.add(Nat.add(8n, Nat.add(p, p)), 2n), Nat.add(8n, Nat.add(1n+p, 1n+p)), H.pow2(4n+p), e_r, hsum)

def nat_le_pred_of_succ_le(+a: Nat, +b: Nat, h: N.NatLe(1n+a, b)) -> N.NatLe(a, N.nat_pred(b)):
  match b h:
    case 0n B.ExIntro{+d, hd}:
      B.Empty.elim(N.NatLe(a, 0n), N.nat_succ_ne_zero(Nat.add(a, d), hd))
    case 1n+b1 B.ExIntro{+d, hd}:
      B.ExIntro{d, N.nat_succ_inj(Nat.add(a, d), b1, hd)}

def linear_le_ch_next(+k: Nat) -> N.NatLe(Nat.add(7n, Nat.add(k, k)), N.nat_pred(H.pow2(3n+k))):
  nat_le_pred_of_succ_le(Nat.add(7n, Nat.add(k, k)), H.pow2(3n+k), two_pow_ge_linear(k))

# Lemma 2: For every `k : Nat`, `(3 + k)^4 + 1 < 2^(7 + 2*k)` over `B.Q`!
def q_71() -> B.Q: B.Q.of_pos(M.pos_d(B.Pos.seven(), B.Pos.one()))
def q_176() -> B.Q: B.Q.of_pos(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.seven()), B.Pos.six()))
def q_120() -> B.Q: B.Q.of_pos(M.pos_d0(M.pos_d(B.Pos.one(), B.Pos.two())))
def q_32() -> B.Q: B.Q.of_pos(M.pos_d(B.Pos.three(), B.Pos.two()))

def q_of_nat_3plus(+k: Nat) -> B.Q.eq(N.q_of_nat(3n+k), B.Q.add(B.Q.three(), N.q_of_nat(k))):
  match k:
    case 0n:
      {==}
    case 1n+p:
      +ih = q_of_nat_3plus(p)
      +hs = N.q_of_nat_succ_eq(p)
      +h3s = N.q_of_nat_succ_eq(3n+p)
      +env = {Con{N.q_of_nat(4n+p), Con{N.q_of_nat(3n+p), Con{N.q_of_nat(1n+p), Con{N.q_of_nat(p), Nil{}}}}} : R.QEnv()}
      R.Ring.q_eq_ideal(env, R.QV{0}, R.QAdd{R.QC{B.Q.three()}, R.QV{2}},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, h3s},
        Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{1}, R.QAdd{R.QC{B.Q.three()}, R.QV{3}}, ih},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QV{3}}, hs}, Nil{}}}}, {==})

def quartic_step_le_4x(+k: Nat) ->
  B.Q.le(B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(4n+k))), B.Q.one()),
         B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(3n+k))), B.Q.one()))):
  +t = N.q_of_nat(k)
  +s = N.q_of_nat(3n+k)
  +s1 = N.q_of_nat(4n+k)
  +ht_nn = N.q_of_nat_nonneg(k)
  +ht2_nn = B.Q.sq_nonneg(t)
  +ht3_nn = B.Q.mul_nonneg(t, B.Q.sq(t), ht_nn, ht2_nn)
  +ht4_nn = B.Q.sq_nonneg(B.Q.sq(t))
  +h_s = q_of_nat_3plus(k)
  +h_s1 = N.q_of_nat_succ_eq(3n+k)
  # Identity: 4*((t+3)^4 + 1) - ((t+4)^4 + 1) == 3*t^4 + 32*t^3 + 120*t^2 + 176*t + 71 >= 0!
  +env = {Con{t, Con{s, Con{s1, Nil{}}}} : R.QEnv()}
  +et = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +es1 = {R.QV{2} : R.QExpr}
  +et2 = R.QExpr.sq(et)
  +et3 = {R.QMul{et, et2} : R.QExpr}
  +et4 = R.QExpr.sq(et2)
  # Difference in terms of s and s1: rewrite s1 = 1 + s, then s = 3 + t via polynomial multipliers!
  +hpoly = R.Ring.q_le_farkas(
    {Con{t, Nil{}} : R.QEnv()},
    R.QAdd{R.QExpr.sq(R.QExpr.sq(R.QAdd{R.QC{B.Q.four()}, et})), R.QC{B.Q.one()}},
    R.QMul{R.QC{B.Q.four()}, R.QAdd{R.QExpr.sq(R.QExpr.sq(R.QAdd{R.QC{B.Q.three()}, et})), R.QC{B.Q.one()}}},
    q_71(), B.Q.le_of_dec(B.Q.zero(), q_71(), {==}),
    Con{R.LeHyp{R.QC{q_176()}, B.Q.le_of_dec(B.Q.zero(), q_176(), {==}), R.QC{B.Q.zero()}, et, ht_nn},
    Con{R.LeHyp{R.QC{q_120()}, B.Q.le_of_dec(B.Q.zero(), q_120(), {==}), R.QC{B.Q.zero()}, et2, ht2_nn},
    Con{R.LeHyp{R.QC{q_32()}, B.Q.le_of_dec(B.Q.zero(), q_32(), {==}), R.QC{B.Q.zero()}, et3, ht3_nn},
    Con{R.LeHyp{R.QC{B.Q.three()}, B.Q.le_of_dec(B.Q.zero(), B.Q.three(), {==}), R.QC{B.Q.zero()}, et4, ht4_nn}, Nil{}}}}},
    Nil{}, Nil{}, {==})
  +hL = B.Q.add_congr(
    B.Q.sq(B.Q.sq(s1)), B.Q.sq(B.Q.sq(B.Q.add(B.Q.four(), t))), B.Q.one(), B.Q.one(),
    B.Q.mul_congr(B.Q.sq(s1), B.Q.sq(B.Q.add(B.Q.four(), t)), B.Q.sq(s1), B.Q.sq(B.Q.add(B.Q.four(), t)),
      B.Q.mul_congr(s1, B.Q.add(B.Q.four(), t), s1, B.Q.add(B.Q.four(), t),
        R.Ring.q_eq_ideal(env, es1, R.QAdd{R.QC{B.Q.four()}, et},
          Con{R.EqHyp{R.QC{B.Q.one()}, es1, R.QAdd{R.QC{B.Q.one()}, es}, h_s1},
          Con{R.EqHyp{R.QC{B.Q.one()}, es, R.QAdd{R.QC{B.Q.three()}, et}, h_s}, Nil{}}}, {==}),
        R.Ring.q_eq_ideal(env, es1, R.QAdd{R.QC{B.Q.four()}, et},
          Con{R.EqHyp{R.QC{B.Q.one()}, es1, R.QAdd{R.QC{B.Q.one()}, es}, h_s1},
          Con{R.EqHyp{R.QC{B.Q.one()}, es, R.QAdd{R.QC{B.Q.three()}, et}, h_s}, Nil{}}}, {==})),
      B.Q.mul_congr(s1, B.Q.add(B.Q.four(), t), s1, B.Q.add(B.Q.four(), t),
        R.Ring.q_eq_ideal(env, es1, R.QAdd{R.QC{B.Q.four()}, et},
          Con{R.EqHyp{R.QC{B.Q.one()}, es1, R.QAdd{R.QC{B.Q.one()}, es}, h_s1},
          Con{R.EqHyp{R.QC{B.Q.one()}, es, R.QAdd{R.QC{B.Q.three()}, et}, h_s}, Nil{}}}, {==}),
        R.Ring.q_eq_ideal(env, es1, R.QAdd{R.QC{B.Q.four()}, et},
          Con{R.EqHyp{R.QC{B.Q.one()}, es1, R.QAdd{R.QC{B.Q.one()}, es}, h_s1},
          Con{R.EqHyp{R.QC{B.Q.one()}, es, R.QAdd{R.QC{B.Q.three()}, et}, h_s}, Nil{}}}, {==}))),
    B.Q.eq_refl(B.Q.one()))
  +hR = B.Q.mul_congr_r(B.Q.four(),
    B.Q.add(B.Q.sq(B.Q.sq(s)), B.Q.one()),
    B.Q.add(B.Q.sq(B.Q.sq(B.Q.add(B.Q.three(), t))), B.Q.one()),
    B.Q.add_congr(B.Q.sq(B.Q.sq(s)), B.Q.sq(B.Q.sq(B.Q.add(B.Q.three(), t))), B.Q.one(), B.Q.one(),
      B.Q.mul_congr(B.Q.sq(s), B.Q.sq(B.Q.add(B.Q.three(), t)), B.Q.sq(s), B.Q.sq(B.Q.add(B.Q.three(), t)),
        B.Q.mul_congr(s, B.Q.add(B.Q.three(), t), s, B.Q.add(B.Q.three(), t), h_s, h_s),
        B.Q.mul_congr(s, B.Q.add(B.Q.three(), t), s, B.Q.add(B.Q.three(), t), h_s, h_s)),
      B.Q.eq_refl(B.Q.one())))
  B.Q.le_rw(
    B.Q.add(B.Q.sq(B.Q.sq(B.Q.add(B.Q.four(), t))), B.Q.one()),
    B.Q.add(B.Q.sq(B.Q.sq(s1)), B.Q.one()),
    B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(B.Q.add(B.Q.three(), t))), B.Q.one())),
    B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(s)), B.Q.one())),
    B.Q.eq_sym(B.Q.add(B.Q.sq(B.Q.sq(s1)), B.Q.one()), B.Q.add(B.Q.sq(B.Q.sq(B.Q.add(B.Q.four(), t))), B.Q.one()), hL),
    B.Q.eq_sym(B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(s)), B.Q.one())),
      B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(B.Q.add(B.Q.three(), t))), B.Q.one())), hR),
    hpoly)

def pow2_q_add2(+n: Nat) -> B.Q.eq(B.Q.mul(B.Q.four(), pow2_q(n)), pow2_q(2n+n)):
  +h1 = pow2_q_succ(n)
  +h2 = pow2_q_succ(1n+n)
  +env = {Con{pow2_q(n), Con{pow2_q(1n+n), Con{pow2_q(2n+n), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QV{2},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{2}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, h2},
    Con{R.EqHyp{R.QC{B.Q.neg(B.Q.two())}, R.QV{1}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, h1}, Nil{}}}, {==})

def q_lt_mul_pos_l(+c: B.Q, +a: B.Q, +b: B.Q, hc: B.Q.pos(c), hlt: B.Q.lt(a, b)) -> B.Q.lt(B.Q.mul(c, a), B.Q.mul(c, b)):
  +env = {Con{c, Con{a, Con{b, Nil{}}}} : R.QEnv()}
  R.Ring.q_lt_farkas(env, R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}},
    R.LtHyp{R.QV{0}, hc, R.QV{1}, R.QV{2}, hlt},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})

def four_pow_lt_exp(+k: Nat) ->
  B.Q.lt(B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(3n+k))), B.Q.one()), pow2_q(Nat.add(7n, Nat.add(k, k)))):
  match k:
    case 0n:
      B.Q.lt_of_dec(B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(3n))), B.Q.one()), pow2_q(7n), {==})
    case 1n+p:
      +ih = four_pow_lt_exp(p)
      +h4 = quartic_step_le_4x(p)
      +h4lt = q_lt_mul_pos_l(B.Q.four(),
        B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(3n+p))), B.Q.one()),
        pow2_q(Nat.add(7n, Nat.add(p, p))),
        B.Q.pos_four(), ih)
      +hstep = B.Q.le_lt_trans(
        B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(4n+p))), B.Q.one()),
        B.Q.mul(B.Q.four(), B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(3n+p))), B.Q.one())),
        B.Q.mul(B.Q.four(), pow2_q(Nat.add(7n, Nat.add(p, p)))),
        h4, h4lt)
      +h2 = pow2_q_add2(Nat.add(7n, Nat.add(p, p)))
      +eexp = Equal.cong(Nat, Nat, t => Nat.add(7n, t),
        2n+Nat.add(p, p), Nat.add(1n+p, 1n+p),
        Equal.cong(Nat, Nat, t => 1n+t, 1n+Nat.add(p, p), Nat.add(p, 1n+p),
          Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), N.nat_add_succ_r(p, p))))
      +h2_rew = B.Q.eq_trans(
        B.Q.mul(B.Q.four(), pow2_q(Nat.add(7n, Nat.add(p, p)))),
        pow2_q(2n+Nat.add(7n, Nat.add(p, p))),
        pow2_q(Nat.add(7n, Nat.add(1n+p, 1n+p))),
        h2,
        B.Eq.subst(Nat, t => B.Q.eq(pow2_q(2n+Nat.add(7n, Nat.add(p, p))), pow2_q(t)),
          2n+Nat.add(7n, Nat.add(p, p)), Nat.add(7n, Nat.add(1n+p, 1n+p)),
          Equal.trans(Nat, 2n+Nat.add(7n, Nat.add(p, p)), Nat.add(7n, 2n+Nat.add(p, p)),
            Nat.add(7n, Nat.add(1n+p, 1n+p)),
            Equal.trans(Nat, Nat.add(2n, Nat.add(7n, Nat.add(p, p))),
              Nat.add(Nat.add(2n, 7n), Nat.add(p, p)),
              Nat.add(7n, Nat.add(2n, Nat.add(p, p))),
              Equal.sym(Nat, Nat.add(Nat.add(2n, 7n), Nat.add(p, p)), Nat.add(2n, Nat.add(7n, Nat.add(p, p))),
                N.nat_add_assoc(2n, 7n, Nat.add(p, p))),
              N.nat_add_assoc(7n, 2n, Nat.add(p, p))),
            eexp),
          B.Q.eq_refl(pow2_q(2n+Nat.add(7n, Nat.add(p, p))))))
      B.Q.lt_rw(
        B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(4n+p))), B.Q.one()),
        B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(4n+p))), B.Q.one()),
        B.Q.mul(B.Q.four(), pow2_q(Nat.add(7n, Nat.add(p, p)))),
        pow2_q(Nat.add(7n, Nat.add(1n+p, 1n+p))),
        B.Q.eq_refl(B.Q.add(B.Q.sq(B.Q.sq(N.q_of_nat(4n+p))), B.Q.one())),
        h2_rew, hstep)

# MASTER UNIQUENESS THEOREM: For EVERY seed `s = 3 + k >= 3`, Level 2 strictly overflows room `s^4`!
#   `(s^2)^2 < 2^(2^s - 1) - 1`!
def ch_seed_ge3_overflows(+k: Nat) ->
  B.Q.lt(B.Q.sq(B.Q.sq(N.q_of_nat(3n+k))), ch_next_q(N.nat_pred(H.pow2(3n+k)))):
  +s4 = B.Q.sq(B.Q.sq(N.q_of_nat(3n+k)))
  +p_lin = pow2_q(Nat.add(7n, Nat.add(k, k)))
  +p_exp = pow2_q(N.nat_pred(H.pow2(3n+k)))
  +hlt = B.Q.lt_le_trans(B.Q.add(s4, B.Q.one()), p_lin, p_exp,
    four_pow_lt_exp(k), pow2_q_mono(Nat.add(7n, Nat.add(k, k)), N.nat_pred(H.pow2(3n+k)), linear_le_ch_next(k)))
  +env = {Con{s4, Con{p_exp, Nil{}}} : R.QEnv()}
  R.Ring.q_lt_farkas(env, R.QV{0}, R.QSub{R.QV{1}, R.QC{B.Q.one()}},
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QAdd{R.QV{0}, R.QC{B.Q.one()}}, R.QV{1}, hlt},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})

# ----------------------------------------------------------------------------
# 2. Deterministic Machine-Checked `F_2` Discrimination-Closure Construction
#    (Upgrades `59a7357:hierarchy.py` from random search to zero-axiom proofs!)
# ----------------------------------------------------------------------------

def bxor(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}: b
    case True{}:
      match b:
        case False{}: True{}
        case True{}: False{}

def band(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}: False{}
    case True{}: b

def bor(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: True{}
    case False{}: b

def beq(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}: True{}
    case True{} True{}: True{}
    case _ _: False{}

type V2 is Data:
  V2{x0: Bool, x1: Bool}

type M2 is Data:
  M2{r0: V2, r1: V2}

def v2_eq(a: V2, b: V2) -> Bool:
  V2{a0, a1} = a
  V2{b0, b1} = b
  band(beq(a0, b0), beq(a1, b1))

def v2_dot(a: V2, b: V2) -> Bool:
  V2{a0, a1} = a
  V2{b0, b1} = b
  bxor(band(a0, b0), band(a1, b1))

def m2_mul(m: M2, +v: V2) -> V2:
  M2{r0, r1} = m
  V2{v2_dot(r0, v), v2_dot(r1, v)}

def m2_fixes(m: M2, +v: V2) -> Bool:
  v2_eq(m2_mul(m, v), v)

# Level 1 deterministic operators (room 2^2 = 4):
def f2_M1() -> M2: M2{V2{True{}, True{}}, V2{False{}, True{}}}
def f2_M2() -> M2: M2{V2{True{}, False{}}, V2{True{}, True{}}}
def f2_M3() -> M2: M2{V2{True{}, False{}}, V2{False{}, True{}}}

def v2_10() -> V2: V2{True{}, False{}}
def v2_01() -> V2: V2{False{}, True{}}
def v2_11() -> V2: V2{True{}, True{}}

# Exact fixed-point verification of all 3 closed subsets of F_2^2 by `{==}`:
def f2_L1_fixes_exact() ->
  {(m2_fixes(f2_M1(), v2_10()), m2_fixes(f2_M1(), v2_01()), m2_fixes(f2_M1(), v2_11()),
    m2_fixes(f2_M2(), v2_10()), m2_fixes(f2_M2(), v2_01()), m2_fixes(f2_M2(), v2_11()),
    m2_fixes(f2_M3(), v2_10()), m2_fixes(f2_M3(), v2_01()), m2_fixes(f2_M3(), v2_11()))
   ==
   (True{}, False{}, False{},
    False{}, True{}, False{},
    True{}, True{}, True{})
   : Bool & Bool & Bool & Bool & Bool & Bool & Bool & Bool & Bool}:
  {==}

# Universal `F_2` linear independence of `{M1, M2, M3}` in `F_2^4`:
#   Flattened: M1=(1,1,0,1), M2=(1,0,1,1), M3=(1,0,0,1).
#   For ALL `c1, c2, c3 : Bool`, if `c1*M1 + c2*M2 + c3*M3 == (0,0,0,0)` then `c1 = c2 = c3 = False`!
def f2_L1_lin_indep(+c1: Bool, +c2: Bool, +c3: Bool,
  h0: {bxor(c1, bxor(c2, c3)) == False{} : Bool},
  h1: {c1 == False{} : Bool},
  h2: {c2 == False{} : Bool}
) -> B.PAnd<&2, &2, {c1 == False{} : Bool}, B.PAnd<&2, &2, {c2 == False{} : Bool}, {c3 == False{} : Bool}>>:
  match c1 c2 c3 h0 h1 h2:
    case False{} False{} False{} _ _ _: B.AndIntro{{==}, B.AndIntro{{==}, {==}}}
    case False{} False{} True{} h _ _: B.Empty.elim(B.PAnd<&2, &2, {False{} == False{} : Bool}, B.PAnd<&2, &2, {False{} == False{} : Bool}, {True{} == False{} : Bool}>>, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, h)))
    case True{} _ _ _ h _: B.Empty.elim(B.PAnd<&2, &2, {True{} == False{} : Bool}, B.PAnd<&2, &2, {c2 == False{} : Bool}, {c3 == False{} : Bool}>>, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, h)))
    case False{} True{} _ _ _ h: B.Empty.elim(B.PAnd<&2, &2, {False{} == False{} : Bool}, B.PAnd<&2, &2, {True{} == False{} : Bool}, {c3 == False{} : Bool}>>, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, h)))

# Level 2 (`d = 4`, room `4^2 = 16`): 7 explicit `4 x 4` `F_2` operators `A1..A7`!
type V4 is Data:
  V4{x0: Bool, x1: Bool, x2: Bool, x3: Bool}

type M4 is Data:
  M4{r0: V4, r1: V4, r2: V4, r3: V4}

def v4_eq(a: V4, b: V4) -> Bool:
  V4{a0, a1, a2, a3} = a
  V4{b0, b1, b2, b3} = b
  band(band(beq(a0, b0), beq(a1, b1)), band(beq(a2, b2), beq(a3, b3)))

def v4_xor(a: V4, b: V4) -> V4:
  V4{a0, a1, a2, a3} = a
  V4{b0, b1, b2, b3} = b
  V4{bxor(a0, b0), bxor(a1, b1), bxor(a2, b2), bxor(a3, b3)}

def v4_dot(a: V4, b: V4) -> Bool:
  V4{a0, a1, a2, a3} = a
  V4{b0, b1, b2, b3} = b
  bxor(bxor(band(a0, b0), band(a1, b1)), bxor(band(a2, b2), band(a3, b3)))

def m4_mul(m: M4, +v: V4) -> V4:
  M4{r0, r1, r2, r3} = m
  V4{v4_dot(r0, v), v4_dot(r1, v), v4_dot(r2, v), v4_dot(r3, v)}

def m4_fixes(m: M4, +v: V4) -> Bool:
  v4_eq(m4_mul(m, v), v)

def m2_flatten(m: M2) -> V4:
  M2{V2{a, b}, V2{c, d}} = m
  V4{a, b, c, d}

def l1_v1() -> V4: m2_flatten(f2_M1())
def l1_v2() -> V4: m2_flatten(f2_M2())
def l1_v3() -> V4: m2_flatten(f2_M3())

def v4_0000() -> V4: V4{False{}, False{}, False{}, False{}}
def v4_1000() -> V4: V4{True{}, False{}, False{}, False{}}
def v4_0100() -> V4: V4{False{}, True{}, False{}, False{}}
def v4_1100() -> V4: V4{True{}, True{}, False{}, False{}}
def v4_0110() -> V4: V4{False{}, True{}, True{}, False{}}
def v4_1011() -> V4: V4{True{}, False{}, True{}, True{}}
def v4_0001() -> V4: V4{False{}, False{}, False{}, True{}}

# The 7 deterministic Level-2 `4 x 4` F_2 discrimination-closure operators:
def f2_A1() -> M4: M4{v4_1000(), v4_1000(), v4_0000(), v4_1000()}
def f2_A2() -> M4: M4{v4_1000(), v4_0000(), v4_1000(), v4_1000()}
def f2_A3() -> M4: M4{v4_1000(), v4_0100(), v4_1100(), v4_1000()}
def f2_A4() -> M4: M4{v4_1000(), v4_0000(), v4_0000(), v4_1000()}
def f2_A5() -> M4: M4{v4_1000(), v4_0100(), v4_0000(), v4_1000()}
def f2_A6() -> M4: M4{v4_1000(), v4_0100(), v4_0110(), v4_1000()}
def f2_A7() -> M4: M4{v4_1000(), v4_0100(), v4_1011(), v4_0001()}

# Exhaustive check over ALL 15 nonzero vectors of F_2^4: does `Fix(A_k)` match the exact closed set `S_k`?
def v4_of_bits(b0: Bool, b1: Bool, b2: Bool, b3: Bool) -> V4: V4{b0, b1, b2, b3}

def in_span3(+m1: Bool, +m2: Bool, +m3: Bool, +v: V4) -> Bool:
  # Check if `v` equals a nonempty subset xor-sum of `{l1_v1, l1_v2, l1_v3}` enabled by mask `(m1, m2, m3)`!
  +s1 = l1_v1()
  +s2 = l1_v2()
  +s3 = l1_v3()
  +c1 = band(m1, v4_eq(v, s1))
  +c2 = band(m2, v4_eq(v, s2))
  +c3 = band(m3, v4_eq(v, s3))
  +c12 = band(band(m1, m2), v4_eq(v, v4_xor(s1, s2)))
  +c13 = band(band(m1, m3), v4_eq(v, v4_xor(s1, s3)))
  +c23 = band(band(m2, m3), v4_eq(v, v4_xor(s2, s3)))
  +c123 = band(band(m1, band(m2, m3)), v4_eq(v, v4_xor(s1, v4_xor(s2, s3))))
  # OR across the 7 possibilities:
  bor(c1, bor(c2, bor(c3, bor(c12, bor(c13, bor(c23, c123))))))

def vec_matches(+a: M4, +m1: Bool, +m2: Bool, +m3: Bool, b0: Bool, b1: Bool, b2: Bool, b3: Bool) -> Bool:
  +v = v4_of_bits(b0, b1, b2, b3)
  beq(m4_fixes(a, v), in_span3(m1, m2, m3, v))

def all_15_match(+a: M4, +m1: Bool, +m2: Bool, +m3: Bool) -> Bool:
  band(
    band(band(vec_matches(a, m1, m2, m3, True{}, False{}, False{}, False{}),
              vec_matches(a, m1, m2, m3, False{}, True{}, False{}, False{})),
         band(vec_matches(a, m1, m2, m3, True{}, True{}, False{}, False{}),
              vec_matches(a, m1, m2, m3, False{}, False{}, True{}, False{}))),
  band(
    band(band(vec_matches(a, m1, m2, m3, True{}, False{}, True{}, False{}),
              vec_matches(a, m1, m2, m3, False{}, True{}, True{}, False{})),
         band(vec_matches(a, m1, m2, m3, True{}, True{}, True{}, False{}),
              vec_matches(a, m1, m2, m3, False{}, False{}, False{}, True{}))),
  band(
    band(band(vec_matches(a, m1, m2, m3, True{}, False{}, False{}, True{}),
              vec_matches(a, m1, m2, m3, False{}, True{}, False{}, True{})),
         band(vec_matches(a, m1, m2, m3, True{}, True{}, False{}, True{}),
              vec_matches(a, m1, m2, m3, False{}, False{}, True{}, True{}))),
    band(vec_matches(a, m1, m2, m3, True{}, False{}, True{}, True{}),
         band(vec_matches(a, m1, m2, m3, False{}, True{}, True{}, True{}),
              vec_matches(a, m1, m2, m3, True{}, True{}, True{}, True{}))))))

# Exact `{==}` verification of ALL 7 Level-2 operators across all 15 nonzero vectors of F_2^4:
def f2_L2_all_7_fixes_exact() ->
  {(all_15_match(f2_A1(), True{}, False{}, False{}),
    all_15_match(f2_A2(), False{}, True{}, False{}),
    all_15_match(f2_A3(), True{}, True{}, False{}),
    all_15_match(f2_A4(), False{}, False{}, True{}),
    all_15_match(f2_A5(), True{}, False{}, True{}),
    all_15_match(f2_A6(), False{}, True{}, True{}),
    all_15_match(f2_A7(), True{}, True{}, True{}))
   ==
   (True{}, True{}, True{}, True{}, True{}, True{}, True{})
   : Bool & Bool & Bool & Bool & Bool & Bool & Bool}:
  {==}

# Universal `F_2` triangular linear independence of `{A1..A7}` in `F_2^16`:
# Reading the 7 triangular pivot entries `(2,3), (2,2), (2,1), (2,0), (1,1), (1,0), (0,0)` of
# `sum c_i * A_i == 0` forces `c7 = c6 = c3 = c2 = c5 = c1 = c4 = False` universally!
def bool_xor_false_r(+a: Bool, +b: Bool, hb: {b == False{} : Bool}, h: {bxor(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a b hb h:
    case False{} False{} _ _: {==}
    case True{} False{} _ h0: B.Empty.elim({True{} == False{} : Bool}, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, h0)))
    case _ True{} hb0 _: B.Empty.elim({a == False{} : Bool}, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, hb0)))

def bool_xor_false_l(+a: Bool, +b: Bool, ha: {a == False{} : Bool}, h: {bxor(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a b ha h:
    case False{} False{} _ _: {==}
    case False{} True{} _ h0: B.Empty.elim({True{} == False{} : Bool}, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, h0)))
    case True{} _ ha0 _: B.Empty.elim({b == False{} : Bool}, N.bool_false_ne_true(Equal.sym(Bool, True{}, False{}, ha0)))

def f2_L2_lin_indep(+c1: Bool, +c2: Bool, +c3: Bool, +c4: Bool, +c5: Bool, +c6: Bool, +c7: Bool,
  +h_23: {c7 == False{} : Bool},
  +h_22: {bxor(c6, c7) == False{} : Bool},
  +h_21: {bxor(c3, c6) == False{} : Bool},
  +h_20: {bxor(c2, bxor(c3, c7)) == False{} : Bool},
  +h_11: {bxor(c5, bxor(c3, bxor(c6, c7))) == False{} : Bool},
  +h_10: {c1 == False{} : Bool},
  +h_00: {bxor(c4, bxor(c1, bxor(c2, bxor(c3, bxor(c5, bxor(c6, c7)))))) == False{} : Bool}
) -> B.PAnd<&2, &2, {c1 == False{} : Bool},
     B.PAnd<&2, &2, {c2 == False{} : Bool},
     B.PAnd<&2, &2, {c3 == False{} : Bool},
     B.PAnd<&2, &2, {c4 == False{} : Bool},
     B.PAnd<&2, &2, {c5 == False{} : Bool},
     B.PAnd<&2, &2, {c6 == False{} : Bool}, {c7 == False{} : Bool}>>>>>>:
  +e7 = h_23
  +e6 = bool_xor_false_r(c6, c7, e7, h_22)
  +e3 = bool_xor_false_r(c3, c6, e6, h_21)
  +e37 = B.Eq.subst(Bool, x => {bxor(x, c7) == False{} : Bool}, False{}, c3, Equal.sym(Bool, c3, False{}, e3), e7)
  +e2 = bool_xor_false_r(c2, bxor(c3, c7), e37, h_20)
  +e367 = B.Eq.subst(Bool, x => {bxor(x, bxor(c6, c7)) == False{} : Bool}, False{}, c3, Equal.sym(Bool, c3, False{}, e3), h_22)
  +e5 = bool_xor_false_r(c5, bxor(c3, bxor(c6, c7)), e367, h_11)
  +e1 = h_10
  +e567 = B.Eq.subst(Bool, x => {bxor(x, bxor(c6, c7)) == False{} : Bool}, False{}, c5, Equal.sym(Bool, c5, False{}, e5), h_22)
  +e3567 = B.Eq.subst(Bool, x => {bxor(x, bxor(c5, bxor(c6, c7))) == False{} : Bool}, False{}, c3, Equal.sym(Bool, c3, False{}, e3), e567)
  +e23567 = B.Eq.subst(Bool, x => {bxor(x, bxor(c3, bxor(c5, bxor(c6, c7)))) == False{} : Bool}, False{}, c2, Equal.sym(Bool, c2, False{}, e2), e3567)
  +e123567 = B.Eq.subst(Bool, x => {bxor(x, bxor(c2, bxor(c3, bxor(c5, bxor(c6, c7))))) == False{} : Bool}, False{}, c1, Equal.sym(Bool, c1, False{}, e1), e23567)
  +e4 = bool_xor_false_r(c4, bxor(c1, bxor(c2, bxor(c3, bxor(c5, bxor(c6, c7))))), e123567, h_00)
  B.AndIntro{e1, B.AndIntro{e2, B.AndIntro{e3, B.AndIntro{e4, B.AndIntro{e5, B.AndIntro{e6, e7}}}}}}

# ----------------------------------------------------------------------------
# 3. Democratic 1-Generation Trace Normalization (`k_Y = 5/3`, `s2w(UV) = 3/8`)
#    Directly from Rung 10 (`ToE/up_quark/`) anomaly-unique fermion charges!
# ----------------------------------------------------------------------------

# Rung 10 uses `Y_Rung10 = 2 * Y_SM` (so `Q = T_3 + Y_SM`, `Y_SM = Y_Rung10 / 2`):
def ysm_L() -> B.Q: B.Q.mul(B.Q.half(), Up.y_L())
def ysm_eRc() -> B.Q: B.Q.mul(B.Q.half(), Up.y_eRc())
def ysm_QL() -> B.Q: B.Q.mul(B.Q.half(), Up.y_QL())
def ysm_uRc() -> B.Q: B.Q.mul(B.Q.half(), Up.y_uRc())
def ysm_dRc() -> B.Q: B.Q.mul(B.Q.half(), Up.y_dRc())

# 1-generation Weyl traces over all 15 chiral Weyl fermions (plus neutral `nu_R` = 0):
#   - `SU(3)_c`: 4 fundamental triplets (`u_L, d_L, u_R^c, d_R^c`) each with `T_F = 1/2` -> `2`
#   - `SU(2)_L`: 1 lepton doublet + 3 color quark doublets = 4 doublets each with `T_F = 1/2` -> `2`
#   - `U(1)_Y`: `2*Y(L)^2 + 1*Y(eRc)^2 + 6*Y(QL)^2 + 3*Y(uRc)^2 + 3*Y(dRc)^2` -> `10/3`
#   - `Q_EM`:   `2*Q(e)^2 + 6*Q(u)^2 + 6*Q(d)^2` (L + R) -> `16/3`
def tr_gen_su3_sq() -> B.Q: B.Q.mul(B.Q.four(), B.Q.half())
def tr_gen_su2_sq() -> B.Q: B.Q.mul(B.Q.add(B.Q.one(), B.Q.three()), B.Q.half())

def tr_gen_y_sq() -> B.Q:
  B.Q.add(B.Q.mul(B.Q.two(), B.Q.sq(ysm_L())),
  B.Q.add(B.Q.sq(ysm_eRc()),
  B.Q.add(B.Q.mul(B.Q.six(), B.Q.sq(ysm_QL())),
  B.Q.add(B.Q.mul(B.Q.three(), B.Q.sq(ysm_uRc())),
          B.Q.mul(B.Q.three(), B.Q.sq(ysm_dRc()))))))

def tr_gen_q_sq() -> B.Q:
  B.Q.add(B.Q.mul(B.Q.two(), B.Q.sq(El.q_electron())),
  B.Q.add(B.Q.mul(B.Q.six(), B.Q.sq(Up.q_u())),
          B.Q.mul(B.Q.six(), B.Q.sq(Up.q_d()))))

def tr_gen_t3_y() -> B.Q:
  B.Q.add(
    B.Q.add(B.Q.mul(B.Q.half(), ysm_L()), B.Q.mul(B.Q.neg(B.Q.half()), ysm_L())),
    B.Q.mul(B.Q.three(), B.Q.add(B.Q.mul(B.Q.half(), ysm_QL()), B.Q.mul(B.Q.neg(B.Q.half()), ysm_QL()))))

def tr_gen_su3_eq_2() -> B.Q.eq(tr_gen_su3_sq(), B.Q.two()): {==}
def tr_gen_su2_eq_2() -> B.Q.eq(tr_gen_su2_sq(), B.Q.two()): {==}
def tr_gen_y_eq_10_3() -> B.Q.eq(tr_gen_y_sq(), M.q_frac(B.Pos.ten(), B.Pos.three())): {==}
def tr_gen_q_eq_16_3() -> B.Q.eq(tr_gen_q_sq(), M.q_frac(Gl.pos_16(), B.Pos.three())): {==}
def tr_gen_t3_y_orthogonal() -> B.Q.eq(tr_gen_t3_y(), B.Q.zero()): {==}
def tr_gen_q_pythagoras() -> B.Q.eq(tr_gen_q_sq(), B.Q.add(tr_gen_su2_sq(), tr_gen_y_sq())): {==}

# Unique democratic kinetic normalization `k_Y = Tr(Y^2)/Tr(T_3^2) == 5/3` and `s2w(UV) = Tr(T_3^2)/Tr(Q^2) == 3/8`!
def k_y_derived() -> B.Q: B.Q.div(tr_gen_y_sq(), tr_gen_su2_sq())
def c1_sq_derived() -> B.Q: B.Q.div(tr_gen_su2_sq(), tr_gen_y_sq())
def s2w_uv_derived() -> B.Q: B.Q.div(tr_gen_su2_sq(), tr_gen_q_sq())

def k_y_eq_five_thirds() -> B.Q.eq(k_y_derived(), M.q_frac(B.Pos.five(), B.Pos.three())): {==}
def s2w_uv_eq_three_eighths() -> B.Q.eq(s2w_uv_derived(), M.q_frac(B.Pos.three(), B.Pos.eight())): {==}

# Electroweak inverse-coupling identity: `1/a_EM = k_Y*(1/a_1) + 1/a_2`,
# and whenever `a_1 == a_2` (equal trace-normalized couplings `a_u > 0`), `sin^2(theta_W) == 3/8`!
def inv_a_em_of(+x1: B.Q, +x2: B.Q) -> B.Q: B.Q.add(B.Q.mul(k_y_derived(), x1), x2)
def s2w_of(+x1: B.Q, +x2: B.Q) -> B.Q: B.Q.div(x2, inv_a_em_of(x1, x2))

def equal_couplings_force_s2w_3_8(+au: B.Q, hau: B.Q.pos(au)) ->
  B.Q.eq(B.Q.mul(B.Q.eight(), au), B.Q.mul(B.Q.three(), inv_a_em_of(au, au))):
  +env = {Con{au, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q.eight()}, R.QV{0}},
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{k_y_derived()}, R.QV{0}}, R.QV{0}}}, {==})

# ----------------------------------------------------------------------------
# 4. Complete 1-Loop SM Gauge Beta Vector & Universal Fermion Cancellation
#    Built STRICTLY from `ToE/loops/loops.bend` (`Lp.b0_*`) — ZERO smuggling!
# ----------------------------------------------------------------------------
# Sign convention: `d(1/alpha_i)/d(ln Q) = -b_i / (2*pi)` (standard GUT/PDG sign):
#   `b_gauge(C_A) = -Lp.b0_gauge_unit() * C_A`      (`-(11/3)*C_A`)
#   `b_weyl(T_W)  = -(1/2)*Lp.b0_dirac_unit() * T_W` (`+(2/3)*T_W`)
#   `b_scal(T_S)  = -Lp.b0_complex_scalar_unit() * T_S` (`+(1/3)*T_S`)
# ZERO hardcoded `11/3`, `2/3`, `4/3`, `1/3`, `41/10`, `-19/6`, or `-7`!

def b_gauge_coef(+ca: B.Q) -> B.Q: B.Q.mul(B.Q.neg(Lp.b0_gauge_unit()), ca)
def b_weyl_coef(+tw: B.Q) -> B.Q: B.Q.mul(B.Q.mul(B.Q.neg(B.Q.half()), Lp.b0_dirac_unit()), tw)
def b_scal_coef(+ts: B.Q) -> B.Q: B.Q.mul(B.Q.neg(Lp.b0_complex_scalar_unit()), ts)

# 1-generation fermion contribution to each of the 3 SM gauge couplings:
def b_gen_1() -> B.Q: B.Q.mul(c1_sq_derived(), b_weyl_coef(tr_gen_y_sq()))
def b_gen_2() -> B.Q: b_weyl_coef(tr_gen_su2_sq())
def b_gen_3() -> B.Q: b_weyl_coef(tr_gen_su3_sq())

# UNIVERSAL GENERATION DEMOCRACY: EVERY complete SM generation contributes identically `+4/3`!
def b_gen_all_four_thirds() ->
  B.PAnd<&2, &2, B.Q.eq(b_gen_1(), B.Q.four_thirds()),
  B.PAnd<&2, &2, B.Q.eq(b_gen_2(), B.Q.four_thirds()),
                 B.Q.eq(b_gen_3(), B.Q.four_thirds())>>:
  B.AndIntro{{==}, B.AndIntro{{==}, {==}}}

# 1 complex Higgs doublet `(1, 2, Y = 1/2)` contribution:
#   `T_S(SU3) = 0`, `T_S(SU2) = 1/2`, `T_S(Y) = 2*(1/2)^2 = 1/2`, `T_S(U1_1) = (3/5)*(1/2) = 3/10`
def b_higgs_1() -> B.Q: B.Q.mul(c1_sq_derived(), b_scal_coef(B.Q.half()))
def b_higgs_2() -> B.Q: b_scal_coef(B.Q.half())
def b_higgs_3() -> B.Q: b_scal_coef(B.Q.zero())

# Full 1-loop SM gauge beta vector as exact functions of `(ng, nh)`:
def b1_of(+ng: B.Q, +nh: B.Q) -> B.Q:
  B.Q.add(b_gauge_coef(Gl.u1_C_A()), B.Q.add(B.Q.mul(ng, b_gen_1()), B.Q.mul(nh, b_higgs_1())))

def b2_of(+ng: B.Q, +nh: B.Q) -> B.Q:
  B.Q.add(b_gauge_coef(Gl.su2_C_A()), B.Q.add(B.Q.mul(ng, b_gen_2()), B.Q.mul(nh, b_higgs_2())))

def b3_of(+ng: B.Q, +nh: B.Q) -> B.Q:
  B.Q.add(b_gauge_coef(Gl.su3_C_A()), B.Q.add(B.Q.mul(ng, b_gen_3()), B.Q.mul(nh, b_higgs_3())))

# UNIVERSAL FERMION CANCELLATION THEOREM:
# For ALL `ng, nh : B.Q`, ALL 24 fermions drop out identically from `(b1 - b2)` and `(b2 - b3)`!
def q_22_3() -> B.Q: M.q_frac(M.pos_d(B.Pos.two(), B.Pos.two()), B.Pos.three())
def q_11_3() -> B.Q: M.q_frac(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.three())
def q_1_15() -> B.Q: M.q_frac(B.Pos.one(), B.Pos.fifteen())
def q_1_6() -> B.Q: M.q_frac(B.Pos.one(), B.Pos.six())

def b1_sub_b2_ng_independent(+ng: B.Q, +nh: B.Q) ->
  B.Q.eq(B.Q.sub(b1_of(ng, nh), b2_of(ng, nh)), B.Q.sub(q_22_3(), B.Q.mul(q_1_15(), nh))):
  +env = {Con{ng, Con{nh, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QSub{
      R.QAdd{R.QC{b_gauge_coef(Gl.u1_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_1()}}, R.QMul{R.QV{1}, R.QC{b_higgs_1()}}}},
      R.QAdd{R.QC{b_gauge_coef(Gl.su2_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_2()}}, R.QMul{R.QV{1}, R.QC{b_higgs_2()}}}}},
    R.QSub{R.QC{q_22_3()}, R.QMul{R.QC{q_1_15()}, R.QV{1}}}, {==})

def b2_sub_b3_ng_independent(+ng: B.Q, +nh: B.Q) ->
  B.Q.eq(B.Q.sub(b2_of(ng, nh), b3_of(ng, nh)), B.Q.add(q_11_3(), B.Q.mul(q_1_6(), nh))):
  +env = {Con{ng, Con{nh, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QSub{
      R.QAdd{R.QC{b_gauge_coef(Gl.su2_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_2()}}, R.QMul{R.QV{1}, R.QC{b_higgs_2()}}}},
      R.QAdd{R.QC{b_gauge_coef(Gl.su3_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_3()}}, R.QMul{R.QV{1}, R.QC{b_higgs_3()}}}}},
    R.QAdd{R.QC{q_11_3()}, R.QMul{R.QC{q_1_6()}, R.QV{1}}}, {==})

# Instantiate at proved `N_g = 3` (Rungs 2/5/15) and `N_H = 1` (Rung 8):
def b1_sm() -> B.Q: b1_of(B.Q.three(), B.Q.one())
def b2_sm() -> B.Q: b2_of(B.Q.three(), B.Q.one())
def b3_sm() -> B.Q: b3_of(B.Q.three(), B.Q.one())
def bY_sm() -> B.Q: B.Q.mul(k_y_derived(), b1_sm())

def q_41_10() -> B.Q: M.q_frac(M.pos_d(B.Pos.four(), B.Pos.one()), B.Pos.ten())
def q_neg_19_6() -> B.Q: B.Q.neg(M.q_frac(M.pos_d(B.Pos.one(), B.Pos.nine()), B.Pos.six()))

def sm_beta_vector_exact() ->
  B.PAnd<&2, &2, B.Q.eq(b1_sm(), q_41_10()),
  B.PAnd<&2, &2, B.Q.eq(b2_sm(), q_neg_19_6()),
                 B.Q.eq(b3_sm(), B.Q.neg(B.Q.seven()))>>:
  B.AndIntro{{==}, B.AndIntro{{==}, {==}}}

# Exact sign trichotomy & slope ordering `b_3 < b_2 < 0 < b_1`:
def sm_beta_ordering() ->
  B.PAnd<&2, &2, B.Q.lt(b3_sm(), b2_sm()),
  B.PAnd<&2, &2, B.Q.lt(b2_sm(), B.Q.zero()),
                 B.Q.lt(B.Q.zero(), b1_sm())>>:
  B.AndIntro{
    B.Q.lt_of_dec(b3_sm(), b2_sm(), {==}),
    B.AndIntro{
      B.Q.lt_of_dec(b2_sm(), B.Q.zero(), {==}),
      B.Q.lt_of_dec(B.Q.zero(), b1_sm(), {==})}}

# Universal `SU(2)_L` asymptotic freedom ceiling: `b_2(ng, 1) < 0` for ALL `ng <= 5` (broken at `ng = 6`!):
def su2_af_le_5(+ng: B.Q, hle: B.Q.le(ng, B.Q.five())) -> B.Q.lt(b2_of(ng, B.Q.one()), B.Q.zero()):
  +env = {Con{ng, Nil{}} : R.QEnv()}
  +eng = {R.QV{0} : R.QExpr}
  R.Ring.q_lt_farkas(env,
    R.QAdd{R.QC{b_gauge_coef(Gl.su2_C_A())}, R.QAdd{R.QMul{eng, R.QC{b_gen_2()}}, R.QMul{R.QC{B.Q.one()}, R.QC{b_higgs_2()}}}},
    R.QC{B.Q.zero()},
    R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QC{B.Q.zero()}, R.QC{B.Q.half()}, B.Q.pos_half()},
    B.Q.zero(), B.Q.nonneg_zero(),
    Con{R.LeHyp{R.QC{B.Q.four_thirds()}, B.Q.le_of_dec(B.Q.zero(), B.Q.four_thirds(), {==}), eng, R.QC{B.Q.five()}, hle}, Nil{}},
    Nil{}, Nil{}, {==})

# Negative control: 6 generations destroys `SU(2)_L` asymptotic freedom (`b_2(6, 1) == +5/6 > 0`)!
def su2_ng6_loses_af() -> B.Q.pos(b2_of(B.Q.six(), B.Q.one())):
  B.Q.lt_of_dec(B.Q.zero(), b2_of(B.Q.six(), B.Q.one()), {==})

# ----------------------------------------------------------------------------
# 5. Exact 1-Loop RG Invariance, Unification B-Ratio `115/218`, IR Ordering,
#    & Pati-Salam `SU(4)_c x SU(2)_L x SU(2)_R` Matching
# ----------------------------------------------------------------------------

def rg_run(+x0: B.Q, +b: B.Q, +t: B.Q) -> B.Q: B.Q.sub(x0, B.Q.mul(b, t))

def rg_inv_123(+x1: B.Q, +x2: B.Q, +x3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.sub(b2, b3), x1),
  B.Q.add(B.Q.mul(B.Q.sub(b3, b1), x2),
          B.Q.mul(B.Q.sub(b1, b2), x3)))

# EXACT 1-LOOP RG-INVARIANCE THEOREM: `rg_inv_123` is strictly conserved across ALL scales `t : B.Q`!
def rg_inv_123_scale_invariant(+x1: B.Q, +x2: B.Q, +x3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q, +t: B.Q) ->
  B.Q.eq(
    rg_inv_123(rg_run(x1, b1, t), rg_run(x2, b2, t), rg_run(x3, b3, t), b1, b2, b3),
    rg_inv_123(x1, x2, x3, b1, b2, b3)):
  +env = {Con{x1, Con{x2, Con{x3, Con{b1, Con{b2, Con{b3, Con{t, Nil{}}}}}}}} : R.QEnv()}
  +ex1 = {R.QV{0} : R.QExpr}; +ex2 = {R.QV{1} : R.QExpr}; +ex3 = {R.QV{2} : R.QExpr}
  +eb1 = {R.QV{3} : R.QExpr}; +eb2 = {R.QV{4} : R.QExpr}; +eb3 = {R.QV{5} : R.QExpr}; +et = {R.QV{6} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QSub{eb2, eb3}, R.QSub{ex1, R.QMul{eb1, et}}},
    R.QAdd{R.QMul{R.QSub{eb3, eb1}, R.QSub{ex2, R.QMul{eb2, et}}},
           R.QMul{R.QSub{eb1, eb2}, R.QSub{ex3, R.QMul{eb3, et}}}}},
    R.QAdd{R.QMul{R.QSub{eb2, eb3}, ex1},
    R.QAdd{R.QMul{R.QSub{eb3, eb1}, ex2},
           R.QMul{R.QSub{eb1, eb2}, ex3}}}, {==})

# Pure-gauge Casimir B-ratio (`N_H = 0`): `(b2 - b3)/(b1 - b2) == 1/2` identically for ALL `ng`!
def b_ratio_pure_gauge_eq_half(+ng: B.Q) ->
  B.Q.eq(B.Q.mul(B.Q.two(), B.Q.sub(b2_of(ng, B.Q.zero()), b3_of(ng, B.Q.zero()))),
         B.Q.sub(b1_of(ng, B.Q.zero()), b2_of(ng, B.Q.zero()))):
  +env = {Con{ng, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QMul{R.QC{B.Q.two()}, R.QSub{
      R.QAdd{R.QC{b_gauge_coef(Gl.su2_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_2()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{b_higgs_2()}}}},
      R.QAdd{R.QC{b_gauge_coef(Gl.su3_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_3()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{b_higgs_3()}}}}}},
    R.QSub{
      R.QAdd{R.QC{b_gauge_coef(Gl.u1_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_1()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{b_higgs_1()}}}},
      R.QAdd{R.QC{b_gauge_coef(Gl.su2_C_A())}, R.QAdd{R.QMul{R.QV{0}, R.QC{b_gen_2()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{b_higgs_2()}}}}},
    {==})

# Exact minimal SM 1-loop Unification Triangle B-ratio (`115/218`):
def b_ratio_sm_derived() -> B.Q:
  B.Q.norm(B.Q.div(B.Q.sub(b2_sm(), b3_sm()), B.Q.sub(b1_sm(), b2_sm())))

def pos_115() -> B.Pos: M.pos_d(M.pos_d(B.Pos.one(), B.Pos.one()), B.Pos.five())
def pos_218() -> B.Pos: M.pos_d(M.pos_d(B.Pos.two(), B.Pos.one()), B.Pos.eight())

def b_ratio_sm_eq_115_218() -> B.Q.eq(b_ratio_sm_derived(), M.q_frac(pos_115(), pos_218())): {==}

# IR ORDERING THEOREM: Starting from ANY equal UV coupling `au > 0` and running down (`dt > 0`,
# so `x_i(IR) = au + b_i * dt`), the derived SM beta slopes STRICTLY force:
#   1. `x3(IR) < x2(IR) < x1(IR)`  (i.e. `alpha_3(IR) > alpha_2(IR) > alpha_1(IR)`!)
#   2. `8 * x2(IR) < 3 * (k_Y * x1(IR) + x2(IR))`  (i.e. `sin^2(theta_W)(IR) < 3/8`!)
def ir_from_uv(+au: B.Q, +b: B.Q, +dt: B.Q) -> B.Q: B.Q.add(au, B.Q.mul(b, dt))

def ir_coupling_ordering_forced(+au: B.Q, +dt: B.Q, +hdt: B.Q.pos(dt)) ->
  B.PAnd<&2, &2,
    B.Q.lt(ir_from_uv(au, b3_sm(), dt), ir_from_uv(au, b2_sm(), dt)),
    B.Q.lt(ir_from_uv(au, b2_sm(), dt), ir_from_uv(au, b1_sm(), dt))>:
  +env = {Con{au, Con{dt, Nil{}}} : R.QEnv()}
  +eau = {R.QV{0} : R.QExpr}; +edt = {R.QV{1} : R.QExpr}
  +h32 = R.Ring.q_lt_farkas(env,
    R.QAdd{eau, R.QMul{R.QC{b3_sm()}, edt}},
    R.QAdd{eau, R.QMul{R.QC{b2_sm()}, edt}},
    R.LtHyp{R.QC{B.Q.sub(b2_sm(), b3_sm())}, B.Q.lt_of_dec(B.Q.zero(), B.Q.sub(b2_sm(), b3_sm()), {==}), R.QC{B.Q.zero()}, edt, hdt},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
  +h21 = R.Ring.q_lt_farkas(env,
    R.QAdd{eau, R.QMul{R.QC{b2_sm()}, edt}},
    R.QAdd{eau, R.QMul{R.QC{b1_sm()}, edt}},
    R.LtHyp{R.QC{B.Q.sub(b1_sm(), b2_sm())}, B.Q.lt_of_dec(B.Q.zero(), B.Q.sub(b1_sm(), b2_sm()), {==}), R.QC{B.Q.zero()}, edt, hdt},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
  B.AndIntro{h32, h21}

def ir_s2w_drops_below_3_8(+au: B.Q, +dt: B.Q, hdt: B.Q.pos(dt)) ->
  B.Q.lt(B.Q.mul(B.Q.eight(), ir_from_uv(au, b2_sm(), dt)),
         B.Q.mul(B.Q.three(), inv_a_em_of(ir_from_uv(au, b1_sm(), dt), ir_from_uv(au, b2_sm(), dt)))):
  +env = {Con{au, Con{dt, Nil{}}} : R.QEnv()}
  +eau = {R.QV{0} : R.QExpr}; +edt = {R.QV{1} : R.QExpr}
  +ex1 = {R.QAdd{eau, R.QMul{R.QC{b1_sm()}, edt}} : R.QExpr}
  +ex2 = {R.QAdd{eau, R.QMul{R.QC{b2_sm()}, edt}} : R.QExpr}
  # 3*(k_Y*x1 + x2) - 8*x2 == 5*(b1 - b2)*dt == (109/3)*dt > 0!
  +coef = B.Q.mul(B.Q.five(), B.Q.sub(b1_sm(), b2_sm()))
  R.Ring.q_lt_farkas(env,
    R.QMul{R.QC{B.Q.eight()}, ex2},
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QMul{R.QC{k_y_derived()}, ex1}, ex2}},
    R.LtHyp{R.QC{coef}, B.Q.lt_of_dec(B.Q.zero(), coef, {==}), R.QC{B.Q.zero()}, edt, hdt},
    B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})

# Pati-Salam `SU(4)_c x SU(2)_L x SU(2)_R` matching (natural `SO(4) = SU(2)_L x SU(2)_R`
# from `ToE/higgs/` + 3 colors & 1 lepton from `ToE/up_quark/`):
#   `1/a_1(M_PS) == (3/5)*(1/a_2R) + (2/5)*(1/a_4)` -> preserves `1/a_1 = 1/a_2 = 1/a_4` at equality!
#   Above `M_PS`, pure gauge + 3 gens give `b_4 = -32/3`, `b_2L = -10/3`, so `b_2L - b_4 == +22/3 > 0`!
def ps_a1_match(+x2r: B.Q, +x4: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(c1_sq_derived(), x2r), B.Q.mul(B.Q.sub(B.Q.one(), c1_sq_derived()), x4))

def ps_match_preserves_unification(+au: B.Q) -> B.Q.eq(ps_a1_match(au, au), au):
  +env = {Con{au, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{R.QC{c1_sq_derived()}, R.QV{0}}, R.QMul{R.QSub{R.QC{B.Q.one()}, R.QC{c1_sq_derived()}}, R.QV{0}}},
    R.QV{0}, {==})

def ps_b4_3gen() -> B.Q: B.Q.add(b_gauge_coef(B.Q.four()), B.Q.mul(B.Q.three(), b_gen_3()))
def ps_b2L_3gen() -> B.Q: B.Q.add(b_gauge_coef(Gl.su2_C_A()), B.Q.mul(B.Q.three(), b_gen_2()))
def ps_converges_above_mps() -> B.Q.eq(B.Q.sub(ps_b2L_3gen(), ps_b4_3gen()), q_22_3()): {==}

# ----------------------------------------------------------------------------
# 6. Constructive 1-Loop QED Running (`M_Z -> m_e` & `M_Z -> 193 GeV`) &
#    Honest Precision Audit (`137` bare + Static Controls)
# ----------------------------------------------------------------------------

# Exact 1-loop fermion QED screening coefficient for unit charge `Q = 1`:
#   `Delta(1/alpha)_f = (1 / (3*pi)) * (2*ln(Q/m_f) - 5/3) = (-(1/4)*Lp.b0_dirac_unit() / pi) * (2*ln(Q/m_f) - 5/3)`!
def qed_1loop_lepton_shift(+k2: Nat, +ratio: B.Q) -> B.Q:
  +coef = B.Q.div(B.Q.mul(B.Q.neg(B.Q.quarter()), Lp.b0_dirac_unit()), Lp.pi_const())
  +bracket = B.Q.sub(B.Q.mul(B.Q.two(), Lp.ln_reduced(k2, ratio)), k_y_derived())
  B.Q.norm(B.Q.mul(coef, bracket))

# Empirical mass ratios `M_Z / m_f` (PDG 2024):
#   `M_Z / m_e   = 91187600 / 511` (`k = 17`), `M_Z / m_mu = 911880 / 1057` (`k = 9`), `M_Z / m_tau = 91188 / 1777` (`k = 5`)
def pos_91187600() -> B.Pos: M.pos_d0(M.pos_d0(M.pos_d(M.pos_d(M.pos_d(M.pos_d(M.pos_d(B.Pos.nine(), B.Pos.one()), B.Pos.one()), B.Pos.eight()), B.Pos.seven()), B.Pos.six())))
def pos_511() -> B.Pos: M.pos_d(M.pos_d(B.Pos.five(), B.Pos.one()), B.Pos.one())
def pos_911880() -> B.Pos: M.pos_d0(Lp.pos_91188_lp())
def pos_1057() -> B.Pos: M.pos_d(M.pos_d(M.pos_d0(B.Pos.one()), B.Pos.five()), B.Pos.seven())
def pos_193000() -> B.Pos: M.pos_d0(M.pos_d0(M.pos_d0(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.nine()), B.Pos.three()))))

def delta_inv_alpha_e_mz() -> B.Q: qed_1loop_lepton_shift(17n, M.q_frac(pos_91187600(), pos_511()))
def delta_inv_alpha_mu_mz() -> B.Q: qed_1loop_lepton_shift(9n, M.q_frac(pos_911880(), pos_1057()))
def delta_inv_alpha_tau_mz() -> B.Q: qed_1loop_lepton_shift(5n, M.q_frac(Lp.pos_91188_lp(), Lp.pos_1777_lp()))

# Total constructive 1-loop 3-lepton QED vacuum-polarization shift `M_Z -> 0` (~4.306):
def delta_inv_alpha_lep_mz_derived() -> B.Q:
  B.Q.norm(B.Q.add(delta_inv_alpha_e_mz(), B.Q.add(delta_inv_alpha_mu_mz(), delta_inv_alpha_tau_mz())))

# Constructive 1-loop QED running UP from empirical `1/alpha(M_Z) = 127.951` to LEP2 `193 GeV`
# (5 active quarks + 3 leptons: `sum(N_c Q^2) = 3 + 3*(4/9 + 1/9 + 1/9 + 4/9 + 1/9) = 20/3`):
def qed_sum_q2_5q3l() -> B.Q:
  B.Q.add(B.Q.mul(B.Q.three(), B.Q.sq(El.q_electron())),
  B.Q.add(B.Q.mul(B.Q.six(), B.Q.sq(Up.q_u())),
          B.Q.mul(B.Q.nine(), B.Q.sq(Up.q_d()))))

def qed_sum_q2_5q3l_eq_20_3() -> B.Q.eq(qed_sum_q2_5q3l(), M.q_frac(M.pos_d0(B.Pos.two()), B.Pos.three())): {==}

def inv_alpha_193_derived(+inv_a_mz: B.Q) -> B.Q:
  # `1/alpha(Q) = 1/alpha(M_Z) - (2/(3*pi)) * sum(N_c Q^2) * ln(Q / M_Z)`
  +slope = B.Q.div(Lp.qed_beta_derived(qed_sum_q2_5q3l()), Lp.pi_const())
  +ln_r = Lp.ln_reduced(1n, M.q_frac(pos_193000(), Lp.pos_91188_lp()))
  B.Q.norm(B.Q.sub(inv_a_mz, B.Q.mul(slope, ln_r)))

# Bare Combinatorial Hierarchy Level 3 sum: `3 + 7 + 127 == 137`
def inv_alpha_ch_bare() -> B.Q: ch_cum3()

# Relative fractional error `|pred - obs| / obs`:
def rel_err(+pred: B.Q, +obs: B.Q) -> B.Q:
  B.Q.norm(B.Q.div(M.q_abs_sub(pred, obs), obs))

# Negative controls:
def b_ratio_pure_gauge_ctrl() -> B.Q: B.Q.half()
def s2w_ky1_ctrl() -> B.Q: B.Q.half()
def inv_alpha_static_ctrl() -> B.Q:
  M.q_frac(M.pos_d(M.pos_d(M.pos_d0(M.pos_d(M.pos_d(B.Pos.one(), B.Pos.three()), B.Pos.seven())), B.Pos.three()), B.Pos.six()), M.pos_1000())

# ----------------------------------------------------------------------------
# 7. Master Zero-Axiom Certificate Bundle (`GaugeCouplingsCert`)
# ----------------------------------------------------------------------------

type GaugeCouplingsCert is Data:
  GaugeCouplingsCert{
    h_ch_137: B.Q.eq(ch_cum3(), q_137()),
    h_ch_stop: B.Q.lt(q_65536(), ch_l4()),
    h_ch_stall: B.Q.eq(ch_next_q(1n), B.Q.one()),
    h_f2_l1: {(m2_fixes(f2_M1(), v2_10()), m2_fixes(f2_M1(), v2_01()), m2_fixes(f2_M1(), v2_11()),
               m2_fixes(f2_M2(), v2_10()), m2_fixes(f2_M2(), v2_01()), m2_fixes(f2_M2(), v2_11()),
               m2_fixes(f2_M3(), v2_10()), m2_fixes(f2_M3(), v2_01()), m2_fixes(f2_M3(), v2_11()))
              == (True{}, False{}, False{}, False{}, True{}, False{}, True{}, True{}, True{})
              : Bool & Bool & Bool & Bool & Bool & Bool & Bool & Bool & Bool},
    h_f2_l2: {(all_15_match(f2_A1(), True{}, False{}, False{}),
               all_15_match(f2_A2(), False{}, True{}, False{}),
               all_15_match(f2_A3(), True{}, True{}, False{}),
               all_15_match(f2_A4(), False{}, False{}, True{}),
               all_15_match(f2_A5(), True{}, False{}, True{}),
               all_15_match(f2_A6(), False{}, True{}, True{}),
               all_15_match(f2_A7(), True{}, True{}, True{}))
              == (True{}, True{}, True{}, True{}, True{}, True{}, True{})
              : Bool & Bool & Bool & Bool & Bool & Bool & Bool},
    h_ky_5_3: B.Q.eq(k_y_derived(), M.q_frac(B.Pos.five(), B.Pos.three())),
    h_s2w_3_8: B.Q.eq(s2w_uv_derived(), M.q_frac(B.Pos.three(), B.Pos.eight())),
    h_b_gen: B.PAnd<&2, &2, B.Q.eq(b_gen_1(), B.Q.four_thirds()),
             B.PAnd<&2, &2, B.Q.eq(b_gen_2(), B.Q.four_thirds()),
                            B.Q.eq(b_gen_3(), B.Q.four_thirds())>>,
    h_b_sm: B.PAnd<&2, &2, B.Q.eq(b1_sm(), q_41_10()),
            B.PAnd<&2, &2, B.Q.eq(b2_sm(), q_neg_19_6()),
                           B.Q.eq(b3_sm(), B.Q.neg(B.Q.seven()))>>,
    h_b_ratio: B.Q.eq(b_ratio_sm_derived(), M.q_frac(pos_115(), pos_218())),
    h_ps_conv: B.Q.eq(B.Q.sub(ps_b2L_3gen(), ps_b4_3gen()), q_22_3()),
    h_su2_ng6: B.Q.pos(b2_of(B.Q.six(), B.Q.one()))
  }

def gauge_couplings_certified() -> GaugeCouplingsCert:
  GaugeCouplingsCert{
    ch_cum3_eq_137(),
    ch_l4_overflows_room65536(),
    ch_seed_one_stalls(),
    f2_L1_fixes_exact(),
    f2_L2_all_7_fixes_exact(),
    k_y_eq_five_thirds(),
    s2w_uv_eq_three_eighths(),
    b_gen_all_four_thirds(),
    sm_beta_vector_exact(),
    b_ratio_sm_eq_115_218(),
    ps_converges_above_mps(),
    su2_ng6_loses_af()
  }
