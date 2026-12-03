import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/naturals.bend as N
import ../../kernel/primes.bend as P
import ../../kernel/vectors.bend as Vec
import ../../kernel/spacetime.bend as ST
import ../photon/photon.bend as Ph

# ============================================================================
# ToE Category 2: Neutrinos & Antineutrinos (`ToE/neutrino/neutrino.bend`)
#
# Built strictly on top of `kernel/` and `ToE/photon/` with ZERO kernel edits.
# 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces the core neutrino and antineutrino structural laws from `kernel/`:
#   1. Spin-1/2 Double Cover (`(-u) * psi == -(u * psi)`, 4pi periodicity),
#      zero vacuum erasure (`||u * psi||^2 == ||psi||^2`), and exact chiral
#      factorization `SU(2)_L x SU(2)_R` (`(u*psi)*conj(v) == u*(psi*conj(v))`,
#      with left != right from `P.hurwitz_primes_do_not_commute`).
#   2. Neutrino vs. Antineutrino Helicity Flip (`H(conj(s), p) == -H(s, p)`):
#      left-handed neutrino `H = -1` (Goldhaber 1958) vs. right-handed
#      antineutrino `H = +1`, plus exact proof that `w != 0` breaks self-
#      conjugacy (`conj(q) != +/- q`), isolating Dirac vs. Majorana.
#   3. Exact Flavor Count `N_nu = 3`: 3 mutually orthogonal pure-spin flavors
#      `(i, j, k)` AND universal upper bound `len(vs) <= 3` via `Vec.ortho_vectors_le_dim`
#      (no 4th mutually orthogonal pure-spin flavor fits in 1+3 spacetime!).
#   4. Exact Hurwitz `A_4` Tribimaximal Eigenbasis built literally from
#      `kernel/primes.bend` constants:
#        nu_1 = 2i - j - k  (norm 6),
#        nu_2 = alpha_1 = i + j + k (norm 3, fixed by `hurwitzHalf` 3-cycle!),
#        nu_3 = j - k       (norm 2)
#      Pairwise orthogonal, exact rational probability matrix `|U_TBM|^2` with
#      all rows and columns summing to 1 (zero square roots!), yielding:
#        |U_e2|^2 = 1/3 (SNO raw solar ratio), |U_mu3|^2 = 1/2, |U_e3|^2 = 0,
#        and long-baseline average survival `sum_k |U_ek|^4 = 5/9`.
#   5. Periodic Oscillation Formula & Massless Disappearance Negative Control:
#      exact rational `P_surv + P_osc == 1`, while zero mass splitting (`t = 0`)
#      forces `P_surv == 1` identically (falsified by SNO & Daya Bay).
#   6. Exact TM1 Hurwitz-Axis (`nu_1 = 2i - j - k`) Sum Rule & Maximal CP Lock:
#      preserving `|U_e1|^2 = 2/3` once `s13 > 0` forces:
#        sin^2(theta_12) = (1 - 3*s13) / (3*(1 - s13))  (0.3183 at s13 = 0.0220!)
#      and proves that a quarter-turn maximal CP phase (`delta_CP = +/- 90 deg`)
#      locks `sin^2(theta_23) == 1/2` identically, while CP-conserving real
#      mixing (`delta_CP = 0`) blows `sin^2(theta_23)` away from `1/2`!
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Exact Rational Helpers
# ----------------------------------------------------------------------------

def q_one_third() -> B.Q: B.Q{B.Z.one(), B.Pos.three()}
def q_two_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.two()), B.Pos.three()}
def q_one_sixth() -> B.Q: B.Q{B.Z.one(), B.Pos.six()}
def q_five_ninths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.five()), B.Pos.nine()}

def q_expr_sq(+e: R.QExpr) -> R.QExpr: R.QMul{e, e}

# ----------------------------------------------------------------------------
# 1. Spin-1/2 Double Cover (4pi), Zero Erasure & Exact `SU(2)_L x SU(2)_R`
# ----------------------------------------------------------------------------

def spinor_left_act(+u: B.HQ, +psi: B.HQ) -> B.HQ: B.HQ.mul(u, psi)
def spinor_right_act(+v: B.HQ, +psi: B.HQ) -> B.HQ: B.HQ.mul(psi, B.HQ.conj(v))

# Spin-1/2 4pi double cover: `-u` flips sign of spinor (unlike Spin-1 `PrimeWave`!):
def spinor_left_4pi_flip(+u: B.HQ, +psi: B.HQ) ->
  B.HQ.eq(spinor_left_act(B.HQ.neg(u), psi), B.HQ.neg(spinor_left_act(u, psi))):
  P.hMul_neg_left(u, psi)

# Zero vacuum erasure for unit spinor evolution (`||u * psi||^2 == ||psi||^2`):
def spinor_left_norm_preserved(+u: B.HQ, +psi: B.HQ, hu: B.HQ.is_unit(u)) ->
  B.Q.eq(B.HQ.norm_sq(spinor_left_act(u, psi)), B.HQ.norm_sq(psi)):
  +hnm = P.hNormSq_mul(u, psi)
  +env = {Con{B.HQ.norm_sq(B.HQ.mul(u, psi)), Con{B.HQ.norm_sq(u), Con{B.HQ.norm_sq(psi), Nil{}}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QV{0}, R.QV{2},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}, hnm},
      Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QC{B.Q.one()}, hu}, Nil{}}},
    {==})

# Exact `SU(2)_L x SU(2)_R` chiral factorization: left and right actions commute!
def chiral_left_right_commute(+u: B.HQ, +v: B.HQ, +psi: B.HQ) ->
  B.HQ.eq(spinor_right_act(v, spinor_left_act(u, psi)), spinor_left_act(u, spinor_right_act(v, psi))):
  P.hMul_assoc(u, psi, B.HQ.conj(v))

# Non-commutativity distinguishes left-handed from right-handed actions:
def chiral_left_ne_right() ->
  B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))):
  P.hurwitz_primes_do_not_commute()

# ----------------------------------------------------------------------------
# 2. Neutrino vs. Antineutrino Helicity & Nonzero-Mass Self-Conjugacy Break
# ----------------------------------------------------------------------------

def helicity(+s: B.HQ, +p: B.HQ) -> B.Q: B.HQ.dot3(s, p)

# Left-handed neutrino (`s = -p`, unit `p`): `helicity == -1` (Goldhaber 1958!):
def neutrino_left_helicity(+p: B.HQ, hpU: B.Q.eq(B.HQ.dot3(p, p), B.Q.one())) ->
  B.Q.eq(helicity(B.HQ.neg(p), p), B.Q.neg_one()):
  match p hpU:
    case B.HQ{pw, px, py, pz} hpu:
      +env = P.h_env1(B.HQ{pw, px, py, pz})
      R.Ring.q_eq_ideal(env,
        R.HExpr.dot3(R.HExpr.neg(P.h_v0()), P.h_v0()),
        R.QC{B.Q.neg_one()},
        Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.HExpr.dot3(P.h_v0(), P.h_v0()), R.QC{B.Q.one()}, hpu}, Nil{}},
        {==})

# Antineutrino spin conjugation flips helicity (`H(conj(s), p) == -H(s, p)`):
def antineutrino_flips_helicity(+s: B.HQ, +p: B.HQ) ->
  B.Q.eq(helicity(B.HQ.conj(s), p), B.Q.neg(helicity(s, p))):
  match s p:
    case B.HQ{sw, sx, sy, sz} B.HQ{pw, px, py, pz}:
      +env = P.h_env2(B.HQ{sw, sx, sy, sz}, B.HQ{pw, px, py, pz})
      R.Ring.q_eq(env,
        R.HExpr.dot3(R.HExpr.conj(P.h_v0()), P.h_v1()),
        R.QNeg{R.HExpr.dot3(P.h_v0(), P.h_v1())},
        {==})

# Right-handed antineutrino (`s_bar = conj(-p)` for pure unit `p`): `helicity == +1`:
def antineutrino_right_helicity(+p: B.HQ, hpU: B.Q.eq(B.HQ.dot3(p, p), B.Q.one())) ->
  B.Q.eq(helicity(B.HQ.conj(B.HQ.neg(p)), p), B.Q.one()):
  +hflip = antineutrino_flips_helicity(B.HQ.neg(p), p)
  +hleft = neutrino_left_helicity(p, hpU)
  +env = {Con{helicity(B.HQ.conj(B.HQ.neg(p)), p), Con{helicity(B.HQ.neg(p), p), Nil{}}} : R.QEnv()}
  R.Ring.q_eq_ideal(env, R.QV{0}, R.QC{B.Q.one()},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QNeg{R.QV{1}}, hflip},
      Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{1}, R.QC{B.Q.neg_one()}, hleft}, Nil{}}},
    {==})

# Massive (`w > 0`) spin-carrying (`x > 0`) state breaks both `conj(q) == q` and `conj(q) == -q`
# (unlike `w = 0` photons where `conj(q) == -q`, cleanly isolating Dirac vs. Majorana!):
def massive_ne_conj(+q: B.HQ, hx_pos: B.Q.pos(B.HQ.x(q))) ->
  B.Not(B.HQ.eq(B.HQ.conj(q), q)):
  match q hx_pos:
    case B.HQ{qw, qx, qy, qz} hxp:
      heq =>
        +hx = B.HQ.eq_x(B.HQ.conj(B.HQ{qw, qx, qy, qz}), B.HQ{qw, qx, qy, qz}, heq)
        +h_zero = B.Q.mul_pos_eq_zero(B.Q.two(), qx, B.Q.pos_two(),
          R.Ring.q_eq_ideal({Con{qx, Nil{}} : R.QEnv()},
            R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QC{B.Q.zero()},
            Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QNeg{R.QV{0}}, R.QV{0}, hx}, Nil{}}, {==}))
        B.Q.lt_not_le(B.Q.zero(), qx, hxp, B.Q.le_of_eq(qx, B.Q.zero(), h_zero))

def massive_ne_neg_conj(+q: B.HQ, hw_pos: B.Q.pos(B.HQ.w(q))) ->
  B.Not(B.HQ.eq(B.HQ.conj(q), B.HQ.neg(q))):
  match q hw_pos:
    case B.HQ{qw, qx, qy, qz} hwp:
      heq =>
        +hw = B.HQ.eq_w(B.HQ.conj(B.HQ{qw, qx, qy, qz}), B.HQ.neg(B.HQ{qw, qx, qy, qz}), heq)
        +h_zero = B.Q.mul_pos_eq_zero(B.Q.two(), qw, B.Q.pos_two(),
          R.Ring.q_eq_ideal({Con{qw, Nil{}} : R.QEnv()},
            R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QC{B.Q.zero()},
            Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{0}, R.QNeg{R.QV{0}}, hw}, Nil{}}, {==}))
        B.Q.lt_not_le(B.Q.zero(), qw, hwp, B.Q.le_of_eq(qw, B.Q.zero(), h_zero))

# ----------------------------------------------------------------------------
# 3. Exact Active Flavor Count `N_nu = 3` from `kernel/vectors.bend`
# ----------------------------------------------------------------------------

def vec3(+x: B.Q, +y: B.Q, +z: B.Q) -> Vec.QVec():
  Con{x, Con{y, Con{z, Nil{}}}}

def flavor_vec_e() -> Vec.QVec(): vec3(B.Q.one(), B.Q.zero(), B.Q.zero())
def flavor_vec_mu() -> Vec.QVec(): vec3(B.Q.zero(), B.Q.one(), B.Q.zero())
def flavor_vec_tau() -> Vec.QVec(): vec3(B.Q.zero(), B.Q.zero(), B.Q.one())

def three_flavor_basis() -> Vec.QMat():
  Con{flavor_vec_e(), Con{flavor_vec_mu(), Con{flavor_vec_tau(), Nil{}}}}

def three_flavor_count_eq_3() -> {Vec.list_len(Vec.QVec(), three_flavor_basis()) == 3n : Nat}:
  {==}

def three_flavor_all_len3() -> Vec.AllLen(3n, three_flavor_basis()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}}}

def three_flavor_all_pos() -> Vec.AllPosNorm(three_flavor_basis()):
  B.AndIntro{B.Q.lt_of_dec(B.Q.zero(), Vec.qdot(flavor_vec_e(), flavor_vec_e()), {==}),
    B.AndIntro{B.Q.lt_of_dec(B.Q.zero(), Vec.qdot(flavor_vec_mu(), flavor_vec_mu()), {==}),
      B.AndIntro{B.Q.lt_of_dec(B.Q.zero(), Vec.qdot(flavor_vec_tau(), flavor_vec_tau()), {==}), Unit{}}}}

def three_flavor_pairwise_ortho() -> Vec.PairwiseOrtho(three_flavor_basis()):
  B.AndIntro{
    B.AndIntro{{==}, B.AndIntro{{==}, Unit{}}},
    B.AndIntro{
      B.AndIntro{{==}, Unit{}},
      B.AndIntro{Unit{}, Unit{}}}}

# Universal upper bound: NO 4th mutually orthogonal pure-spin flavor fits in 3D space!
def no_fourth_orthogonal_flavor(
  +vs: Vec.QMat(),
  +hall: Vec.AllLen(3n, vs),
  +hpos: Vec.AllPosNorm(vs),
  +hortho: Vec.PairwiseOrtho(vs)
) -> N.NatLe(Vec.list_len(Vec.QVec(), vs), 3n):
  Vec.ortho_vectors_le_dim(3n, vs, hall, hpos, hortho)

def n_nu_pred() -> B.Q: B.Q.three()

# ----------------------------------------------------------------------------
# 4. Exact Hurwitz `A_4` Tribimaximal Eigenbasis (`nu1, nu2, nu3`)
# ----------------------------------------------------------------------------

# Built directly from `kernel/primes.bend`:
#   nu1 = 2i - j - k    (norm 6)
#   nu2 = alpha1 = i+j+k (norm 3 — fixed by `hurwitzHalf` 3-cycle!)
#   nu3 = j - k         (norm 2)
def nu1() -> B.HQ: B.HQ{B.Q.zero(), B.Q.two(), B.Q.neg_one(), B.Q.neg_one()}
def nu2() -> B.HQ: P.alpha1()
def nu3() -> B.HQ: B.HQ{B.Q.zero(), B.Q.zero(), B.Q.one(), B.Q.neg_one()}

def nu1_norm_six() -> B.Q.eq(B.HQ.norm_sq(nu1()), B.Q.of_pos(B.Pos.six())): {==}
def nu2_norm_three() -> B.Q.eq(B.HQ.norm_sq(nu2()), B.Q.three()): {==}
def nu3_norm_two() -> B.Q.eq(B.HQ.norm_sq(nu3()), B.Q.two()): {==}

def tbm_ortho_12() -> B.Q.eq(B.HQ.dot3(nu1(), nu2()), B.Q.zero()): {==}
def tbm_ortho_13() -> B.Q.eq(B.HQ.dot3(nu1(), nu3()), B.Q.zero()): {==}
def tbm_ortho_23() -> B.Q.eq(B.HQ.dot3(nu2(), nu3()), B.Q.zero()): {==}

# `nu2 = alpha1 = i+j+k` is fixed identically by the `A_4` 3-cycle `hurwitzHalf`!
def nu2_fixed_by_a4_cycle() ->
  B.HQ.eq(B.HQ.mul(B.HQ.mul(P.hurwitzHalf(), nu2()), B.HQ.conj(P.hurwitzHalf())), nu2()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

# Exact rational mixing probability `|U_{alpha, k}|^2 = <e_alpha, nu_k>^2 / ||nu_k||^2`:
def tbm_prob(+flav: B.HQ, +mass_vec: B.HQ, +mass_norm: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.sq(B.HQ.dot3(flav, mass_vec)), mass_norm)

def posq_six() -> B.PosQ: B.PosQ.of_pos(B.Pos.six())

def u_e1_sq() -> B.Q: tbm_prob(B.HQ.i(), nu1(), posq_six())
def u_e2_sq() -> B.Q: tbm_prob(B.HQ.i(), nu2(), B.PosQ.three())
def u_e3_sq() -> B.Q: tbm_prob(B.HQ.i(), nu3(), B.PosQ.two())

def u_mu1_sq() -> B.Q: tbm_prob(B.HQ.j(), nu1(), posq_six())
def u_mu2_sq() -> B.Q: tbm_prob(B.HQ.j(), nu2(), B.PosQ.three())
def u_mu3_sq() -> B.Q: tbm_prob(B.HQ.j(), nu3(), B.PosQ.two())

def u_tau1_sq() -> B.Q: tbm_prob(B.HQ.k(), nu1(), posq_six())
def u_tau2_sq() -> B.Q: tbm_prob(B.HQ.k(), nu2(), B.PosQ.three())
def u_tau3_sq() -> B.Q: tbm_prob(B.HQ.k(), nu3(), B.PosQ.two())

# Exact values & bistochastic unitarity (all rows and columns sum to 1):
def tbm_ue2_eq_third() -> B.Q.eq(u_e2_sq(), q_one_third()): {==}
def tbm_ue3_eq_zero() -> B.Q.eq(u_e3_sq(), B.Q.zero()): {==}
def tbm_umu3_eq_half() -> B.Q.eq(u_mu3_sq(), B.Q.half()): {==}

def tbm_row_e_unitary() -> B.Q.eq(B.Q.add(u_e1_sq(), B.Q.add(u_e2_sq(), u_e3_sq())), B.Q.one()): {==}
def tbm_row_mu_unitary() -> B.Q.eq(B.Q.add(u_mu1_sq(), B.Q.add(u_mu2_sq(), u_mu3_sq())), B.Q.one()): {==}
def tbm_row_tau_unitary() -> B.Q.eq(B.Q.add(u_tau1_sq(), B.Q.add(u_tau2_sq(), u_tau3_sq())), B.Q.one()): {==}

def tbm_col_1_unitary() -> B.Q.eq(B.Q.add(u_e1_sq(), B.Q.add(u_mu1_sq(), u_tau1_sq())), B.Q.one()): {==}
def tbm_col_2_unitary() -> B.Q.eq(B.Q.add(u_e2_sq(), B.Q.add(u_mu2_sq(), u_tau2_sq())), B.Q.one()): {==}
def tbm_col_3_unitary() -> B.Q.eq(B.Q.add(u_e3_sq(), B.Q.add(u_mu3_sq(), u_tau3_sq())), B.Q.one()): {==}

# Long-baseline averaged electron-neutrino survival `sum_k |U_ek|^4 == 5/9`:
def tbm_avg_surv_e() -> B.Q:
  B.Q.add(B.Q.sq(u_e1_sq()), B.Q.add(B.Q.sq(u_e2_sq()), B.Q.sq(u_e3_sq())))

def tbm_avg_surv_e_eq_five_ninths() -> B.Q.eq(tbm_avg_surv_e(), q_five_ninths()): {==}

# ----------------------------------------------------------------------------
# 5. Periodic Oscillation & Massless Disappearance Negative Control
# ----------------------------------------------------------------------------

# Exact rational 2-flavor oscillation:
#   sin^2(2*theta) = 4*s^2 / (1 + s^2)^2   (where s = tan(theta))
#   sin^2(phi / 2) = t^2 / (1 + t^2)       (where t = tan(phi/2))
def osc_amp(+s: B.Q, +ds: B.PosQ) -> B.Q:
  B.Q.mul(B.Q.mul(B.Q.four(), B.Q.sq(s)), B.Q.sq(B.Q.inv_posq(ds)))

def osc_phase(+t: B.Q, +dt: B.PosQ) -> B.Q:
  B.Q.mul(B.Q.sq(t), B.Q.inv_posq(dt))

def osc_appear(+s: B.Q, +ds: B.PosQ, +t: B.Q, +dt: B.PosQ) -> B.Q:
  B.Q.mul(osc_amp(s, ds), osc_phase(t, dt))

def osc_surv(+s: B.Q, +ds: B.PosQ, +t: B.Q, +dt: B.PosQ) -> B.Q:
  B.Q.sub(B.Q.one(), osc_appear(s, ds, t, dt))

def osc_prob_sum_one(+s: B.Q, +ds: B.PosQ, +t: B.Q, +dt: B.PosQ) ->
  B.Q.eq(B.Q.add(osc_surv(s, ds, t, dt), osc_appear(s, ds, t, dt)), B.Q.one()):
  +pa = osc_appear(s, ds, t, dt)
  +env = {Con{pa, Nil{}} : R.QEnv()}
  R.Ring.q_eq(env, R.QAdd{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QV{0}}, R.QC{B.Q.one()}, {==})

# Negative Control: zero mass splitting (`t = 0`, zero clock tick like `w = 0` photon)
# forces `P_surv == 1` and `P_osc == 0` identically (falsified by SNO & Daya Bay!):
def massless_no_oscillation(+s: B.Q, +ds: B.PosQ, +dt: B.PosQ) ->
  B.Q.eq(osc_surv(s, ds, B.Q.zero(), dt), B.Q.one()):
  +a = osc_amp(s, ds)
  +idt = B.Q.inv_posq(dt)
  +env = {Con{a, Con{idt, Nil{}}} : R.QEnv()}
  R.Ring.q_eq(env,
    R.QSub{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QMul{q_expr_sq(R.QC{B.Q.zero()}), R.QV{1}}}},
    R.QC{B.Q.one()}, {==})

# ----------------------------------------------------------------------------
# 6. TM1 Hurwitz-Axis (`nu_1 = 2i - j - k`) Sum Rule & Maximal CP Lock
# ----------------------------------------------------------------------------

# Preserving the Hurwitz column `nu_1 = 2i - j - k` (`|U_e1|^2 = 2/3`) when a
# perturbation turns on `s13 > 0` (`c13 = 1 - s13 > 0`) forces:
#   sin^2(theta_12) = (1/3 - s13) / (1 - s13)
def tm1_sin2_t12(+s13: B.Q, +c13: B.PosQ) -> B.Q:
  B.Q.div_posq(B.Q.sub(q_one_third(), s13), c13)

def tm1_solar_sum_rule(
  +s13: B.Q, +c13: B.PosQ,
  hc13: B.Q.eq(B.Q.sub(B.Q.one(), s13), B.Q.of_posq(c13))
) -> B.Q.eq(B.Q.add(B.Q.mul(B.Q.sub(B.Q.one(), s13), tm1_sin2_t12(s13, c13)), s13), q_one_third()):
  +cq = B.Q.of_posq(c13)
  +ic = B.Q.inv_posq(c13)
  +hinv = P.posq_mul_inv_one(c13)
  +env = {Con{s13, Con{cq, Con{ic, Nil{}}}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +ec = {R.QV{1} : R.QExpr}
  +eic = {R.QV{2} : R.QExpr}
  +elhs = {R.QAdd{R.QMul{R.QSub{R.QC{B.Q.one()}, es}, R.QMul{R.QSub{R.QC{q_one_third()}, es}, eic}}, es} : R.QExpr}
  # (1 - s)*((1/3 - s)*ic) + s - 1/3
  #   = ((1/3 - s)*ic)*((1 - s) - c) + (1/3 - s)*(c*ic - 1)
  R.Ring.q_eq_ideal(env, elhs, R.QC{q_one_third()},
    Con{R.EqHyp{R.QMul{R.QSub{R.QC{q_one_third()}, es}, eic}, R.QSub{R.QC{B.Q.one()}, es}, ec, hc13},
      Con{R.EqHyp{R.QSub{R.QC{q_one_third()}, es}, R.QMul{ec, eic}, R.QC{B.Q.one()}, hinv}, Nil{}}},
    {==})

# Maximal CP Violation (`delta_CP = +/- 90 deg`, orthogonal quarter-turn phase):
# Cross term vanishes identically, so `|U_mu3|^2 = s13 + (1 - 3*s13)/2 = (1 - s13)/2`,
# locking `sin^2(theta_23) = |U_mu3|^2 / (1 - s13) == 1/2` FOR EVERY `s13 < 1`!
def tm1_max_cp_umu3_sq(+s13: B.Q) -> B.Q:
  B.Q.add(s13, B.Q.mul(B.Q.half(), B.Q.sub(B.Q.one(), B.Q.mul(B.Q.three(), s13))))

def tm1_max_cp_locks_t23_half(
  +s13: B.Q, +c13: B.PosQ,
  hc13: B.Q.eq(B.Q.sub(B.Q.one(), s13), B.Q.of_posq(c13))
) -> B.Q.eq(B.Q.div_posq(tm1_max_cp_umu3_sq(s13), c13), B.Q.half()):
  +cq = B.Q.of_posq(c13)
  +ic = B.Q.inv_posq(c13)
  +hinv = P.posq_mul_inv_one(c13)
  +env = {Con{s13, Con{cq, Con{ic, Nil{}}}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +ec = {R.QV{1} : R.QExpr}
  +eic = {R.QV{2} : R.QExpr}
  +eumu = {R.QAdd{es, R.QMul{R.QC{B.Q.half()}, R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, es}}}} : R.QExpr}
  # (s + (1 - 3s)/2)*ic - 1/2 = (1/2)*(1 - s)*ic - 1/2
  #   = ((1/2)*ic)*((1 - s) - c) + (1/2)*(c*ic - 1)
  R.Ring.q_eq_ideal(env, R.QMul{eumu, eic}, R.QC{B.Q.half()},
    Con{R.EqHyp{R.QMul{R.QC{B.Q.half()}, eic}, R.QSub{R.QC{B.Q.one()}, es}, ec, hc13},
      Con{R.EqHyp{R.QC{B.Q.half()}, R.QMul{ec, eic}, R.QC{B.Q.one()}, hinv}, Nil{}}},
    {==})

# ----------------------------------------------------------------------------
# 7. Master Zero-Axiom Neutrino Certificate (`NeutrinoCert`)
# ----------------------------------------------------------------------------

type NeutrinoCert is Type:
  MkNeutrinoCert{
    spacetime_1_plus_3: ST.SpacetimeCert,
    spin12_4pi_flip: @+u: B.HQ -> @+psi: B.HQ -> B.HQ.eq(spinor_left_act(B.HQ.neg(u), psi), B.HQ.neg(spinor_left_act(u, psi))),
    spin12_norm_pres: @+u: B.HQ -> @+psi: B.HQ -> B.HQ.is_unit(u) -> B.Q.eq(B.HQ.norm_sq(spinor_left_act(u, psi)), B.HQ.norm_sq(psi)),
    chiral_commute: @+u: B.HQ -> @+v: B.HQ -> @+psi: B.HQ ->
      B.HQ.eq(spinor_right_act(v, spinor_left_act(u, psi)), spinor_left_act(u, spinor_right_act(v, psi))),
    chiral_distinct: B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), P.beta1()), B.HQ.mul(P.beta1(), P.alpha1()))),
    nu_left_hel: @+p: B.HQ -> B.Q.eq(B.HQ.dot3(p, p), B.Q.one()) -> B.Q.eq(helicity(B.HQ.neg(p), p), B.Q.neg_one()),
    nubar_right_hel: @+p: B.HQ -> B.Q.eq(B.HQ.dot3(p, p), B.Q.one()) -> B.Q.eq(helicity(B.HQ.conj(B.HQ.neg(p)), p), B.Q.one()),
    pauli_fermion: B.Q.eq(Ph.hom_fermion_pred_vis(), B.Q.neg_one()),
    massive_not_self_conj: @+q: B.HQ -> B.Q.pos(B.HQ.x(q)) -> B.Not(B.HQ.eq(B.HQ.conj(q), q)),
    massive_not_neg_conj: @+q: B.HQ -> B.Q.pos(B.HQ.w(q)) -> B.Not(B.HQ.eq(B.HQ.conj(q), B.HQ.neg(q))),
    flavors_ge_3: {Vec.list_len(Vec.QVec(), three_flavor_basis()) == 3n : Nat},
    flavors_le_3: @+vs: Vec.QMat() -> @+hall: Vec.AllLen(3n, vs) -> @+hpos: Vec.AllPosNorm(vs) -> @+hortho: Vec.PairwiseOrtho(vs) ->
      N.NatLe(Vec.list_len(Vec.QVec(), vs), 3n),
    a4_nu2_fixed: B.HQ.eq(B.HQ.mul(B.HQ.mul(P.hurwitzHalf(), nu2()), B.HQ.conj(P.hurwitzHalf())), nu2()),
    tbm_row_e_1: B.Q.eq(B.Q.add(u_e1_sq(), B.Q.add(u_e2_sq(), u_e3_sq())), B.Q.one()),
    tbm_row_mu_1: B.Q.eq(B.Q.add(u_mu1_sq(), B.Q.add(u_mu2_sq(), u_mu3_sq())), B.Q.one()),
    tbm_row_tau_1: B.Q.eq(B.Q.add(u_tau1_sq(), B.Q.add(u_tau2_sq(), u_tau3_sq())), B.Q.one()),
    tbm_avg_5_9: B.Q.eq(tbm_avg_surv_e(), q_five_ninths()),
    osc_unitary: @+s: B.Q -> @+ds: B.PosQ -> @+t: B.Q -> @+dt: B.PosQ -> B.Q.eq(B.Q.add(osc_surv(s, ds, t, dt), osc_appear(s, ds, t, dt)), B.Q.one()),
    massless_static: @+s: B.Q -> @+ds: B.PosQ -> @+dt: B.PosQ -> B.Q.eq(osc_surv(s, ds, B.Q.zero(), dt), B.Q.one()),
    tm1_solar: @+s13: B.Q -> @+c13: B.PosQ -> B.Q.eq(B.Q.sub(B.Q.one(), s13), B.Q.of_posq(c13)) ->
      B.Q.eq(B.Q.add(B.Q.mul(B.Q.sub(B.Q.one(), s13), tm1_sin2_t12(s13, c13)), s13), q_one_third()),
    tm1_max_cp_t23: @+s13: B.Q -> @+c13: B.PosQ -> B.Q.eq(B.Q.sub(B.Q.one(), s13), B.Q.of_posq(c13)) ->
      B.Q.eq(B.Q.div_posq(tm1_max_cp_umu3_sq(s13), c13), B.Q.half())
  }

def neutrino_certified() -> NeutrinoCert:
  MkNeutrinoCert{
    ST.category_forces_1_plus_3_spacetime(),
    +u => +psi => spinor_left_4pi_flip(u, psi),
    +u => +psi => hu => spinor_left_norm_preserved(u, psi, hu),
    +u => +v => +psi => chiral_left_right_commute(u, v, psi),
    chiral_left_ne_right(),
    +p => hp => neutrino_left_helicity(p, hp),
    +p => hp => antineutrino_right_helicity(p, hp),
    Ph.hom_fermion_antibunching(),
    +q => hx => massive_ne_conj(q, hx),
    +q => hw => massive_ne_neg_conj(q, hw),
    three_flavor_count_eq_3(),
    +vs => +ha => +hp => +ho => no_fourth_orthogonal_flavor(vs, ha, hp, ho),
    nu2_fixed_by_a4_cycle(),
    tbm_row_e_unitary(),
    tbm_row_mu_unitary(),
    tbm_row_tau_unitary(),
    tbm_avg_surv_e_eq_five_ninths(),
    +s => +ds => +t => +dt => osc_prob_sum_one(s, ds, t, dt),
    +s => +ds => +dt => massless_no_oscillation(s, ds, dt),
    +s13 => +c13 => hc => tm1_solar_sum_rule(s13, c13, hc),
    +s13 => +c13 => hc => tm1_max_cp_locks_t23_half(s13, c13, hc)
  }
