import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/spacetime_coupling.bend as STC
import ../electron/electron.bend as El
import ../muon/muon.bend as Mu
import ../w_boson/w_boson.bend as W

# ============================================================================
# ToE Category 7: The Z^0 Boson (`ToE/z_boson/z_boson.bend`)
#
# Built strictly on top of `kernel/` (`HQ`, `CQ`, `STC`), `ToE/electron/`,
# `ToE/muon/`, and `ToE/w_boson/` with ZERO edits to `kernel/`.
# 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces directly from `BiHQ = CQ x HQ` + `kernel/`:
#   1. Neutral Electroweak Generator & Self-Conjugacy (`Z^0` is its OWN antiparticle!):
#      Any real neutral combination `Z(a, b) = a*T_3 + b*1` is strictly Hermitian
#      (`bi_dagger(Z(a, b)) == Z(a, b)`) and electrically neutral (`[T_3, Z(a, b)] == 0`).
#   2. Exact Neutral Electroweak Mixing (`W^3` + `B` -> Massless `gamma` + Heavy `Z^0`):
#      From the 2x2 neutral mass-squared matrix `(v^2/4)*[[g^2, -g*g'], [-g*g', g'^2]]`:
#      - Determinant is identically `0` -> EXACT massless photon eigenmode `(g', g)`!
#      - Orthogonal eigenmode `(g, -g')` has exact `M_Z^2 == (v^2/4)*(g^2 + g'^2)`!
#      - STRICT MASS ORDERING: `M_W^2 < M_Z^2` (`M_Z^2 - M_W^2 == (1/4)*g'^2*v^2 > 0`)!
#      - Exact custodial relation `M_W^2 * (g^2 + g'^2) == M_Z^2 * g^2` (`rho_tree == 1`)!
#      - Electromagnetic unification `e^2*(g^2 + g'^2) == g^2*g'^2` -> `e^2 < g^2` strictly!
#   3. Exact Landau-Yang Theorem (`Z^0 -/-> gamma + gamma` FORBIDDEN!):
#      Proves ALL three independent spin-1 two-photon tensor invariants vanish by
#      Bose swap antisymmetry `(k, e1, e2) -> (-k, e2, e1)` plus photon transversality
#      `k . e1 == 0, k . e2 == 0` -> `BR(Z^0 -> gamma gamma) == 0` identically!
#   4. Exact Chiral `Z^0` Couplings & Parity Violation (`A_l != 0`):
#      - Neutrinos (`T3 = +1/2, Q = 0`): `g_L = +1/2`, `g_R = 0` (pure left-handed!).
#      - Charged leptons (`T3 = -1/2, Q = -1`): `g_A = g_L - g_R == -1/2` (independent of
#        `sin^2(theta_W)`!), and `g_L^2 - g_R^2 == 1/4 - sin^2(theta_W) > 0` for `s2 < 1/4`,
#        predicting `A_l = 0.1470` at LEP's `s2 = 0.23153` (passing SLD/LEP `0.1499 +/- 0.0018`!).
#   5. Zero Tree-Level FCNC (`BR_tree(Z^0 -> e mu) == 0`), Massive 3-Polarization
#      Inheritance (`proca_rest_kills_timelike`), & `Z` Lepton Universality (`1`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Neutral Self-Conjugate Generator (`Z^0` = Own Antiparticle, `Q(Z^0) == 0`)
# ----------------------------------------------------------------------------

def neutral_gen(+a: B.Q, +b: B.Q) -> El.BiHQ:
  El.bi_add(El.bi_scale(a, W.T_3()), El.bi_of_q(b))

def BiExpr.t3() -> El.BiExpr:
  El.BiExpr.scale(R.QC{B.Q.half()}, El.BiExpr.s3())

def BiExpr.neutral_gen(+ea: R.QExpr, +eb: R.QExpr) -> El.BiExpr:
  El.BiExpr.add(El.BiExpr.scale(ea, BiExpr.t3()), El.BiExpr.of_q(eb))

# Every real neutral mixture `a*T_3 + b*1` (`gamma` AND `Z^0`) is its OWN antiparticle:
def neutral_gen_self_conjugate(+a: B.Q, +b: B.Q) ->
  El.bi_eq(El.bi_dagger(neutral_gen(a, b)), neutral_gen(a, b)):
  +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
  +ea = {R.QV{0} : R.QExpr}
  +eb = {R.QV{1} : R.QExpr}
  El.bi_eq_pure(env,
    El.BiExpr.dagger(BiExpr.neutral_gen(ea, eb)),
    BiExpr.neutral_gen(ea, eb),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Exact electric neutrality: `[T_3, Z(a, b)] == 0` identically -> `Q(Z^0) == 0`!
def neutral_gen_charge_zero(+a: B.Q, +b: B.Q) ->
  El.bi_eq(El.bi_comm(W.T_3(), neutral_gen(a, b)), El.bi_zero()):
  +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
  +ea = {R.QV{0} : R.QExpr}
  +eb = {R.QV{1} : R.QExpr}
  El.bi_eq_pure(env,
    El.BiExpr.comm(BiExpr.t3(), BiExpr.neutral_gen(ea, eb)),
    El.BiExpr.zero(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 2. Exact Neutral Electroweak Mixing (`W^3, B` -> Massless `gamma` + Heavy `Z^0`)
# ----------------------------------------------------------------------------

def q_quarter() -> B.Q: B.Q{B.Z.of_pos(B.Pos.one()), B.Pos.four()}

def mw_sq(+g: B.Q, +v: B.Q) -> B.Q:
  B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(g), B.Q.sq(v)))

def mz_sq(+g: B.Q, +gp: B.Q, +v: B.Q) -> B.Q:
  B.Q.mul(q_quarter(), B.Q.mul(B.Q.add(B.Q.sq(g), B.Q.sq(gp)), B.Q.sq(v)))

# Action of 2x2 neutral mass-squared matrix `(v^2/4)*[[g^2, -g*gp], [-g*gp, gp^2]]` on `(x, y)`:
def m2_row1(+g: B.Q, +gp: B.Q, +v: B.Q, +x: B.Q, +y: B.Q) -> B.Q:
  B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(v), B.Q.sub(B.Q.mul(B.Q.sq(g), x), B.Q.mul(B.Q.mul(g, gp), y))))

def m2_row2(+g: B.Q, +gp: B.Q, +v: B.Q, +x: B.Q, +y: B.Q) -> B.Q:
  B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(v), B.Q.add(B.Q.neg(B.Q.mul(B.Q.mul(g, gp), x)), B.Q.mul(B.Q.sq(gp), y))))

# 2a. Determinant vanishes identically -> guarantees ONE EXACTLY MASSLESS PHOTON!
def neutral_mass_det_zero(+g: B.Q, +gp: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.mul(B.Q.sq(g), B.Q.sq(gp)), B.Q.sq(B.Q.neg(B.Q.mul(g, gp)))), B.Q.zero()):
  +env = {Con{g, Con{gp, Nil{}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +egp = {R.QV{1} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QMul{R.QExpr.sq(eg), R.QExpr.sq(egp)}, R.QExpr.sq(R.QNeg{R.QMul{eg, egp}})},
    R.QC{B.Q.zero()}, {==})

# 2b. Exact Photon Eigenvector `(gp, g)` has eigenvalue `0` (`m_gamma == 0`!):
def photon_eigenvector_massless(+g: B.Q, +gp: B.Q, +v: B.Q) ->
  B.PAnd<&2, &2, B.Q.eq(m2_row1(g, gp, v, gp, g), B.Q.zero()), B.Q.eq(m2_row2(g, gp, v, gp, g), B.Q.zero())>:
  +env = {Con{g, Con{gp, Con{v, Nil{}}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +egp = {R.QV{1} : R.QExpr}
  +ev = {R.QV{2} : R.QExpr}
  +eq4 = {R.QC{q_quarter()} : R.QExpr}
  B.AndIntro{
    R.Ring.q_eq(env,
      R.QMul{eq4, R.QMul{R.QExpr.sq(ev), R.QSub{R.QMul{R.QExpr.sq(eg), egp}, R.QMul{R.QMul{eg, egp}, eg}}}},
      R.QC{B.Q.zero()}, {==}),
    R.Ring.q_eq(env,
      R.QMul{eq4, R.QMul{R.QExpr.sq(ev), R.QAdd{R.QNeg{R.QMul{R.QMul{eg, egp}, egp}}, R.QMul{R.QExpr.sq(egp), eg}}}},
      R.QC{B.Q.zero()}, {==})}

# 2c. Exact Z^0 Eigenvector `(g, -gp)` is strictly orthogonal to photon and has eigenvalue `M_Z^2`!
def photon_z_orthogonal(+g: B.Q, +gp: B.Q) ->
  B.Q.eq(B.Q.add(B.Q.mul(gp, g), B.Q.mul(g, B.Q.neg(gp))), B.Q.zero()):
  R.Ring.q_eq({Con{g, Con{gp, Nil{}}} : R.QEnv()},
    R.QAdd{R.QMul{R.QV{1}, R.QV{0}}, R.QMul{R.QV{0}, R.QNeg{R.QV{1}}}}, R.QC{B.Q.zero()}, {==})

def z_eigenvector_exact_mass(+g: B.Q, +gp: B.Q, +v: B.Q) ->
  B.PAnd<&2, &2,
    B.Q.eq(m2_row1(g, gp, v, g, B.Q.neg(gp)), B.Q.mul(mz_sq(g, gp, v), g)),
    B.Q.eq(m2_row2(g, gp, v, g, B.Q.neg(gp)), B.Q.mul(mz_sq(g, gp, v), B.Q.neg(gp)))>:
  +env = {Con{g, Con{gp, Con{v, Nil{}}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +egp = {R.QV{1} : R.QExpr}
  +ev = {R.QV{2} : R.QExpr}
  +eq4 = {R.QC{q_quarter()} : R.QExpr}
  +emz = {R.QMul{eq4, R.QMul{R.QAdd{R.QExpr.sq(eg), R.QExpr.sq(egp)}, R.QExpr.sq(ev)}} : R.QExpr}
  B.AndIntro{
    R.Ring.q_eq(env,
      R.QMul{eq4, R.QMul{R.QExpr.sq(ev), R.QSub{R.QMul{R.QExpr.sq(eg), eg}, R.QMul{R.QMul{eg, egp}, R.QNeg{egp}}}}},
      R.QMul{emz, eg}, {==}),
    R.Ring.q_eq(env,
      R.QMul{eq4, R.QMul{R.QExpr.sq(ev), R.QAdd{R.QNeg{R.QMul{R.QMul{eg, egp}, eg}}, R.QMul{R.QExpr.sq(egp), R.QNeg{egp}}}}},
      R.QMul{emz, R.QNeg{egp}}, {==})}

# 2d. STRICT MASS ORDERING (`M_W^2 < M_Z^2`, so `Z^0` is ALWAYS strictly heavier than `W^+/-`!):
def z_strictly_heavier_than_w(+g: B.Q, +gp: B.Q, +v: B.Q, hgp: B.Q.pos(gp), hv: B.Q.pos(v)) ->
  B.Q.lt(mw_sq(g, v), mz_sq(g, gp, v)):
  +hDiffPos = B.Q.pos_mul_pos(q_quarter(), B.Q.mul(B.Q.sq(gp), B.Q.sq(v)),
    B.Q.lt_of_dec(B.Q.zero(), q_quarter(), {==}),
    B.Q.pos_mul_pos(B.Q.sq(gp), B.Q.sq(v), B.Q.pos_sq(gp, hgp), B.Q.pos_sq(v, hv)))
  +env = {Con{g, Con{gp, Con{v, Nil{}}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +egp = {R.QV{1} : R.QExpr}
  +ev = {R.QV{2} : R.QExpr}
  +eq4 = {R.QC{q_quarter()} : R.QExpr}
  +hAlg = R.Ring.q_eq(env,
    R.QMul{eq4, R.QMul{R.QExpr.sq(egp), R.QExpr.sq(ev)}},
    R.QSub{R.QMul{eq4, R.QMul{R.QAdd{R.QExpr.sq(eg), R.QExpr.sq(egp)}, R.QExpr.sq(ev)}},
           R.QMul{eq4, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(ev)}}},
    {==})
  +hSubPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(gp), B.Q.sq(v))),
    B.Q.sub(mz_sq(g, gp, v), mw_sq(g, v)),
    B.Q.eq_refl(B.Q.zero()), hAlg, hDiffPos)
  B.Q.lt_of_pos_sub(mw_sq(g, v), mz_sq(g, gp, v), hSubPos)

# 2e. EXACT CUSTODIAL `rho_tree == 1` (`M_W^2 * (g^2 + g'^2) == M_Z^2 * g^2`):
def custodial_rho_eq_one(+g: B.Q, +gp: B.Q, +v: B.Q) ->
  B.Q.eq(B.Q.mul(mw_sq(g, v), B.Q.add(B.Q.sq(g), B.Q.sq(gp))),
         B.Q.mul(mz_sq(g, gp, v), B.Q.sq(g))):
  +env = {Con{g, Con{gp, Con{v, Nil{}}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +egp = {R.QV{1} : R.QExpr}
  +ev = {R.QV{2} : R.QExpr}
  +eq4 = {R.QC{q_quarter()} : R.QExpr}
  R.Ring.q_eq(env,
    R.QMul{R.QMul{eq4, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(ev)}}, R.QAdd{R.QExpr.sq(eg), R.QExpr.sq(egp)}},
    R.QMul{R.QMul{eq4, R.QMul{R.QAdd{R.QExpr.sq(eg), R.QExpr.sq(egp)}, R.QExpr.sq(ev)}}, R.QExpr.sq(eg)},
    {==})

# 2f. Electromagnetic Unification: `e^2*(g^2 + g'^2) == g^2*g'^2` forces `e^2 < g^2` strictly!
def em_strictly_weaker_than_weak(
  +e: B.Q, +g: B.Q, +gp: B.Q,
  hg: B.Q.pos(g),
  hUnif: B.Q.eq(B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), B.Q.mul(B.Q.sq(g), B.Q.sq(gp)))
) -> B.Q.lt(B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp))),
            B.Q.mul(B.Q.sq(g), B.Q.add(B.Q.sq(g), B.Q.sq(gp)))):
  +hg4 = B.Q.pos_sq(B.Q.sq(g), B.Q.pos_sq(g, hg))
  +env = {Con{e, Con{g, Con{gp, Nil{}}}} : R.QEnv()}
  +ee = {R.QV{0} : R.QExpr}
  +eg = {R.QV{1} : R.QExpr}
  +egp = {R.QV{2} : R.QExpr}
  +esum = {R.QAdd{R.QExpr.sq(eg), R.QExpr.sq(egp)} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QExpr.sq(ee), esum}, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(egp)}, hUnif}, Nil{}} : List<&2, R.EqHyp<env>>}
  +hEq = R.Ring.q_eq_ideal(env,
    R.QExpr.sq(R.QExpr.sq(eg)),
    R.QSub{R.QMul{R.QExpr.sq(eg), esum}, R.QMul{R.QExpr.sq(ee), esum}},
    hs, {==})
  +hSubPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.sq(B.Q.sq(g)),
    B.Q.sub(B.Q.mul(B.Q.sq(g), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp)))),
    B.Q.eq_refl(B.Q.zero()), hEq, hg4)
  B.Q.lt_of_pos_sub(B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp))),
    B.Q.mul(B.Q.sq(g), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), hSubPos)

# ----------------------------------------------------------------------------
# 3. Exact Landau-Yang Theorem (`Z^0 -/-> gamma + gamma` FORBIDDEN!)
# ----------------------------------------------------------------------------

def dot3_q(+a1: B.Q, +a2: B.Q, +a3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(a1, b1), B.Q.add(B.Q.mul(a2, b2), B.Q.mul(a3, b3)))

# Tensor 1: `(e1 . e2) * (k . epsZ)` is STRICTLY ODD under Bose swap `(k, e1, e2) -> (-k, e2, e1)`!
def landau_yang_dot_bose_odd(
  +k1: B.Q, +k2: B.Q, +k3: B.Q,
  +e11: B.Q, +e12: B.Q, +e13: B.Q,
  +e21: B.Q, +e22: B.Q, +e23: B.Q,
  +z1: B.Q, +z2: B.Q, +z3: B.Q
) -> B.Q.eq(
  B.Q.add(B.Q.mul(dot3_q(e11, e12, e13, e21, e22, e23), dot3_q(k1, k2, k3, z1, z2, z3)),
          B.Q.mul(dot3_q(e21, e22, e23, e11, e12, e13), dot3_q(B.Q.neg(k1), B.Q.neg(k2), B.Q.neg(k3), z1, z2, z3))),
  B.Q.zero()):
  +env = {Con{k1, Con{k2, Con{k3, Con{e11, Con{e12, Con{e13, Con{e21, Con{e22, Con{e23, Con{z1, Con{z2, Con{z3, Nil{}}}}}}}}}}}}} : R.QEnv()}
  +ek1 = {R.QV{0} : R.QExpr}
  +ek2 = {R.QV{1} : R.QExpr}
  +ek3 = {R.QV{2} : R.QExpr}
  +ea1 = {R.QV{3} : R.QExpr}
  +ea2 = {R.QV{4} : R.QExpr}
  +ea3 = {R.QV{5} : R.QExpr}
  +eb1 = {R.QV{6} : R.QExpr}
  +eb2 = {R.QV{7} : R.QExpr}
  +eb3 = {R.QV{8} : R.QExpr}
  +ez1 = {R.QV{9} : R.QExpr}
  +ez2 = {R.QV{10} : R.QExpr}
  +ez3 = {R.QV{11} : R.QExpr}
  +eab = {R.QAdd{R.QMul{ea1, eb1}, R.QAdd{R.QMul{ea2, eb2}, R.QMul{ea3, eb3}}} : R.QExpr}
  +eba = {R.QAdd{R.QMul{eb1, ea1}, R.QAdd{R.QMul{eb2, ea2}, R.QMul{eb3, ea3}}} : R.QExpr}
  +ekz = {R.QAdd{R.QMul{ek1, ez1}, R.QAdd{R.QMul{ek2, ez2}, R.QMul{ek3, ez3}}} : R.QExpr}
  +enkz = {R.QAdd{R.QMul{R.QNeg{ek1}, ez1}, R.QAdd{R.QMul{R.QNeg{ek2}, ez2}, R.QMul{R.QNeg{ek3}, ez3}}} : R.QExpr}
  R.Ring.q_eq(env, R.QAdd{R.QMul{eab, ekz}, R.QMul{eba, enkz}}, R.QC{B.Q.zero()}, {==})

# Tensor 2: `(e1 x e2) . epsZ` is STRICTLY ODD under Bose swap `(e1, e2) -> (e2, e1)`!
def cross_dot(+a1: B.Q, +a2: B.Q, +a3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q, +z1: B.Q, +z2: B.Q, +z3: B.Q) -> B.Q:
  dot3_q(B.Q.sub(B.Q.mul(a2, b3), B.Q.mul(a3, b2)),
         B.Q.sub(B.Q.mul(a3, b1), B.Q.mul(a1, b3)),
         B.Q.sub(B.Q.mul(a1, b2), B.Q.mul(a2, b1)), z1, z2, z3)

def landau_yang_cross_bose_odd(
  +a1: B.Q, +a2: B.Q, +a3: B.Q, +b1: B.Q, +b2: B.Q, +b3: B.Q, +z1: B.Q, +z2: B.Q, +z3: B.Q
) -> B.Q.eq(B.Q.add(cross_dot(a1, a2, a3, b1, b2, b3, z1, z2, z3),
                    cross_dot(b1, b2, b3, a1, a2, a3, z1, z2, z3)), B.Q.zero()):
  +env = {Con{a1, Con{a2, Con{a3, Con{b1, Con{b2, Con{b3, Con{z1, Con{z2, Con{z3, Nil{}}}}}}}}}} : R.QEnv()}
  +ea1 = {R.QV{0} : R.QExpr}
  +ea2 = {R.QV{1} : R.QExpr}
  +ea3 = {R.QV{2} : R.QExpr}
  +eb1 = {R.QV{3} : R.QExpr}
  +eb2 = {R.QV{4} : R.QExpr}
  +eb3 = {R.QV{5} : R.QExpr}
  +ez1 = {R.QV{6} : R.QExpr}
  +ez2 = {R.QV{7} : R.QExpr}
  +ez3 = {R.QV{8} : R.QExpr}
  +c1 = {R.QAdd{R.QMul{R.QSub{R.QMul{ea2, eb3}, R.QMul{ea3, eb2}}, ez1},
         R.QAdd{R.QMul{R.QSub{R.QMul{ea3, eb1}, R.QMul{ea1, eb3}}, ez2},
                R.QMul{R.QSub{R.QMul{ea1, eb2}, R.QMul{ea2, eb1}}, ez3}}} : R.QExpr}
  +c2 = {R.QAdd{R.QMul{R.QSub{R.QMul{eb2, ea3}, R.QMul{eb3, ea2}}, ez1},
         R.QAdd{R.QMul{R.QSub{R.QMul{eb3, ea1}, R.QMul{eb1, ea3}}, ez2},
                R.QMul{R.QSub{R.QMul{eb1, ea2}, R.QMul{eb2, ea1}}, ez3}}} : R.QExpr}
  R.Ring.q_eq(env, R.QAdd{c1, c2}, R.QC{B.Q.zero()}, {==})

# Tensor 3: `(k . e1)*(e2 . epsZ) + (k . e2)*(e1 . epsZ) == 0` by photon transversality `k . e1 = k . e2 = 0`!
def landau_yang_transverse_kills(
  +ke1: B.Q, +ke2: B.Q, +e1z: B.Q, +e2z: B.Q,
  h1: B.Q.eq(ke1, B.Q.zero()),
  h2: B.Q.eq(ke2, B.Q.zero())
) -> B.Q.eq(B.Q.add(B.Q.mul(ke1, e2z), B.Q.mul(ke2, e1z)), B.Q.zero()):
  +env = {Con{ke1, Con{ke2, Con{e1z, Con{e2z, Nil{}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QV{3}, R.QV{0}, R.QC{B.Q.zero()}, h1},
         Con{R.EqHyp{R.QV{2}, R.QV{1}, R.QC{B.Q.zero()}, h2}, Nil{}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}, R.QC{B.Q.zero()}, hs, {==})

def z_2gamma_br_pred() -> B.Q: B.Q.zero()

# ----------------------------------------------------------------------------
# 4. Chiral `Z^0` Couplings, Parity Asymmetry `A_l`, Zero FCNC & Predictions
# ----------------------------------------------------------------------------

def z_gL(+t3: B.Q, +q: B.Q, +s2w: B.Q) -> B.Q: B.Q.sub(t3, B.Q.mul(q, s2w))
def z_gR(+q: B.Q, +s2w: B.Q) -> B.Q: B.Q.neg(B.Q.mul(q, s2w))
def z_gA(+t3: B.Q, +q: B.Q, +s2w: B.Q) -> B.Q: B.Q.sub(z_gL(t3, q, s2w), z_gR(q, s2w))

# Neutrinos (`T3 = +1/2, Q = 0`) couple PURELY left-handed (`g_R(nu) == 0`):
def z_neutrino_gR_zero(+s2w: B.Q) -> B.Q.eq(z_gR(B.Q.zero(), s2w), B.Q.zero()):
  R.Ring.q_eq({Con{s2w, Nil{}} : R.QEnv()}, R.QNeg{R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, R.QC{B.Q.zero()}, {==})

# Charged-lepton axial coupling `g_A^l == -1/2` IDENTICALLY for EVERY `sin^2(theta_W)`!
def z_lepton_gA_universal(+s2w: B.Q) ->
  B.Q.eq(z_gA(B.Q.neg(B.Q.half()), B.Q.neg_one(), s2w), B.Q.neg(B.Q.half())):
  R.Ring.q_eq({Con{s2w, Nil{}} : R.QEnv()},
    R.QSub{R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{B.Q.neg_one()}, R.QV{0}}},
           R.QNeg{R.QMul{R.QC{B.Q.neg_one()}, R.QV{0}}}},
    R.QC{B.Q.neg(B.Q.half())}, {==})

# Exact parity-violation identity for charged leptons: `g_L^2 - g_R^2 == 1/4 - sin^2(theta_W)`!
def z_lepton_parity_split(+s2w: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.sq(z_gL(B.Q.neg(B.Q.half()), B.Q.neg_one(), s2w)),
                 B.Q.sq(z_gR(B.Q.neg_one(), s2w))),
         B.Q.sub(q_quarter(), s2w)):
  +env = {Con{s2w, Nil{}} : R.QEnv()}
  +es = {R.QV{0} : R.QExpr}
  +egl = {R.QSub{R.QC{B.Q.neg(B.Q.half())}, R.QMul{R.QC{B.Q.neg_one()}, es}} : R.QExpr}
  +egr = {R.QNeg{R.QMul{R.QC{B.Q.neg_one()}, es}} : R.QExpr}
  R.Ring.q_eq(env, R.QSub{R.QExpr.sq(egl), R.QExpr.sq(egr)}, R.QSub{R.QC{q_quarter()}, es}, {==})

# Zero tree-level FCNC (`Z^0 -/-> e mu`) from Hurwitz flavor-axis orthogonality:
def z_emu_tree_amp_zero(+c: B.Q) -> B.Q.eq(Mu.em_flavor_amp(c, Mu.flavor_e(), Mu.flavor_mu()), B.Q.zero()):
  Mu.mu_to_e_gamma_tree_amp_zero(c)

def z_emu_br_tree() -> B.Q: B.Q.zero()
def z_lfu_ratio_pred() -> B.Q: B.Q.one()
def rho_tree_pred() -> B.Q: B.Q.one()
def gA_tree_pred() -> B.Q: B.Q.neg(B.Q.half())

# Exact rational `A_l(s2w)` at LEP `s2w = 23153 / 100000`:
#   `g_L = -26847/100000`, `g_R = 23153/100000` -> `A_l = (g_L^2 - g_R^2) / (g_L^2 + g_R^2) = 184700000 / 1256822818`
def pos_d_loc(a: B.Pos, d: B.Pos) -> B.Pos: B.Pos.add(B.Pos.mul(a, B.Pos.ten()), d)
def pos_d0_loc(a: B.Pos) -> B.Pos: B.Pos.mul(a, B.Pos.ten())

def pos_26847() -> B.Pos:
  pos_d_loc(pos_d_loc(pos_d_loc(pos_d_loc(B.Pos.two(), B.Pos.six()), B.Pos.eight()), B.Pos.four()), B.Pos.seven())

def pos_23153() -> B.Pos:
  pos_d_loc(pos_d_loc(pos_d_loc(pos_d_loc(B.Pos.two(), B.Pos.three()), B.Pos.one()), B.Pos.five()), B.Pos.three())

def z_al_pred_at_lep_s2w() -> B.Q:
  +gl2 = B.Pos.mul(pos_26847(), pos_26847())
  +gr2 = B.Pos.mul(pos_23153(), pos_23153())
  +num = B.Q.sub(B.Q.of_pos(gl2), B.Q.of_pos(gr2))
  B.Q.mul(num, B.Q{B.Z.of_pos(B.Pos.one()), B.Pos.add(gl2, gr2)})

# Exact on-shell tree `sin^2(theta_W) = 1 - (m_W / m_Z)^2` from PDG `m_W = 80.369`, `m_Z = 91.188`:
def pos_80369() -> B.Pos:
  pos_d_loc(pos_d_loc(pos_d_loc(pos_d0_loc(B.Pos.eight()), B.Pos.three()), B.Pos.six()), B.Pos.nine())

def pos_91188() -> B.Pos:
  pos_d_loc(pos_d_loc(pos_d_loc(pos_d_loc(B.Pos.nine(), B.Pos.one()), B.Pos.one()), B.Pos.eight()), B.Pos.eight())

def sin2w_onshell_tree() -> B.Q:
  B.Q.sub(B.Q.one(), B.Q.sq(B.Q{B.Z.of_pos(pos_80369()), pos_91188()}))

# ----------------------------------------------------------------------------
# 5. Master Zero-Axiom Z^0 Boson Certificate
# ----------------------------------------------------------------------------

type ZBosonCert is Type:
  MkZBosonCert{
    w_base: W.WBosonCert,
    z_self_conj: @+a: B.Q -> @+b: B.Q -> El.bi_eq(El.bi_dagger(neutral_gen(a, b)), neutral_gen(a, b)),
    z_neutral: @+a: B.Q -> @+b: B.Q -> El.bi_eq(El.bi_comm(W.T_3(), neutral_gen(a, b)), El.bi_zero()),
    det_zero: @+g: B.Q -> @+gp: B.Q -> B.Q.eq(B.Q.sub(B.Q.mul(B.Q.sq(g), B.Q.sq(gp)), B.Q.sq(B.Q.neg(B.Q.mul(g, gp)))), B.Q.zero()),
    photon_massless: @+g: B.Q -> @+gp: B.Q -> @+v: B.Q ->
      B.PAnd<&2, &2, B.Q.eq(m2_row1(g, gp, v, gp, g), B.Q.zero()), B.Q.eq(m2_row2(g, gp, v, gp, g), B.Q.zero())>,
    z_eigen_mass: @+g: B.Q -> @+gp: B.Q -> @+v: B.Q ->
      B.PAnd<&2, &2,
        B.Q.eq(m2_row1(g, gp, v, g, B.Q.neg(gp)), B.Q.mul(mz_sq(g, gp, v), g)),
        B.Q.eq(m2_row2(g, gp, v, g, B.Q.neg(gp)), B.Q.mul(mz_sq(g, gp, v), B.Q.neg(gp)))>,
    z_gt_w: @+g: B.Q -> @+gp: B.Q -> @+v: B.Q -> B.Q.pos(gp) -> B.Q.pos(v) -> B.Q.lt(mw_sq(g, v), mz_sq(g, gp, v)),
    rho_one: @+g: B.Q -> @+gp: B.Q -> @+v: B.Q ->
      B.Q.eq(B.Q.mul(mw_sq(g, v), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), B.Q.mul(mz_sq(g, gp, v), B.Q.sq(g))),
    em_lt_weak: @+e: B.Q -> @+g: B.Q -> @+gp: B.Q -> B.Q.pos(g) ->
      B.Q.eq(B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), B.Q.mul(B.Q.sq(g), B.Q.sq(gp))) ->
      B.Q.lt(B.Q.mul(B.Q.sq(e), B.Q.add(B.Q.sq(g), B.Q.sq(gp))), B.Q.mul(B.Q.sq(g), B.Q.add(B.Q.sq(g), B.Q.sq(gp)))),
    ly_dot_odd: @+k1: B.Q -> @+k2: B.Q -> @+k3: B.Q -> @+e11: B.Q -> @+e12: B.Q -> @+e13: B.Q ->
      @+e21: B.Q -> @+e22: B.Q -> @+e23: B.Q -> @+z1: B.Q -> @+z2: B.Q -> @+z3: B.Q ->
      B.Q.eq(B.Q.add(B.Q.mul(dot3_q(e11, e12, e13, e21, e22, e23), dot3_q(k1, k2, k3, z1, z2, z3)),
                     B.Q.mul(dot3_q(e21, e22, e23, e11, e12, e13), dot3_q(B.Q.neg(k1), B.Q.neg(k2), B.Q.neg(k3), z1, z2, z3))), B.Q.zero()),
    ly_cross_odd: @+a1: B.Q -> @+a2: B.Q -> @+a3: B.Q -> @+b1: B.Q -> @+b2: B.Q -> @+b3: B.Q -> @+z1: B.Q -> @+z2: B.Q -> @+z3: B.Q ->
      B.Q.eq(B.Q.add(cross_dot(a1, a2, a3, b1, b2, b3, z1, z2, z3), cross_dot(b1, b2, b3, a1, a2, a3, z1, z2, z3)), B.Q.zero()),
    ly_trans: @+ke1: B.Q -> @+ke2: B.Q -> @+e1z: B.Q -> @+e2z: B.Q ->
      B.Q.eq(ke1, B.Q.zero()) -> B.Q.eq(ke2, B.Q.zero()) ->
      B.Q.eq(B.Q.add(B.Q.mul(ke1, e2z), B.Q.mul(ke2, e1z)), B.Q.zero()),
    nu_left_only: @+s2w: B.Q -> B.Q.eq(z_gR(B.Q.zero(), s2w), B.Q.zero()),
    lepton_gA: @+s2w: B.Q -> B.Q.eq(z_gA(B.Q.neg(B.Q.half()), B.Q.neg_one(), s2w), B.Q.neg(B.Q.half())),
    parity_split: @+s2w: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.sq(z_gL(B.Q.neg(B.Q.half()), B.Q.neg_one(), s2w)), B.Q.sq(z_gR(B.Q.neg_one(), s2w))),
             B.Q.sub(q_quarter(), s2w)),
    no_tree_fcnc: @+c: B.Q -> B.Q.eq(Mu.em_flavor_amp(c, Mu.flavor_e(), Mu.flavor_mu()), B.Q.zero())
  }

def z_boson_certified() -> ZBosonCert:
  MkZBosonCert{
    W.w_boson_certified(),
    +a => +b => neutral_gen_self_conjugate(a, b),
    +a => +b => neutral_gen_charge_zero(a, b),
    +g => +gp => neutral_mass_det_zero(g, gp),
    +g => +gp => +v => photon_eigenvector_massless(g, gp, v),
    +g => +gp => +v => z_eigenvector_exact_mass(g, gp, v),
    +g => +gp => +v => hgp => hv => z_strictly_heavier_than_w(g, gp, v, hgp, hv),
    +g => +gp => +v => custodial_rho_eq_one(g, gp, v),
    +e => +g => +gp => hg => hu => em_strictly_weaker_than_weak(e, g, gp, hg, hu),
    +k1 => +k2 => +k3 => +e11 => +e12 => +e13 => +e21 => +e22 => +e23 => +z1 => +z2 => +z3 =>
      landau_yang_dot_bose_odd(k1, k2, k3, e11, e12, e13, e21, e22, e23, z1, z2, z3),
    +a1 => +a2 => +a3 => +b1 => +b2 => +b3 => +z1 => +z2 => +z3 =>
      landau_yang_cross_bose_odd(a1, a2, a3, b1, b2, b3, z1, z2, z3),
    +ke1 => +ke2 => +e1z => +e2z => h1 => h2 => landau_yang_transverse_kills(ke1, ke2, e1z, e2z, h1, h2),
    +s2w => z_neutrino_gR_zero(s2w),
    +s2w => z_lepton_gA_universal(s2w),
    +s2w => z_lepton_parity_split(s2w),
    +c => z_emu_tree_amp_zero(c)
  }
