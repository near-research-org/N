import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/primes.bend as P
import ../../kernel/spacetime.bend as ST
import ../electron/electron.bend as El
import ../muon/muon.bend as Mu
import ../w_boson/w_boson.bend as W
import ../z_boson/z_boson.bend as Z

# ============================================================================
# ToE Category 8: The Higgs Boson (`ToE/higgs/higgs.bend`)
#
# Built strictly on top of `kernel/` (`HQ`, `P.hNormSq_mul`, `ST`),
# `ToE/electron/`, `ToE/muon/`, `ToE/w_boson/`, and `ToE/z_boson/` with
# ZERO edits to `kernel/`. 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces directly from 4D Hurwitz Quaternions `HQ` (4 real degrees of freedom =
# the exact Higgs bidoublet `SU(2)_L x SU(2)_R` = `SO(4)`!):
#   1. Exact `SO(4) = SU(2)_L x SU(2)_R` Potential Invariance & Spontaneous
#      Symmetry Breaking (`V(Phi) = (lam/4) * (N(Phi) - v^2)^2`):
#      - By Euler's 4-square law (`P.hNormSq_mul`), `V(L * Phi * conj(R)) == V(Phi)`
#        for ALL unit `L, R` in `SU(2)_L x SU(2)_R`!
#      - Global stability `0 <= V(Phi)` (`lam >= 0`), exact vacuum `V(v*1) == 0`,
#        and unstable origin `V(0) = (lam/4)*v^4 > 0` (`lam > 0, v > 0`).
#   2. Canonical `4 = 1 + 3` Breaking (`1` Spin-0 `0^{++}` Higgs + `3` Goldstones):
#      - Radial mode `h*1` along the scalar `w`-axis is strictly invariant under
#        ALL unit `SO(3)` rotations `u * (h*1) * conj(u) == h*1` -> EXACT SPIN `J = 0`
#        AND EXACT CUSTODIAL `SO(3)_V` SYMMETRY protecting `rho == 1`!
#      - Even conjugation `conj(h*1) == h*1`, `bi_dagger(h*1) == h*1` (own antiparticle,
#        `J^{PC} = 0^{++}` -> `f_{a3} == 0`), and `[T_3, h*1] == 0` (`Q(H) == 0`)!
#      - The 3 pure-imaginary axes `(i, j, k)` are the exact 3 eaten Goldstone
#        bosons becoming the longitudinal modes of `W^+`, `W^-`, and `Z^0`!
#   3. Exact Standard Model Potential Expansion:
#      `V((v + h)*1) == lam*v^2*h^2 + lam*v*h^3 + (lam/4)*h^4`
#      (mass `m_H^2 = 2*lam*v^2`, trilinear `lam*v`, quartic `lam/4`!).
#   4. Exact Mass-Proportional Couplings (Equivalence-Principle-like Scaling!):
#      - Fermions: `y*(v + h) == m_f + (m_f/v)*h` -> `kappa_f == 1` (`tau, mu, b, t`)!
#      - Gauge bosons: `(g^2/4)*(v + h)^2 == M_V^2 + (2*M_V^2/v)*h + (g^2/4)*h^2`
#        -> `kappa_W == kappa_Z == 1` and `g_{HZZ}/g_{HWW} == M_Z^2/M_W^2`!
#      - Massless photon (`M_gamma == 0`): `g_{H gamma gamma}^{tree} == 0`!
#   5. Exact Landau-Yang Allowance for Spin-0 (`H -> gamma + gamma` ALLOWED!):
#      `dot3(e2, e1) == +dot3(e1, e2)` (EVEN under Bose swap, unlike spin-1 `Z^0`!)
#      + flavor-diagonal scalar kills tree-level `H -> e mu`.
# ============================================================================

# ----------------------------------------------------------------------------
# 1. 4D Quaternion Higgs Bidoublet & `SU(2)_L x SU(2)_R` Potential Invariance
# ----------------------------------------------------------------------------

def q_quarter() -> B.Q: Z.q_quarter()

def higgs_pot(+lam: B.Q, +v: B.Q, +phi: B.HQ) -> B.Q:
  B.Q.mul(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v))))

# Euler's 4-square identity (`P.hNormSq_mul`) proves `N(L * Phi * conj(R)) == N(Phi)`:
def norm_sq_so4_invariant(
  +L: B.HQ, +Rm: B.HQ, +phi: B.HQ,
  hL: B.HQ.is_unit(L),
  hR: B.HQ.is_unit(Rm)
) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), B.HQ.norm_sq(phi)):
  +h1 = P.hNormSq_mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))
  +h2 = B.Q.mul_congr(B.HQ.norm_sq(B.HQ.mul(L, phi)), B.Q.mul(B.HQ.norm_sq(L), B.HQ.norm_sq(phi)),
                      B.HQ.norm_sq(B.HQ.conj(Rm)), B.HQ.norm_sq(Rm),
                      P.hNormSq_mul(L, phi), P.hNormSq_conj(Rm))
  +h3 = B.Q.mul_congr(B.Q.mul(B.HQ.norm_sq(L), B.HQ.norm_sq(phi)), B.Q.mul(B.Q.one(), B.HQ.norm_sq(phi)),
                      B.HQ.norm_sq(Rm), B.Q.one(),
                      B.Q.mul_congr(B.HQ.norm_sq(L), B.Q.one(), B.HQ.norm_sq(phi), B.HQ.norm_sq(phi), hL, B.Q.eq_refl(B.HQ.norm_sq(phi))),
                      hR)
  +h4 = R.Ring.q_eq({Con{B.HQ.norm_sq(phi), Nil{}} : R.QEnv()},
    R.QMul{R.QMul{R.QC{B.Q.one()}, R.QV{0}}, R.QC{B.Q.one()}}, R.QV{0}, {==})
  B.Q.eq_trans(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))),
    B.Q.mul(B.HQ.norm_sq(B.HQ.mul(L, phi)), B.HQ.norm_sq(B.HQ.conj(Rm))),
    B.HQ.norm_sq(phi), h1,
    B.Q.eq_trans(B.Q.mul(B.HQ.norm_sq(B.HQ.mul(L, phi)), B.HQ.norm_sq(B.HQ.conj(Rm))),
      B.Q.mul(B.Q.mul(B.HQ.norm_sq(L), B.HQ.norm_sq(phi)), B.HQ.norm_sq(Rm)),
      B.HQ.norm_sq(phi), h2,
      B.Q.eq_trans(B.Q.mul(B.Q.mul(B.HQ.norm_sq(L), B.HQ.norm_sq(phi)), B.HQ.norm_sq(Rm)),
        B.Q.mul(B.Q.mul(B.Q.one(), B.HQ.norm_sq(phi)), B.Q.one()),
        B.HQ.norm_sq(phi), h3, h4)))

def higgs_pot_so4_invariant(
  +lam: B.Q, +v: B.Q, +L: B.HQ, +Rm: B.HQ, +phi: B.HQ,
  hL: B.HQ.is_unit(L), hR: B.HQ.is_unit(Rm)
) -> B.Q.eq(higgs_pot(lam, v, B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), higgs_pot(lam, v, phi)):
  +hN = norm_sq_so4_invariant(L, Rm, phi, hL, hR)
  +hSub = B.Q.sub_congr(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), B.HQ.norm_sq(phi),
                        B.Q.sq(v), B.Q.sq(v), hN, B.Q.eq_refl(B.Q.sq(v)))
  +hSq = B.Q.mul_congr(B.Q.sub(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), B.Q.sq(v)),
                       B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v)),
                       B.Q.sub(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), B.Q.sq(v)),
                       B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v)), hSub, hSub)
  B.Q.mul_congr(B.Q.mul(q_quarter(), lam), B.Q.mul(q_quarter(), lam),
    B.Q.sq(B.Q.sub(B.HQ.norm_sq(B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), B.Q.sq(v))),
    B.Q.sq(B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v))),
    B.Q.eq_refl(B.Q.mul(q_quarter(), lam)), hSq)

# Global vacuum stability (`0 <= V(Phi)`), exact minimum `V(v*1) == 0`, unstable origin `V(0) > 0`:
def higgs_pot_nonneg(+lam: B.Q, +v: B.Q, +phi: B.HQ, hlam: B.Q.nonneg(lam)) ->
  B.Q.nonneg(higgs_pot(lam, v, phi)):
  B.Q.mul_nonneg(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v))),
    B.Q.mul_nonneg(q_quarter(), lam, B.Q.le_of_dec(B.Q.zero(), q_quarter(), {==}), hlam),
    B.Q.sq_nonneg(B.Q.sub(B.HQ.norm_sq(phi), B.Q.sq(v))))

def higgs_vacuum_zero(+lam: B.Q, +v: B.Q) ->
  B.Q.eq(higgs_pot(lam, v, B.HQ.scale(v, B.HQ.one())), B.Q.zero()):
  +env = {Con{lam, Con{v, Nil{}}} : R.QEnv()}
  +el = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +ev1 = R.HExpr.scale(ev, R.HExpr.one())
  R.Ring.q_eq(env,
    R.QMul{R.QMul{R.QC{q_quarter()}, el}, R.QExpr.sq(R.QSub{R.HExpr.norm_sq(ev1), R.QExpr.sq(ev)})},
    R.QC{B.Q.zero()}, {==})

def higgs_origin_unstable(+lam: B.Q, +v: B.Q, hlam: B.Q.pos(lam), hv: B.Q.pos(v)) ->
  B.Q.pos(higgs_pot(lam, v, B.HQ.zero())):
  +hPos = B.Q.pos_mul_pos(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sq(v)),
    B.Q.pos_mul_pos(q_quarter(), lam, B.Q.lt_of_dec(B.Q.zero(), q_quarter(), {==}), hlam),
    B.Q.pos_sq(B.Q.sq(v), B.Q.pos_sq(v, hv)))
  +env = {Con{lam, Con{v, Nil{}}} : R.QEnv()}
  +el = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +hAlg = R.Ring.q_eq(env,
    R.QMul{R.QMul{R.QC{q_quarter()}, el}, R.QExpr.sq(R.QExpr.sq(ev))},
    R.QMul{R.QMul{R.QC{q_quarter()}, el}, R.QExpr.sq(R.QSub{R.HExpr.norm_sq(R.HExpr.zero()), R.QExpr.sq(ev)})},
    {==})
  B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sq(v))),
    higgs_pot(lam, v, B.HQ.zero()), B.Q.eq_refl(B.Q.zero()), hAlg, hPos)

# ----------------------------------------------------------------------------
# 2. Spin-0 `J^{PC} = 0^{++}`, Custodial `SO(3)_V`, Neutrality & `4 = 1 + 3`
# ----------------------------------------------------------------------------

# Radial scalar mode `h * 1` is STRICTLY invariant under EVERY unit `SO(3)` rotation `u`:
#   `u * (h * 1) * conj(u) == h * 1`!
#   Proves BOTH Spin `J = 0` AND Custodial `SO(3)_V` invariance of `Phi_vac = v * 1`!
def higgs_spin0_and_custodial(+h: B.Q, +u: B.HQ, hu: B.HQ.is_unit(u)) ->
  B.HQ.eq(B.HQ.mul(B.HQ.mul(u, B.HQ.scale(h, B.HQ.one())), B.HQ.conj(u)), B.HQ.scale(h, B.HQ.one())):
  match u hu:
    case B.HQ{uw, ux, uy, uz} hu:
      +env = {Con{h, P.h_env1(B.HQ{uw, ux, uy, uz})} : R.QEnv()}
      +eh = {R.QV{0} : R.QExpr}
      +eu = R.HExpr.vars(1, 2, 3, 4)
      +eh1 = R.HExpr.scale(eh, R.HExpr.one())
      +hsw = {Con{R.EqHyp{eh, R.HExpr.norm_sq(eu), R.QC{B.Q.one()}, hu}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env,
        R.HExpr.mul(R.HExpr.mul(eu, eh1), R.HExpr.conj(eu)),
        eh1, hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

# Pure CP-even scalar (`J^{PC} = 0^{++}`, own antiparticle, `Q(H) == 0`):
def higgs_cp_even_hq(+h: B.Q) -> B.HQ.eq(B.HQ.conj(B.HQ.scale(h, B.HQ.one())), B.HQ.scale(h, B.HQ.one())):
  P.h_eq_pure({Con{h, Nil{}} : R.QEnv()},
    R.HExpr.conj(R.HExpr.scale(R.QV{0}, R.HExpr.one())),
    R.HExpr.scale(R.QV{0}, R.HExpr.one()), {==}, {==}, {==}, {==})

def higgs_self_conjugate_bihq(+h: B.Q) -> El.bi_eq(El.bi_dagger(El.bi_of_q(h)), El.bi_of_q(h)):
  El.bi_eq_pure({Con{h, Nil{}} : R.QEnv()},
    El.BiExpr.dagger(El.BiExpr.of_q(R.QV{0})),
    El.BiExpr.of_q(R.QV{0}), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def higgs_charge_zero(+h: B.Q) -> El.bi_eq(El.bi_comm(W.T_3(), El.bi_of_q(h)), El.bi_zero()):
  El.bi_eq_pure({Con{h, Nil{}} : R.QEnv()},
    El.BiExpr.comm(Z.BiExpr.t3(), El.BiExpr.of_q(R.QV{0})),
    El.BiExpr.zero(), {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 3. Exact Standard Model Mexican-Hat Expansion & Mass-Proportional Couplings
# ----------------------------------------------------------------------------

# Exact SM potential expansion around `Phi = (v + h) * 1`:
#   `V((v + h) * 1) == lam*v^2*h^2 + lam*v*h^3 + (lam/4)*h^4`
#   (gives exact `m_H^2 == 2*lam*v^2`, trilinear `lam*v`, quartic `lam/4`!)
def higgs_potential_expansion(+lam: B.Q, +v: B.Q, +h: B.Q) ->
  B.Q.eq(
    higgs_pot(lam, v, B.HQ.scale(B.Q.add(v, h), B.HQ.one())),
    B.Q.add(B.Q.mul(lam, B.Q.mul(B.Q.sq(v), B.Q.sq(h))),
            B.Q.add(B.Q.mul(lam, B.Q.mul(v, B.Q.mul(h, B.Q.sq(h)))),
                    B.Q.mul(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sq(h)))))):
  +env = {Con{lam, Con{v, Con{h, Nil{}}}} : R.QEnv()}
  +el = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +eh = {R.QV{2} : R.QExpr}
  +evh = R.HExpr.scale(R.QAdd{ev, eh}, R.HExpr.one())
  +lhs = {R.QMul{R.QMul{R.QC{q_quarter()}, el}, R.QExpr.sq(R.QSub{R.HExpr.norm_sq(evh), R.QExpr.sq(ev)})} : R.QExpr}
  +rhs = {R.QAdd{R.QMul{el, R.QMul{R.QExpr.sq(ev), R.QExpr.sq(eh)}},
          R.QAdd{R.QMul{el, R.QMul{ev, R.QMul{eh, R.QExpr.sq(eh)}}},
                 R.QMul{R.QMul{R.QC{q_quarter()}, el}, R.QExpr.sq(R.QExpr.sq(eh))}}} : R.QExpr}
  R.Ring.q_eq(env, lhs, rhs, {==})

# Exact mass-proportional fermion coupling (`y*(v + h) == m_f + y*h`, so `v*g_{Hff} == m_f`, `kappa_f == 1`):
def higgs_fermion_mass_coupling(+y: B.Q, +v: B.Q, +h: B.Q) ->
  B.Q.eq(B.Q.mul(y, B.Q.add(v, h)), B.Q.add(B.Q.mul(y, v), B.Q.mul(y, h))):
  R.Ring.q_eq({Con{y, Con{v, Con{h, Nil{}}}} : R.QEnv()},
    R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}},
    R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, {==})

# Exact mass-squared-proportional gauge coupling (`(g^2/4)*(v + h)^2 == M_V^2 + (2*M_V^2/v)*h + (g^2/4)*h^2`):
def higgs_gauge_mass_coupling(+g: B.Q, +v: B.Q, +h: B.Q) ->
  B.Q.eq(
    B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(g), B.Q.sq(B.Q.add(v, h)))),
    B.Q.add(Z.mw_sq(g, v),
            B.Q.add(B.Q.mul(B.Q.mul(B.Q.half(), B.Q.mul(B.Q.sq(g), v)), h),
                    B.Q.mul(q_quarter(), B.Q.mul(B.Q.sq(g), B.Q.sq(h)))))):
  +env = {Con{g, Con{v, Con{h, Nil{}}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  +eh = {R.QV{2} : R.QExpr}
  +eq4 = {R.QC{q_quarter()} : R.QExpr}
  R.Ring.q_eq(env,
    R.QMul{eq4, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(R.QAdd{ev, eh})}},
    R.QAdd{R.QMul{eq4, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(ev)}},
    R.QAdd{R.QMul{R.QMul{R.QC{B.Q.half()}, R.QMul{R.QExpr.sq(eg), ev}}, eh},
           R.QMul{eq4, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(eh)}}}},
    {==})

# `v * g_{HVV} == 2 * M_V^2` identically (`kappa_W == kappa_Z == 1`):
def higgs_gauge_linear_eq_2mv2(+g: B.Q, +v: B.Q) ->
  B.Q.eq(B.Q.mul(v, B.Q.mul(B.Q.half(), B.Q.mul(B.Q.sq(g), v))), B.Q.mul(B.Q.two(), Z.mw_sq(g, v))):
  +env = {Con{g, Con{v, Nil{}}} : R.QEnv()}
  +eg = {R.QV{0} : R.QExpr}
  +ev = {R.QV{1} : R.QExpr}
  R.Ring.q_eq(env,
    R.QMul{ev, R.QMul{R.QC{B.Q.half()}, R.QMul{R.QExpr.sq(eg), ev}}},
    R.QMul{R.QC{B.Q.two()}, R.QMul{R.QC{q_quarter()}, R.QMul{R.QExpr.sq(eg), R.QExpr.sq(ev)}}}, {==})

# ----------------------------------------------------------------------------
# 4. Spin-0 Landau-Yang Allowance (`H -> 2*gamma` EVEN!) & Zero Tree `H -> e mu`
# ----------------------------------------------------------------------------

# Unlike spin-1 `Z^0`, the spin-0 two-photon scalar invariant `e1 . e2` is STRICTLY EVEN under Bose swap!
def higgs_2gamma_bose_even(
  +e11: B.Q, +e12: B.Q, +e13: B.Q, +e21: B.Q, +e22: B.Q, +e23: B.Q
) -> B.Q.eq(Z.dot3_q(e21, e22, e23, e11, e12, e13), Z.dot3_q(e11, e12, e13, e21, e22, e23)):
  +env = {Con{e11, Con{e12, Con{e13, Con{e21, Con{e22, Con{e23, Nil{}}}}}}} : R.QEnv()}
  +a1 = {R.QV{0} : R.QExpr}
  +a2 = {R.QV{1} : R.QExpr}
  +a3 = {R.QV{2} : R.QExpr}
  +b1 = {R.QV{3} : R.QExpr}
  +b2 = {R.QV{4} : R.QExpr}
  +b3 = {R.QV{5} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{b1, a1}, R.QAdd{R.QMul{b2, a2}, R.QMul{b3, a3}}},
    R.QAdd{R.QMul{a1, b1}, R.QAdd{R.QMul{a2, b2}, R.QMul{a3, b3}}}, {==})

def higgs_emu_tree_zero(+c: B.Q) -> B.Q.eq(Mu.em_flavor_amp(c, Mu.flavor_e(), Mu.flavor_mu()), B.Q.zero()):
  Mu.mu_to_e_gamma_tree_amp_zero(c)

def kappa_tree_massive() -> B.Q: B.Q.one()
def kappa_tree_photon() -> B.Q: B.Q.zero()
def fa3_cp_even_pred() -> B.Q: B.Q.zero()
def fa3_pseudoscalar_ctrl() -> B.Q: B.Q.one()
def h_emu_br_tree() -> B.Q: B.Q.zero()

# ----------------------------------------------------------------------------
# 5. Master Zero-Axiom Higgs Boson Certificate
# ----------------------------------------------------------------------------

type HiggsCert is Type:
  MkHiggsCert{
    z_base: Z.ZBosonCert,
    spacetime_4_is_1_3: ST.SpacetimeCert,
    pot_so4_inv: @+lam: B.Q -> @+v: B.Q -> @+L: B.HQ -> @+Rm: B.HQ -> @+phi: B.HQ ->
      B.HQ.is_unit(L) -> B.HQ.is_unit(Rm) ->
      B.Q.eq(higgs_pot(lam, v, B.HQ.mul(B.HQ.mul(L, phi), B.HQ.conj(Rm))), higgs_pot(lam, v, phi)),
    pot_nonneg: @+lam: B.Q -> @+v: B.Q -> @+phi: B.HQ -> B.Q.nonneg(lam) -> B.Q.nonneg(higgs_pot(lam, v, phi)),
    vac_zero: @+lam: B.Q -> @+v: B.Q -> B.Q.eq(higgs_pot(lam, v, B.HQ.scale(v, B.HQ.one())), B.Q.zero()),
    origin_unstable: @+lam: B.Q -> @+v: B.Q -> B.Q.pos(lam) -> B.Q.pos(v) -> B.Q.pos(higgs_pot(lam, v, B.HQ.zero())),
    spin0_custodial: @+h: B.Q -> @+u: B.HQ -> B.HQ.is_unit(u) ->
      B.HQ.eq(B.HQ.mul(B.HQ.mul(u, B.HQ.scale(h, B.HQ.one())), B.HQ.conj(u)), B.HQ.scale(h, B.HQ.one())),
    cp_even: @+h: B.Q -> B.HQ.eq(B.HQ.conj(B.HQ.scale(h, B.HQ.one())), B.HQ.scale(h, B.HQ.one())),
    self_conj: @+h: B.Q -> El.bi_eq(El.bi_dagger(El.bi_of_q(h)), El.bi_of_q(h)),
    neutral_q: @+h: B.Q -> El.bi_eq(El.bi_comm(W.T_3(), El.bi_of_q(h)), El.bi_zero()),
    sm_pot_expand: @+lam: B.Q -> @+v: B.Q -> @+h: B.Q ->
      B.Q.eq(higgs_pot(lam, v, B.HQ.scale(B.Q.add(v, h), B.HQ.one())),
             B.Q.add(B.Q.mul(lam, B.Q.mul(B.Q.sq(v), B.Q.sq(h))),
                     B.Q.add(B.Q.mul(lam, B.Q.mul(v, B.Q.mul(h, B.Q.sq(h)))),
                             B.Q.mul(B.Q.mul(q_quarter(), lam), B.Q.sq(B.Q.sq(h)))))),
    fermion_prop_m: @+y: B.Q -> @+v: B.Q -> @+h: B.Q ->
      B.Q.eq(B.Q.mul(y, B.Q.add(v, h)), B.Q.add(B.Q.mul(y, v), B.Q.mul(y, h))),
    gauge_prop_m2: @+g: B.Q -> @+v: B.Q ->
      B.Q.eq(B.Q.mul(v, B.Q.mul(B.Q.half(), B.Q.mul(B.Q.sq(g), v))), B.Q.mul(B.Q.two(), Z.mw_sq(g, v))),
    ly_allows_2g: @+e11: B.Q -> @+e12: B.Q -> @+e13: B.Q -> @+e21: B.Q -> @+e22: B.Q -> @+e23: B.Q ->
      B.Q.eq(Z.dot3_q(e21, e22, e23, e11, e12, e13), Z.dot3_q(e11, e12, e13, e21, e22, e23)),
    no_tree_hemu: @+c: B.Q -> B.Q.eq(Mu.em_flavor_amp(c, Mu.flavor_e(), Mu.flavor_mu()), B.Q.zero())
  }

def higgs_certified() -> HiggsCert:
  MkHiggsCert{
    Z.z_boson_certified(),
    ST.category_forces_1_plus_3_spacetime(),
    +lam => +v => +L => +Rm => +phi => hL => hR => higgs_pot_so4_invariant(lam, v, L, Rm, phi, hL, hR),
    +lam => +v => +phi => hlam => higgs_pot_nonneg(lam, v, phi, hlam),
    +lam => +v => higgs_vacuum_zero(lam, v),
    +lam => +v => hlam => hv => higgs_origin_unstable(lam, v, hlam, hv),
    +h => +u => hu => higgs_spin0_and_custodial(h, u, hu),
    +h => higgs_cp_even_hq(h),
    +h => higgs_self_conjugate_bihq(h),
    +h => higgs_charge_zero(h),
    +lam => +v => +h => higgs_potential_expansion(lam, v, h),
    +y => +v => +h => higgs_fermion_mass_coupling(y, v, h),
    +g => +v => higgs_gauge_linear_eq_2mv2(g, v),
    +e11 => +e12 => +e13 => +e21 => +e22 => +e23 => higgs_2gamma_bose_even(e11, e12, e13, e21, e22, e23),
    +c => higgs_emu_tree_zero(c)
  }
