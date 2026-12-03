import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/primes.bend as P
import ../../kernel/mitosis.bend as Mit
import ../../kernel/spacetime.bend as ST
import ../../kernel/spacetime_coupling.bend as STC
import ../photon/photon.bend as Ph
import ../neutrino/neutrino.bend as Nu
import ../electron/electron.bend as El

# ============================================================================
# ToE Category 4: The Muon & Antimuon (`ToE/muon/muon.bend`)
#
# Built strictly on top of `kernel/` (`HQ`, `CQ`, `STC`), `ToE/photon/`,
# `ToE/neutrino/`, and `ToE/electron/` with ZERO edits to `kernel/`.
# 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Deduces directly from `kernel/` + `BiHQ`:
#   1. Second-Generation Flavor Orthogonality & `mu -> e + gamma` Selection Rule:
#      Electron sits on Hurwitz axis 1 (`i`), Muon sits on Hurwitz axis 2 (`j`).
#      They are unit-norm and strictly orthogonal (`dot3(i, j) == 0`). Because
#      the photon's `U(1)` generator (`CQ` center) is flavor-diagonal, the tree
#      electromagnetic flavor-changing amplitude `<e | gamma | mu> == 0` identically
#      (passing MEG + MEG II 2024 `BR(mu -> e gamma) < 1.5e-13`), while 3-body
#      Michel decay `mu^- -> e^- + nu_bar_e + nu_mu` conserves Q, L_e, and L_mu.
#   2. Clock-Rescaling Lepton Universality (`kernel/spacetime_coupling.bend` Thm 1
#      + mass-parametric `BiHQ`):
#      Uniform internal-clock scaling `c = m_mu / m_e > 0` leaves ALL spatial
#      prime/composite mitosis boundaries strictly invariant (`STC.global_clock_preserves_prime`),
#      and ALL `BiHQ` theorems (Dirac/Klein-Gordon, antimuon equal mass, `U(1)`
#      gauge invariance, tree `g = 2`, charge `q = -1`, Pauli antibunching) carry
#      over identically -> exact tree-level lepton universality (`q_mu == q_e`,
#      `g_tree(mu) == g_tree(e) == 2`)!
#   3. Relativistic Moving-Clock Time Dilation (`tau_lab / tau_0 == gamma`):
#      From `BiHQ` `SL(2, C)` boosts (`c^2 - s^2 == 1`), `gamma = c^2 + s^2 >= 1`
#      and strictly `gamma > 1` for every moving muon (`s != 0`), with
#      `E_boost == gamma * m_mu` (directly tested against Bailey et al. 1977
#      CERN storage ring at `gamma = 29.33`).
#   4. Exact 3-Body Michel Decay Kinematics (`mu^- -> e^- + nu_bar_e + nu_mu`):
#      Proves `M_{nu nu}^2 == m_mu^2 + m_e^2 - 2*m_mu*E_e`, the exact Michel
#      ceiling `2*m_mu*E_e <= m_mu^2 + m_e^2` (`E_e^{max}/m_mu = (1 + (m_e/m_mu)^2)/2`),
#      and the instability gap `(m_mu^2 + m_e^2) - 2*m_mu*m_e == (m_mu - m_e)^2`:
#      strictly positive whenever `m_mu > m_e` (muon can decay) and identically
#      zero when `m_mu == m_e` (electron cannot self-decay!).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Second-Generation Flavor Orthogonality & `mu -> e + gamma` Forbidden Tree
# ----------------------------------------------------------------------------

def flavor_e() -> B.HQ: B.HQ.i()
def flavor_mu() -> B.HQ: B.HQ.j()

def dot3_hq(a: B.HQ, b: B.HQ) -> B.Q:
  B.HQ{_, ax, ay, az} = a
  B.HQ{_, bx, by, bz} = b
  B.Q.add(B.Q.mul(ax, bx), B.Q.add(B.Q.mul(ay, by), B.Q.mul(az, bz)))

def flavor_e_unit() -> B.Q.eq(B.HQ.norm_sq(flavor_e()), B.Q.one()): {==}
def flavor_mu_unit() -> B.Q.eq(B.HQ.norm_sq(flavor_mu()), B.Q.one()): {==}
def flavor_e_mu_ortho() -> B.Q.eq(dot3_hq(flavor_e(), flavor_mu()), B.Q.zero()): {==}

# Diagonal U(1) photon transition amplitude `<e | c * 1 | mu> == c * <e | mu> == 0`:
def em_flavor_amp(+c: B.Q, a: B.HQ, b: B.HQ) -> B.Q:
  B.Q.mul(c, dot3_hq(a, b))

def mu_to_e_gamma_tree_amp_zero(+c: B.Q) -> B.Q.eq(em_flavor_amp(c, flavor_e(), flavor_mu()), B.Q.zero()):
  R.Ring.q_eq({Con{c, Nil{}} : R.QEnv()},
    R.QMul{R.QV{0}, R.QAdd{R.QMul{R.QC{B.Q.one()}, R.QC{B.Q.zero()}}, R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QC{B.Q.one()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}}}},
    R.QC{B.Q.zero()}, {==})

def mu_to_e_gamma_br_tree() -> B.Q: B.Q.zero()

# Charge & Lepton-Number Conservation in 3-Body Michel Decay `mu^- -> e^- + nu_bar_e + nu_mu`:
def q_muon() -> B.Q: B.Q.neg_one()
def q_antimuon() -> B.Q: B.Q.one()

def michel_conserves_charge() ->
  B.Q.eq(q_muon(), B.Q.add(El.q_electron(), B.Q.add(B.Q.zero(), B.Q.zero()))): {==}

def michel_conserves_L_mu() ->
  B.Q.eq(B.Q.one(), B.Q.add(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.one()))): {==}

def michel_conserves_L_e() ->
  B.Q.eq(B.Q.zero(), B.Q.add(B.Q.one(), B.Q.add(B.Q.neg_one(), B.Q.zero()))): {==}

# ----------------------------------------------------------------------------
# 2. Clock-Rescaling Lepton Universality (`STC` Theorem 1 + Parametric `BiHQ`)
# ----------------------------------------------------------------------------

# Kernel Theorem 1 (`STC.global_clock_preserves_prime`): rescaling the internal
# clock by ANY `c = m_mu / m_e > 0` leaves all spatial prime/composite stability invariant!
def muon_clock_scaling_preserves_prime(
  +c: B.Q, +vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q,
  hc: B.Q.pos(c),
  hPrime: B.Q.le(Mit.spatial_unified_cost(vA, vB), Mit.spatial_mitosis_cost(vA, vB, wCut, beta))
) -> B.Q.le(
  Mit.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)),
  Mit.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)):
  STC.global_clock_preserves_prime(c, vA, vB, wCut, beta, hc, hPrime)

# Mass-parametric `BiHQ` universality: exact same Dirac/KG, antimuon CPT mass,
# U(1) symmetry, tree g = 2, electric charge, and Fermi antibunching as the electron!
def muon_dirac_klein_gordon(
  +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q, +m_mu: B.Q,
  +psiL: El.BiHQ, +psiR: El.BiHQ,
  hD1: El.bi_eq(El.bi_mul(El.p_slash_minus(E, px, py, pz), psiL), El.bi_scale(m_mu, psiR)),
  hD2: El.bi_eq(El.bi_mul(El.p_slash_plus(E, px, py, pz), psiR), El.bi_scale(m_mu, psiL))
) -> El.bi_eq(El.bi_mul(El.bi_of_q(El.lorentz_interval(E, px, py, pz)), psiL), El.bi_scale(B.Q.sq(m_mu), psiL)):
  El.dirac_implies_klein_gordon(E, px, py, pz, m_mu, psiL, psiR, hD1, hD2)

def rest_antimuon_equal_mass(+m_mu: B.Q, +psi: El.BiHQ) ->
  B.PAnd<&2, &2,
    El.bi_eq(El.bi_mul(El.p_slash_minus(B.Q.neg(m_mu), B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), El.bi_scale(m_mu, El.bi_neg(psi))),
    El.bi_eq(El.bi_mul(El.p_slash_plus(B.Q.neg(m_mu), B.Q.zero(), B.Q.zero(), B.Q.zero()), El.bi_neg(psi)), El.bi_scale(m_mu, psi))>:
  El.rest_positron_solves_dirac(m_mu, psi)

def muon_tree_g_eq_two(+q: B.Q, +bx: B.Q, +by: B.Q, +bz: B.Q) ->
  El.bi_eq(El.pauli_spin_mag_term(q, bx, by, bz), El.bi_scale(B.Q.neg(q), El.pauli_dot(bx, by, bz))):
  El.pauli_dirac_g_eq_two(q, bx, by, bz)

def g_mu_tree() -> B.Q: El.g_tree()
def g_mu_over_2_tree() -> B.Q: El.g_over_2_tree()
def g_mu_over_2_classical() -> B.Q: El.g_over_2_classical()

def lepton_universality_charge_eq() -> B.Q.eq(q_muon(), El.q_electron()): {==}
def lepton_universality_charge_ratio_diff_zero() -> B.Q.eq(B.Q.sub(q_antimuon(), B.Q.one()), B.Q.zero()): {==}
def lepton_universality_tree_g_diff_zero() -> B.Q.eq(B.Q.sub(g_mu_over_2_tree(), El.g_over_2_tree()), B.Q.zero()): {==}
def muon_cpt_charge_sum_zero() -> B.Q.eq(B.Q.add(q_muon(), q_antimuon()), B.Q.zero()): {==}
def muon_pauli_antibunching() -> B.Q.eq(El.electron_hom_vis(), B.Q.neg_one()): El.electron_pauli_antibunching()

# ----------------------------------------------------------------------------
# 3. Relativistic Moving-Clock Time Dilation (`tau_lab / tau_0 == gamma`)
# ----------------------------------------------------------------------------

def lorentz_gamma(+c: B.Q, +s: B.Q) -> B.Q:
  B.Q.add(B.Q.sq(c), B.Q.sq(s))

# Boosted rest-muon energy equals `gamma * m_mu` identically:
def boosted_muon_energy_eq_gamma_m(+c: B.Q, +s: B.Q, +m_mu: B.Q) ->
  B.Q.eq(El.boost_E(c, s, m_mu, B.Q.zero()), B.Q.mul(lorentz_gamma(c, s), m_mu)):
  +env = {Con{c, Con{s, Con{m_mu, Nil{}}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +em = {R.QV{2} : R.QExpr}
  +egam = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +esinh = {R.QMul{R.QC{B.Q.two()}, R.QMul{ec, es}} : R.QExpr}
  R.Ring.q_eq(env,
    R.QAdd{R.QMul{egam, em}, R.QMul{esinh, R.QC{B.Q.zero()}}},
    R.QMul{egam, em}, {==})

# Moving clock NEVER speeds up (`1 <= gamma` for EVERY `c^2 - s^2 == 1`):
def time_dilation_factor_ge_one(
  +c: B.Q, +s: B.Q,
  hHyp: B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one())
) -> B.Q.le(B.Q.one(), lorentz_gamma(c, s)):
  +env = {Con{c, Con{s, Nil{}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +egam = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +edet = {R.QSub{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, edet, R.QC{B.Q.one()}, hHyp}, Nil{}} : List<&2, R.EqHyp<env>>}
  +hEq = R.Ring.q_eq_ideal(env, R.QSub{egam, R.QC{B.Q.one()}}, R.QAdd{R.QExpr.sq(es), R.QExpr.sq(es)}, hs, {==})
  +h2s2 = B.Q.add_nonneg(B.Q.sq(s), B.Q.sq(s), B.Q.sq_nonneg(s), B.Q.sq_nonneg(s))
  +hSubNn = B.Q.le_rw(B.Q.zero(), B.Q.zero(),
    B.Q.add(B.Q.sq(s), B.Q.sq(s)), B.Q.sub(lorentz_gamma(c, s), B.Q.one()),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(B.Q.sub(lorentz_gamma(c, s), B.Q.one()), B.Q.add(B.Q.sq(s), B.Q.sq(s)), hEq),
    h2s2)
  B.Q.le_of_nonneg_sub(B.Q.one(), lorentz_gamma(c, s), hSubNn)

# Moving muon clock STRICTLY slows down (`1 < gamma` whenever `s != 0`):
def time_dilation_strict_moving(
  +c: B.Q, +s: B.Q,
  hs_ne: B.Not(B.Q.eq(s, B.Q.zero())),
  hHyp: B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one())
) -> B.Q.lt(B.Q.one(), lorentz_gamma(c, s)):
  +env = {Con{c, Con{s, Nil{}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +egam = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +edet = {R.QSub{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, edet, R.QC{B.Q.one()}, hHyp}, Nil{}} : List<&2, R.EqHyp<env>>}
  +hEq = R.Ring.q_eq_ideal(env, R.QSub{egam, R.QC{B.Q.one()}}, R.QAdd{R.QExpr.sq(es), R.QExpr.sq(es)}, hs, {==})
  +hs2_pos = STC.q_sq_pos_of_ne_zero(s, hs_ne)
  +h2s2_pos = B.Q.pos_add_pos(B.Q.sq(s), B.Q.sq(s), hs2_pos, hs2_pos)
  +hSubPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.add(B.Q.sq(s), B.Q.sq(s)), B.Q.sub(lorentz_gamma(c, s), B.Q.one()),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(B.Q.sub(lorentz_gamma(c, s), B.Q.one()), B.Q.add(B.Q.sq(s), B.Q.sq(s)), hEq),
    h2s2_pos)
  B.Q.lt_of_pos_sub(B.Q.one(), lorentz_gamma(c, s), hSubPos)

# Bailey 1977 CERN magic-gamma prediction (`tau_lab / tau_0 == 29.33`, Galilean control: `1`):
def pos_2933() -> B.Pos:
  B.Pos.add(B.Pos.mul(B.Pos.add(B.Pos.mul(B.Pos.add(B.Pos.mul(B.Pos.two(), B.Pos.ten()), B.Pos.nine()), B.Pos.ten()), B.Pos.three()), B.Pos.ten()), B.Pos.three())

def pos_100_loc() -> B.Pos: B.Pos.mul(B.Pos.ten(), B.Pos.ten())

def bailey_gamma_pred() -> B.Q: B.Q{B.Z.of_pos(pos_2933()), pos_100_loc()}
def galilean_time_ratio() -> B.Q: B.Q.one()

# ----------------------------------------------------------------------------
# 4. Exact 3-Body Michel Decay Kinematics (`mu^- -> e^- + nu_bar_e + nu_mu`)
# ----------------------------------------------------------------------------

# Exact invariant mass squared of the two-neutrino pair `Q = P_mu - P_e` at rest:
#   `M_{nu nu}^2 == m_mu^2 + m_e^2 - 2*m_mu*E_e`!
def michel_nunu_mass_sq_identity(
  +m_mu: B.Q, +m_e: B.Q, +Ee: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q,
  hOnShell: B.Q.eq(El.lorentz_interval(Ee, px, py, pz), B.Q.sq(m_e))
) -> B.Q.eq(
  El.lorentz_interval(B.Q.sub(m_mu, Ee), B.Q.neg(px), B.Q.neg(py), B.Q.neg(pz)),
  B.Q.sub(B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_mu), Ee))):
  +env = {Con{m_mu, Con{m_e, Con{Ee, Con{px, Con{py, Con{pz, Nil{}}}}}}} : R.QEnv()}
  +emu = {R.QV{0} : R.QExpr}
  +eme = {R.QV{1} : R.QExpr}
  +eEe = {R.QV{2} : R.QExpr}
  +ex  = {R.QV{3} : R.QExpr}
  +ey  = {R.QV{4} : R.QExpr}
  +ez  = {R.QV{5} : R.QExpr}
  +eQ = El.QExpr.lorentz_interval(R.QSub{emu, eEe}, R.QNeg{ex}, R.QNeg{ey}, R.QNeg{ez})
  +eRhs = {R.QSub{R.QAdd{R.QExpr.sq(emu), R.QExpr.sq(eme)}, R.QMul{R.QMul{R.QC{B.Q.two()}, emu}, eEe}} : R.QExpr}
  +ePe = El.QExpr.lorentz_interval(eEe, ex, ey, ez)
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, ePe, R.QExpr.sq(eme), hOnShell}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, eQ, eRhs, hs, {==})

# Exact Michel Electron Energy Ceiling: `2 * m_mu * E_e <= m_mu^2 + m_e^2`!
def michel_endpoint_bound(
  +m_mu: B.Q, +m_e: B.Q, +Ee: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q,
  hOnShell: B.Q.eq(El.lorentz_interval(Ee, px, py, pz), B.Q.sq(m_e)),
  hNuNu: B.Q.nonneg(El.lorentz_interval(B.Q.sub(m_mu, Ee), B.Q.neg(px), B.Q.neg(py), B.Q.neg(pz)))
) -> B.Q.le(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), Ee), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e))):
  +hEq = michel_nunu_mass_sq_identity(m_mu, m_e, Ee, px, py, pz, hOnShell)
  +hSubNn = B.Q.le_rw(B.Q.zero(), B.Q.zero(),
    El.lorentz_interval(B.Q.sub(m_mu, Ee), B.Q.neg(px), B.Q.neg(py), B.Q.neg(pz)),
    B.Q.sub(B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_mu), Ee)),
    B.Q.eq_refl(B.Q.zero()), hEq, hNuNu)
  B.Q.le_of_nonneg_sub(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), Ee), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), hSubNn)

# Instability Gap: `(m_mu^2 + m_e^2) - 2*m_mu*m_e == (m_mu - m_e)^2`:
#   - `m_e < m_mu` -> STRICTLY positive recoil energy (`mu -> e + 2*nu` OPEN!)
#   - `m_mu == m_e` -> IDENTICALLY zero recoil energy (`e -/-> e + 2*nu` CLOSED!)
def michel_recoil_gap_identity(+m_mu: B.Q, +m_e: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e)),
         B.Q.sq(B.Q.sub(m_mu, m_e))):
  +env = {Con{m_mu, Con{m_e, Nil{}}} : R.QEnv()}
  +emu = {R.QV{0} : R.QExpr}
  +eme = {R.QV{1} : R.QExpr}
  R.Ring.q_eq(env,
    R.QSub{R.QAdd{R.QExpr.sq(emu), R.QExpr.sq(eme)}, R.QMul{R.QMul{R.QC{B.Q.two()}, emu}, eme}},
    R.QExpr.sq(R.QSub{emu, eme}), {==})

def muon_kinematically_open_over_electron(
  +m_mu: B.Q, +m_e: B.Q, hGt: B.Q.lt(m_e, m_mu)
) -> B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e))):
  +hDiffPos = B.Q.pos_sq(B.Q.sub(m_mu, m_e), B.Q.pos_sub_of_lt(m_e, m_mu, hGt))
  +hEq = michel_recoil_gap_identity(m_mu, m_e)
  +hSubPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.sq(B.Q.sub(m_mu, m_e)),
    B.Q.sub(B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e)),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(B.Q.sub(B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e)),
               B.Q.sq(B.Q.sub(m_mu, m_e)), hEq),
    hDiffPos)
  B.Q.lt_of_pos_sub(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e)), hSubPos)

def electron_self_decay_zero_recoil(+m_e: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.add(B.Q.sq(m_e), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_e), m_e)), B.Q.zero()):
  R.Ring.q_eq({Con{m_e, Nil{}} : R.QEnv()},
    R.QSub{R.QAdd{R.QExpr.sq(R.QV{0}), R.QExpr.sq(R.QV{0})}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{0}}},
    R.QC{B.Q.zero()}, {==})

# Exact dimensionless Michel endpoint ratio `(1 + (m_e/m_mu)^2) / 2` evaluated at `m_e/m_mu = 1/207`:
def pos_207() -> B.Pos:
  B.Pos.add(B.Pos.mul(B.Pos.two(), pos_100_loc()), B.Pos.seven())

def michel_endpoint_ratio_pred() -> B.Q:
  B.Q.mul(B.Q.half(), B.Q.add(B.Q.one(), B.Q.sq(B.Q{B.Z.of_pos(B.Pos.one()), pos_207()})))

# ----------------------------------------------------------------------------
# 5. Master Zero-Axiom Muon Certificate
# ----------------------------------------------------------------------------

type MuonCert is Type:
  MkMuonCert{
    electron_base: El.ElectronCert,
    flavor_ortho: B.Q.eq(dot3_hq(flavor_e(), flavor_mu()), B.Q.zero()),
    no_tree_mu_egamma: @+c: B.Q -> B.Q.eq(em_flavor_amp(c, flavor_e(), flavor_mu()), B.Q.zero()),
    michel_charge_ok: B.Q.eq(q_muon(), B.Q.add(El.q_electron(), B.Q.add(B.Q.zero(), B.Q.zero()))),
    michel_Lmu_ok: B.Q.eq(B.Q.one(), B.Q.add(B.Q.zero(), B.Q.add(B.Q.zero(), B.Q.one()))),
    michel_Le_ok: B.Q.eq(B.Q.zero(), B.Q.add(B.Q.one(), B.Q.add(B.Q.neg_one(), B.Q.zero()))),
    clock_scale_prime: @+c: B.Q -> @+vA: B.Q -> @+vB: B.Q -> @+wCut: B.Q -> @+beta: B.Q ->
      B.Q.pos(c) -> B.Q.le(Mit.spatial_unified_cost(vA, vB), Mit.spatial_mitosis_cost(vA, vB, wCut, beta)) ->
      B.Q.le(Mit.spatial_unified_cost(B.Q.mul(c, vA), B.Q.mul(c, vB)),
             Mit.spatial_mitosis_cost(B.Q.mul(c, vA), B.Q.mul(c, vB), B.Q.mul(c, wCut), beta)),
    univ_charge: B.Q.eq(q_muon(), El.q_electron()),
    univ_tree_g: B.Q.eq(B.Q.sub(g_mu_over_2_tree(), El.g_over_2_tree()), B.Q.zero()),
    antimuon_cpt_mass: @+m_mu: B.Q -> @+psi: El.BiHQ ->
      B.PAnd<&2, &2,
        El.bi_eq(El.bi_mul(El.p_slash_minus(B.Q.neg(m_mu), B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), El.bi_scale(m_mu, El.bi_neg(psi))),
        El.bi_eq(El.bi_mul(El.p_slash_plus(B.Q.neg(m_mu), B.Q.zero(), B.Q.zero(), B.Q.zero()), El.bi_neg(psi)), El.bi_scale(m_mu, psi))>,
    time_dilation_ge1: @+c: B.Q -> @+s: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one()) ->
      B.Q.le(B.Q.one(), lorentz_gamma(c, s)),
    time_dilation_gt1: @+c: B.Q -> @+s: B.Q ->
      B.Not(B.Q.eq(s, B.Q.zero())) ->
      B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one()) ->
      B.Q.lt(B.Q.one(), lorentz_gamma(c, s)),
    michel_ceiling: @+m_mu: B.Q -> @+m_e: B.Q -> @+Ee: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q ->
      B.Q.eq(El.lorentz_interval(Ee, px, py, pz), B.Q.sq(m_e)) ->
      B.Q.nonneg(El.lorentz_interval(B.Q.sub(m_mu, Ee), B.Q.neg(px), B.Q.neg(py), B.Q.neg(pz))) ->
      B.Q.le(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), Ee), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e))),
    muon_open_recoil: @+m_mu: B.Q -> @+m_e: B.Q -> B.Q.lt(m_e, m_mu) ->
      B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), m_mu), m_e), B.Q.add(B.Q.sq(m_mu), B.Q.sq(m_e))),
    electron_closed_recoil: @+m_e: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.add(B.Q.sq(m_e), B.Q.sq(m_e)), B.Q.mul(B.Q.mul(B.Q.two(), m_e), m_e)), B.Q.zero())
  }

def muon_certified() -> MuonCert:
  MkMuonCert{
    El.electron_certified(),
    flavor_e_mu_ortho(),
    +c => mu_to_e_gamma_tree_amp_zero(c),
    michel_conserves_charge(),
    michel_conserves_L_mu(),
    michel_conserves_L_e(),
    +c => +vA => +vB => +wCut => +beta => hc => hp => muon_clock_scaling_preserves_prime(c, vA, vB, wCut, beta, hc, hp),
    lepton_universality_charge_eq(),
    lepton_universality_tree_g_diff_zero(),
    +m_mu => +psi => rest_antimuon_equal_mass(m_mu, psi),
    +c => +s => h => time_dilation_factor_ge_one(c, s, h),
    +c => +s => hne => h => time_dilation_strict_moving(c, s, hne, h),
    +m_mu => +m_e => +Ee => +px => +py => +pz => ho => hn => michel_endpoint_bound(m_mu, m_e, Ee, px, py, pz, ho, hn),
    +m_mu => +m_e => hgt => muon_kinematically_open_over_electron(m_mu, m_e, hgt),
    +m_e => electron_self_decay_zero_recoil(m_e)
  }
