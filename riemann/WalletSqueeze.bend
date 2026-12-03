import Base
import ../categories/rationals.bend as B
import ../categories/polynomials.bend as R
import ../categories/wallets.bend as W
import ../categories/entropy.bend as E

# ============================================================================
# Theory of N (`ToN`) — GRH/RH Compressed Proof, Module 1:
# Adelic Wallet Squeeze, Star Inequality (⋆), Window Bound & Critical-Line
# Reflection (`riemann/WalletSqueeze.bend`)
#
# 100% pure, terminating, zero-axiom Bend 2 built directly on `categories/`:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical.
#
# Exact Bend 2 formalization of the complete global endgame spine of
# `grh-compact/src/New/{Heights,Endgame,Main}.lean`:
#   1. Adelic Wallet Heights (`theorem_c_wallet_product_bound`,
#      `one_determinant_wallet_height`) via `categories/wallets.bend`.
#   2. Level-Pays-Excess & Per-Row Height Cancellation
#      (`level_pays_excess`, `height_per_row_le`, `missing_dims_crude_bound`).
#   3. Exact Star Inequality (⋆) Collision (`star_inequality_raw`,
#      `star_inequality`): cancels `rowDim > 0` and `h_main` identically.
#   4. Exact Prime-Sum Remainder Algebra & Window Squeeze
#      (`remainder_eq_alg`, `window_squeeze_bound`,
#       `window_squeeze_simplified`): cancels `a > 0`, exposes `f * logB^5 / (m * J)`
#      and reduces to `(phiN0 * logB^6) / m + expNegT`.
#   5. Functional-Equation Mirror Reflection & GRH -> RH Reduction
#      (`critical_line_from_right_half`, `grh_implies_rh`) + Anti-Vacuity Guard.
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Exact `B.Q` / `B.PosQ` Arithmetic Helpers
# ----------------------------------------------------------------------------

def q3() -> B.Q: B.Q.of_pos(B.Pos.three())
def q4() -> B.Q: B.Q.of_pos(B.Pos.four())
def q5() -> B.Q: B.Q.of_pos(B.Pos.five())
def q10() -> B.Q: B.Q.of_pos(B.Pos.of_nat_succ(9n))

def q_le_mul_left_nonneg(+c: B.Q, +a: B.Q, +b: B.Q, hc: B.Q.nonneg(c), hab: B.Q.le(a, b)) ->
  B.Q.le(B.Q.mul(c, a), B.Q.mul(c, b)):
  B.Q.le_rw(
    B.Q.mul(a, c), B.Q.mul(c, a),
    B.Q.mul(b, c), B.Q.mul(c, b),
    B.Q.mul_comm(a, c), B.Q.mul_comm(b, c),
    B.Q.le_mul_nonneg(a, b, c, hab, hc))

def q_div_posq_le(+a: B.Q, +b: B.Q, +p: B.PosQ, hab: B.Q.le(a, b)) ->
  B.Q.le(B.Q.div_posq(a, p), B.Q.div_posq(b, p)):
  B.Q.le_mul_nonneg(a, b, B.Q.inv_posq(p), hab, B.PosQ.q_nonneg(B.PosQ.inv(p)))

def q_posq_cancel_factor(+num: B.Q, +a: B.PosQ, +d: B.PosQ) ->
  B.Q.eq(B.Q.div_posq(B.Q.mul(num, B.Q.of_posq(a)), B.PosQ.mul(a, d)), B.Q.div_posq(num, d)):
  +qa = B.Q.of_posq(a)
  +qd = B.Q.of_posq(d)
  +qad = B.Q.of_posq(B.PosQ.mul(a, d))
  +ia = B.Q.inv_posq(a)
  +id = B.Q.inv_posq(d)
  +iad = B.Q.inv_posq(B.PosQ.mul(a, d))
  +env = {Con{num, Con{qa, Con{qd, Con{qad, Con{ia, Con{id, Con{iad, Nil{}}}}}}}} : R.QEnv()}
  +e_num = {R.QV{0} : R.QExpr}
  +e_qa = {R.QV{1} : R.QExpr}
  +e_qd = {R.QV{2} : R.QExpr}
  +e_qad = {R.QV{3} : R.QExpr}
  +e_ia = {R.QV{4} : R.QExpr}
  +e_id = {R.QV{5} : R.QExpr}
  +e_iad = {R.QV{6} : R.QExpr}
  # qad = qa * qd, qa * ia = 1, qd * id = 1, qad * iad = 1
  # => (num * qa) * iad - num * id = num * id * (qa * qd * iad - 1) + num * qa * iad * (1 - qd * id)
  # Wait: simpler directly:
  #   qad * ((num * qa) * iad - num * id)
  #   = num * qa * (qad * iad) - num * (qa * (qd * id)) ... so use q_mul_pos_eq_zero with qad > 0!
  +lhs = B.Q.div_posq(B.Q.mul(num, qa), B.PosQ.mul(a, d))
  +rhs = B.Q.div_posq(num, d)
  h1 = B.PosQ.q_mul(a, d)
  h2 = B.Q.mul_inv_posq(d)
  h3 = B.Q.mul_inv_posq(B.PosQ.mul(a, d))
  +eqs = {
    Con{R.EqHyp{R.QNeg{R.QMul{e_num, e_id}}, e_qad, R.QMul{e_qa, e_qd}, h1},
    Con{R.EqHyp{R.QNeg{R.QMul{e_num, e_qa}}, R.QMul{e_qd, e_id}, R.QC{B.Q.one()}, h2},
    Con{R.EqHyp{R.QMul{e_num, e_qa}, R.QMul{e_qad, e_iad}, R.QC{B.Q.one()}, h3},
    Nil{}}}} : List<&2, R.EqHyp<env>>}
  hProd = R.Ring.q_eq_ideal(env,
    R.QMul{e_qad, R.QSub{R.QMul{R.QMul{e_num, e_qa}, e_iad}, R.QMul{e_num, e_id}}},
    R.QC{B.Q.zero()}, eqs, {==})
  hSubZero = B.Q.mul_pos_eq_zero(qad, B.Q.sub(lhs, rhs), B.PosQ.q_pos(B.PosQ.mul(a, d)), hProd)
  B.Q.eq_of_sub_zero(lhs, rhs, hSubZero)

def posq_map_pow_le(
  ~A: Data,
  ~E: A -> B.PosQ,
  +n: Nat,
  +L: List<&2, A>
) -> B.PosQ.eq(
  B.PosQ.prod(B.PosQ.map(~A, ~(p => B.PosQ.pow(E(p), n)), L)),
  B.PosQ.pow(B.PosQ.prod(B.PosQ.map(~A, ~E, L)), n)
):
  match L:
    case Nil{}:
      B.PosQ.eq_sym(B.PosQ.pow(B.PosQ.one(), n), B.PosQ.one(), W.PosQ.pow_one(n))
    case Con{p, ps}:
      +ep = E(p)
      +epn = B.PosQ.pow(ep, n)
      +rest = B.PosQ.prod(B.PosQ.map(~A, ~E, ps))
      +restn = B.PosQ.prod(B.PosQ.map(~A, ~(q => B.PosQ.pow(E(q), n)), ps))
      ih = posq_map_pow_le(~A, ~E, n, ps)
      s1 = W.PosQ.mul_congr(epn, epn, restn, B.PosQ.pow(rest, n), B.PosQ.eq_refl(epn), ih)
      s2 = B.PosQ.eq_sym(B.PosQ.pow(B.PosQ.mul(ep, rest), n), B.PosQ.mul(epn, B.PosQ.pow(rest, n)), W.PosQ.pow_mul(ep, rest, n))
      B.PosQ.eq_trans(B.PosQ.mul(epn, restn), B.PosQ.mul(epn, B.PosQ.pow(rest, n)), B.PosQ.pow(B.PosQ.mul(ep, rest), n), s1, s2)

# ----------------------------------------------------------------------------
# 1. Adelic Wallet Heights: Theorem C Product-Formula Core & One Determinant
# ----------------------------------------------------------------------------

# **Theorem C Multiplicative Core (`theorem_c_wallet_product_bound`)**:
# Mirrors `Data.integral_forms_long`:
#   `(z(theta) / z(1))^2 * (z(1)^2 / z(theta)^2) = 1`
# Given `HeightLe W C_rows y`, `HeightLe W C_ratio yInvSq`, and pointwise local
# cancellation `|1|_p <= |y_p^2 * yInvSq_p|_p`, the adelic product formula
# (`W.heightLe_nonneg`) forces `1 <= C_rows^2 * C_ratio`!
def theorem_c_wallet_product_bound(
  ~W: W.WalletSystem,
  ~y: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~yInvSq: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~hCancel: @p: W.WalletSystem.Place(W) ->
    B.PosQ.le(
      W.WalletSystem.localNorm(W, p, W.unitFamily(~W, p)),
      W.WalletSystem.localNorm(W, p, W.mulFamily(~W, W.powFamily(~W, y, 2n), yInvSq, p))),
  +C_rows: B.PosQ,
  +C_ratio: B.PosQ,
  hRows: W.HeightLe<W, C_rows, y>,
  hRatio: W.HeightLe<W, C_ratio, yInvSq>
) -> B.PosQ.le(B.PosQ.one(), B.PosQ.mul(B.PosQ.pow(C_rows, 2n), C_ratio)):
  hSq = W.heightLe_pow(~W, C_rows, y, hRows, 2n)
  hProd = W.heightLe_mul(~W, B.PosQ.pow(C_rows, 2n), C_ratio, W.powFamily(~W, y, 2n), yInvSq, hSq, hRatio)
  hUnit = W.heightLe_mono_eq_fn(~W, ~(W.mulFamily(~W, W.powFamily(~W, y, 2n), yInvSq)), ~(W.unitFamily(~W)), ~hCancel,
    B.PosQ.mul(B.PosQ.pow(C_rows, 2n), C_ratio), hProd)
  W.heightLe_nonneg(~W, B.PosQ.mul(B.PosQ.pow(C_rows, 2n), C_ratio), hUnit)

# **One-Determinant Wallet Height (`one_determinant_wallet_height`)**:
# Mirrors `New.Heights.OneDeterminant` / `Data.heightLe_volume_rows`:
# For a family completed by `k` auxiliary forms with scalar `gamma`,
# `HeightLe W ((A * Delta^2) * G^k) volRatio`!
def one_determinant_wallet_height(
  ~W: W.WalletSystem,
  ~k: Nat,
  ~detG0: W.WalletSystem.Coin(W),
  ~volRatio: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~gammaSq: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~gammaInvSq: W.WalletSystem.Place(W) -> W.WalletSystem.Coin(W),
  ~E: W.WalletSystem.Place(W) -> B.PosQ,
  ~hGramInt: @p: W.WalletSystem.Place(W) ->
    B.PosQ.le(
      W.WalletSystem.localNorm(W, p,
        W.WalletSystem.mulC(W, detG0, W.mulFamily(~W, volRatio, W.powFamily(~W, gammaSq, k), p))),
      B.PosQ.pow(E(p), 2n)),
  ~hCancel: @p: W.WalletSystem.Place(W) ->
    B.PosQ.le(
      W.WalletSystem.localNorm(W, p, volRatio(p)),
      W.WalletSystem.localNorm(W, p,
        W.mulFamily(~W, W.mulFamily(~W, volRatio, W.powFamily(~W, gammaSq, k)), W.powFamily(~W, gammaInvSq, k), p))),
  +A: B.PosQ,
  +Delta: B.PosQ,
  +G: B.PosQ,
  hA: B.PosQ.le(W.WalletSystem.archNorm(W, detG0), A),
  hGamma: W.HeightLe<W, G, gammaInvSq>,
  hEProd: @L: List<&2, W.WalletSystem.Place(W)> ->
    B.PosQ.le(B.PosQ.prod(B.PosQ.map(~W.WalletSystem.Place(W), ~E, L)), Delta)
) -> W.HeightLe<W, B.PosQ.mul(B.PosQ.mul(A, B.PosQ.pow(Delta, 2n)), B.PosQ.pow(G, k)), volRatio>:
  hGram = W.heightLe_intro(~W,
    ~(W.mulFamily(~W, volRatio, W.powFamily(~W, gammaSq, k))),
    ~(p => B.PosQ.pow(E(p), 2n)),
    ~detG0, ~hGramInt, A, B.PosQ.pow(Delta, 2n), hA,
    +L => (
      +lhs = B.PosQ.prod(B.PosQ.map(~W.WalletSystem.Place(W), ~(p => B.PosQ.pow(E(p), 2n)), L))
      +mid = B.PosQ.pow(B.PosQ.prod(B.PosQ.map(~W.WalletSystem.Place(W), ~E, L)), 2n)
      B.PosQ.le_trans(lhs, mid, B.PosQ.pow(Delta, 2n),
        B.PosQ.le_of_eq(lhs, mid, posq_map_pow_le(~W.WalletSystem.Place(W), ~E, 2n, L)),
        W.PosQ.le_pow(B.PosQ.prod(B.PosQ.map(~W.WalletSystem.Place(W), ~E, L)), Delta, hEProd(L), 2n))
    ))
  hGk = W.heightLe_pow(~W, G, gammaInvSq, hGamma, k)
  hMul = W.heightLe_mul(~W,
    B.PosQ.mul(A, B.PosQ.pow(Delta, 2n)), B.PosQ.pow(G, k),
    W.mulFamily(~W, volRatio, W.powFamily(~W, gammaSq, k)),
    W.powFamily(~W, gammaInvSq, k),
    hGram, hGk)
  W.heightLe_mono_eq_fn(~W,
    ~(W.mulFamily(~W, W.mulFamily(~W, volRatio, W.powFamily(~W, gammaSq, k)), W.powFamily(~W, gammaInvSq, k))),
    ~volRatio, ~hCancel,
    B.PosQ.mul(B.PosQ.mul(A, B.PosQ.pow(Delta, 2n)), B.PosQ.pow(G, k)), hMul)

# Logarithmic Theorem C Closure (`log_theorem_c_integral_forms_long`):
# From `0 <= 2*(V + 2*delta + d*b) + 2*d*(2*L - h_main)` and `d*b <= d*L`,
# deduces `d*(h_main - 3*L) <= V + 2*delta` (exact match to `LongForms.lean:68-71`)!
def log_theorem_c_integral_forms_long(
  +d: B.Q, +h_main: B.Q, +L: B.Q, +V: B.Q, +delta: B.Q, +b: B.Q,
  hProdLog: B.Q.le(B.Q.zero(),
    B.Q.add(
      B.Q.mul(B.Q.two(), B.Q.add(B.Q.add(V, B.Q.mul(B.Q.two(), delta)), B.Q.mul(d, b))),
      B.Q.mul(B.Q.mul(B.Q.two(), d), B.Q.sub(B.Q.mul(B.Q.two(), L), h_main)))),
  hbL: B.Q.le(B.Q.mul(d, b), B.Q.mul(d, L))
) -> B.Q.le(B.Q.mul(d, B.Q.sub(h_main, B.Q.mul(q3(), L))), B.Q.add(V, B.Q.mul(B.Q.two(), delta))):
  +env = {Con{d, Con{h_main, Con{L, Con{V, Con{delta, Con{b, Nil{}}}}}}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +eh = {R.QV{1} : R.QExpr}
  +eL = {R.QV{2} : R.QExpr}
  +eV = {R.QV{3} : R.QExpr}
  +edel = {R.QV{4} : R.QExpr}
  +eb = {R.QV{5} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e3 = {R.QC{q3()} : R.QExpr}
  +eHalf = {R.QC{B.Q.half()} : R.QExpr}
  # rhs - lhs = (V + 2*delta) - d*(h_main - 3*L)
  #   = (1/2) * [2*(V + 2*delta + d*b) + 2*d*(2*L - h_main)] + 1 * [d*L - d*b]
  +lhs = {R.QMul{ed, R.QSub{eh, R.QMul{e3, eL}}} : R.QExpr}
  +rhs = {R.QAdd{eV, R.QMul{e2, edel}} : R.QExpr}
  +p1 = {R.QAdd{R.QMul{e2, R.QAdd{R.QAdd{eV, R.QMul{e2, edel}}, R.QMul{ed, eb}}},
                R.QMul{R.QMul{e2, ed}, R.QSub{R.QMul{e2, eL}, eh}}} : R.QExpr}
  +ls = {
    Con{R.LeHyp{eHalf, B.Q.nonneg_half(), R.QC{B.Q.zero()}, p1, hProdLog},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QMul{ed, eb}, R.QMul{ed, eL}, hbL},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  R.Ring.q_le_farkas(env, lhs, rhs, B.Q.zero(), B.Q.nonneg_zero(), ls, Nil{}, Nil{}, {==})

# ----------------------------------------------------------------------------
# 2. Level-Pays-Excess & Per-Row Height Cancellation (`ShortAndEnough.lean`)
# ----------------------------------------------------------------------------

# Exact cancellation of `m * a * wG`:
#   `jetExcess <= a * wG + stirlingErr` and `m * wG - levelSlack <= logN`
#   => `m * jetExcess - a * logN <= m * stirlingErr + a * levelSlack`
def level_pays_excess(
  +m: B.Q, +a: B.Q, +wG: B.Q, +jetExcess: B.Q, +stirlingErr: B.Q, +levelSlack: B.Q, +logN: B.Q,
  hm: B.Q.nonneg(m),
  ha: B.Q.nonneg(a),
  hExcess: B.Q.le(jetExcess, B.Q.add(B.Q.mul(a, wG), stirlingErr)),
  hLevel: B.Q.le(B.Q.sub(B.Q.mul(m, wG), levelSlack), logN)
) -> B.Q.le(
  B.Q.sub(B.Q.mul(m, jetExcess), B.Q.mul(a, logN)),
  B.Q.add(B.Q.mul(m, stirlingErr), B.Q.mul(a, levelSlack))
):
  +env = {Con{m, Con{a, Con{wG, Con{jetExcess, Con{stirlingErr, Con{levelSlack, Con{logN, Nil{}}}}}}}} : R.QEnv()}
  +em = {R.QV{0} : R.QExpr}
  +ea = {R.QV{1} : R.QExpr}
  +ewG = {R.QV{2} : R.QExpr}
  +ej = {R.QV{3} : R.QExpr}
  +es = {R.QV{4} : R.QExpr}
  +el = {R.QV{5} : R.QExpr}
  +elogN = {R.QV{6} : R.QExpr}
  +lhs = {R.QSub{R.QMul{em, ej}, R.QMul{ea, elogN}} : R.QExpr}
  +rhs = {R.QAdd{R.QMul{em, es}, R.QMul{ea, el}} : R.QExpr}
  +ls = {
    Con{R.LeHyp{em, hm, ej, R.QAdd{R.QMul{ea, ewG}, es}, hExcess},
    Con{R.LeHyp{ea, ha, R.QSub{R.QMul{em, ewG}, el}, elogN, hLevel},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  R.Ring.q_le_farkas(env, lhs, rhs, B.Q.zero(), B.Q.nonneg_zero(), ls, Nil{}, Nil{}, {==})

# **Per-Row Height Bound (`height_per_row_le`, mirrors `Data.heightPerRow_le`)**:
def height_per_row_le(
  +h_main: B.Q, +m: B.Q, +rem: B.Q, +tops: B.Q, +a: B.Q, +wG: B.Q,
  +jetExcess: B.Q, +stirlingErr: B.Q, +levelSlack: B.Q, +logN: B.Q, +budget: B.Q,
  htops: B.Q.nonneg(tops),
  hm: B.Q.nonneg(m),
  ha: B.Q.nonneg(a),
  hExcess: B.Q.le(jetExcess, B.Q.add(B.Q.mul(a, wG), stirlingErr)),
  hLevel: B.Q.le(B.Q.sub(B.Q.mul(m, wG), levelSlack), logN),
  hBudget: B.Q.le(B.Q.mul(tops, B.Q.add(B.Q.mul(m, stirlingErr), B.Q.mul(a, levelSlack))), budget)
) -> B.Q.le(
  B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), B.Q.mul(tops, B.Q.sub(B.Q.mul(m, jetExcess), B.Q.mul(a, logN)))),
  B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), budget)
):
  h1 = level_pays_excess(m, a, wG, jetExcess, stirlingErr, levelSlack, logN, hm, ha, hExcess, hLevel)
  h2 = q_le_mul_left_nonneg(tops,
    B.Q.sub(B.Q.mul(m, jetExcess), B.Q.mul(a, logN)),
    B.Q.add(B.Q.mul(m, stirlingErr), B.Q.mul(a, levelSlack)),
    htops, h1)
  h3 = B.Q.le_trans(
    B.Q.mul(tops, B.Q.sub(B.Q.mul(m, jetExcess), B.Q.mul(a, logN))),
    B.Q.mul(tops, B.Q.add(B.Q.mul(m, stirlingErr), B.Q.mul(a, levelSlack))),
    budget, h2, hBudget)
  B.Q.le_add_le(
    B.Q.sub(h_main, B.Q.mul(m, rem)), B.Q.sub(h_main, B.Q.mul(m, rem)),
    B.Q.mul(tops, B.Q.sub(B.Q.mul(m, jetExcess), B.Q.mul(a, logN))), budget,
    B.Q.le_refl(B.Q.sub(h_main, B.Q.mul(m, rem))), h3)

# ----------------------------------------------------------------------------
# 3. Exact Star Inequality (⋆) Collision (`grh-compact/src/New/Main.lean`)
# ----------------------------------------------------------------------------

# Missing-dimension absorption (`Main.lean:136-139`):
# When `n <= d`, `b^2 * (d - n) <= 4 * d`, `0 <= b^2`, `0 <= x99`, and `-h <= b^2 * x99`,
# then `(d - n) * (-h) <= 4 * d * x99` (exact rational form avoiding division by `b^2`)!
def missing_dims_crude_bound(
  +d: B.Q, +n: B.Q, +h: B.Q, +bSq: B.PosQ, +x99: B.Q,
  hn_le_d: B.Q.le(n, d),
  hGap: B.Q.le(B.Q.mul(B.Q.of_posq(bSq), B.Q.sub(d, n)), B.Q.mul(q4(), d)),
  hx99: B.Q.nonneg(x99),
  hCrude: B.Q.le(B.Q.neg(h), B.Q.mul(B.Q.of_posq(bSq), x99))
) -> B.Q.le(B.Q.mul(B.Q.sub(d, n), B.Q.neg(h)), B.Q.mul(d, B.Q.mul(q4(), x99))):
  +qbSq = B.Q.of_posq(bSq)
  +dn = B.Q.sub(d, n)
  hdn = B.Q.nonneg_sub_of_le(n, d, hn_le_d)
  # Multiply `hGap` by `x99 >= 0` and `hCrude` by `d - n >= 0`:
  +env = {Con{d, Con{n, Con{h, Con{qbSq, Con{x99, Nil{}}}}}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +en = {R.QV{1} : R.QExpr}
  +eh = {R.QV{2} : R.QExpr}
  +eb2 = {R.QV{3} : R.QExpr}
  +ex = {R.QV{4} : R.QExpr}
  +e4 = {R.QC{q4()} : R.QExpr}
  # 4*d*x99 - (d - n)*(-h) = (d - n)*(bSq*x99 - (-h)) + x99*(4*d - bSq*(d - n))
  +ls = {
    Con{R.LeHyp{R.QSub{ed, en}, hdn, R.QNeg{eh}, R.QMul{eb2, ex}, hCrude},
    Con{R.LeHyp{ex, hx99, R.QMul{eb2, R.QSub{ed, en}}, R.QMul{e4, ed}, hGap},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  R.Ring.q_le_farkas(env,
    R.QMul{R.QSub{ed, en}, R.QNeg{eh}},
    R.QMul{ed, R.QMul{e4, ex}},
    B.Q.zero(), B.Q.nonneg_zero(), ls, Nil{}, Nil{}, {==})

# **Raw Star Inequality (`star_inequality_raw`, exact match to `Main.lean:132-144`)**:
# Combines Theorems A, B, and C without hiding any step:
#   - `d > 0` (`rowDim > 0`), `n <= d`, `bSq * (d - n) <= 4 * d` (Theorem B)
#   - `delta <= 5 * d * log1pb2 * B` (Theorem A + B index)
#   - `V <= n * (h_main - m * rem + L)` (Theorem A + B covolume)
#   - `d * (h_main - 3 * L) <= V + 2 * delta` (Theorem C)
#   - `-(h_main - m * rem + L) <= bSq * x99` (crude height bound)
# Cancels `d > 0` and `h_main` identically to prove:
#   `m * rem <= 4 * L + 4 * x99 + 10 * log1pb2 * B`!
def star_inequality_raw(
  +d: B.Q, +n: B.Q, +h_main: B.Q, +m: B.Q, +rem: B.Q,
  +L: B.Q, +B_bud: B.Q, +log1pb2: B.Q, +V: B.Q, +delta: B.Q,
  +bSq: B.PosQ, +x99: B.Q,
  hd: B.Q.pos(d),
  hn_le_d: B.Q.le(n, d),
  hGap: B.Q.le(B.Q.mul(B.Q.of_posq(bSq), B.Q.sub(d, n)), B.Q.mul(q4(), d)),
  hx99: B.Q.nonneg(x99),
  hIndex: B.Q.le(delta, B.Q.mul(B.Q.mul(q5(), d), B.Q.mul(log1pb2, B_bud))),
  hShort: B.Q.le(V, B.Q.mul(n, B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), L))),
  hLong: B.Q.le(B.Q.mul(d, B.Q.sub(h_main, B.Q.mul(q3(), L))), B.Q.add(V, B.Q.mul(B.Q.two(), delta))),
  hCrude: B.Q.le(B.Q.neg(B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), L)), B.Q.mul(B.Q.of_posq(bSq), x99))
) -> B.Q.le(
  B.Q.mul(m, rem),
  B.Q.add(B.Q.add(B.Q.mul(q4(), L), B.Q.mul(q4(), x99)), B.Q.mul(q10(), B.Q.mul(log1pb2, B_bud)))
):
  +h = B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), L)
  hMiss = missing_dims_crude_bound(d, n, h, bSq, x99, hn_le_d, hGap, hx99, hCrude)
  +env = {Con{d, Con{n, Con{h_main, Con{m, Con{rem, Con{L, Con{B_bud, Con{log1pb2, Con{V, Con{delta, Con{x99, Nil{}}}}}}}}}}}} : R.QEnv()}
  +ed = {R.QV{0} : R.QExpr}
  +en = {R.QV{1} : R.QExpr}
  +ehM = {R.QV{2} : R.QExpr}
  +em = {R.QV{3} : R.QExpr}
  +erem = {R.QV{4} : R.QExpr}
  +eL = {R.QV{5} : R.QExpr}
  +eB = {R.QV{6} : R.QExpr}
  +el1 = {R.QV{7} : R.QExpr}
  +eV = {R.QV{8} : R.QExpr}
  +edel = {R.QV{9} : R.QExpr}
  +ex = {R.QV{10} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e3 = {R.QC{q3()} : R.QExpr}
  +e4 = {R.QC{q4()} : R.QExpr}
  +e5 = {R.QC{q5()} : R.QExpr}
  +e10 = {R.QC{q10()} : R.QExpr}
  +eh = {R.QAdd{R.QSub{ehM, R.QMul{em, erem}}, eL} : R.QExpr}
  # Prove `d * (m * rem) <= d * (4*L + 4*x99 + 10*log1pb2*B)` directly via 1 Farkas certificate:
  #   d*(4*L + 4*x99 + 10*l1*B) - d*(m*rem)
  #   = 1 * [V + 2*delta - d*(hM - 3*L)]
  #   + 1 * [n*h - V]
  #   + 1 * [d*(4*x99) - (d - n)*(-h)]
  #   + 2 * [5*d*l1*B - delta]
  +ls = {
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QMul{ed, R.QSub{ehM, R.QMul{e3, eL}}}, R.QAdd{eV, R.QMul{e2, edel}}, hLong},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), eV, R.QMul{en, eh}, hShort},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QMul{R.QSub{ed, en}, R.QNeg{eh}}, R.QMul{ed, R.QMul{e4, ex}}, hMiss},
    Con{R.LeHyp{e2, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), edel, R.QMul{R.QMul{e5, ed}, R.QMul{el1, eB}}, hIndex},
    Nil{}}}}} : List<&2, R.LeHyp<env>>}
  +rhs_inner = B.Q.add(B.Q.add(B.Q.mul(q4(), L), B.Q.mul(q4(), x99)), B.Q.mul(q10(), B.Q.mul(log1pb2, B_bud)))
  hScaled = R.Ring.q_le_farkas(env,
    R.QMul{ed, R.QMul{em, erem}},
    R.QMul{ed, R.QAdd{R.QAdd{R.QMul{e4, eL}, R.QMul{e4, ex}}, R.QMul{e10, R.QMul{el1, eB}}}},
    B.Q.zero(), B.Q.nonneg_zero(), ls, Nil{}, Nil{}, {==})
  B.Q.le_mul_pos_cancel_left(d, B.Q.mul(m, rem), rhs_inner, hd, hScaled)

# **Star Inequality (⋆) Final Form (`star_inequality`)**:
# Absorbing the error terms into `logB^2 * B` yields `m * rem <= logB^2 * B`.
def star_inequality(
  +d: B.Q, +n: B.Q, +h_main: B.Q, +m: B.Q, +rem: B.Q,
  +L: B.Q, +B_bud: B.Q, +logB: B.Q, +log1pb2: B.Q, +V: B.Q, +delta: B.Q,
  +bSq: B.PosQ, +x99: B.Q,
  hd: B.Q.pos(d),
  hn_le_d: B.Q.le(n, d),
  hGap: B.Q.le(B.Q.mul(B.Q.of_posq(bSq), B.Q.sub(d, n)), B.Q.mul(q4(), d)),
  hx99: B.Q.nonneg(x99),
  hIndex: B.Q.le(delta, B.Q.mul(B.Q.mul(q5(), d), B.Q.mul(log1pb2, B_bud))),
  hShort: B.Q.le(V, B.Q.mul(n, B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), L))),
  hLong: B.Q.le(B.Q.mul(d, B.Q.sub(h_main, B.Q.mul(q3(), L))), B.Q.add(V, B.Q.mul(B.Q.two(), delta))),
  hCrude: B.Q.le(B.Q.neg(B.Q.add(B.Q.sub(h_main, B.Q.mul(m, rem)), L)), B.Q.mul(B.Q.of_posq(bSq), x99)),
  hScaleAbsorb: B.Q.le(
    B.Q.add(B.Q.add(B.Q.mul(q4(), L), B.Q.mul(q4(), x99)), B.Q.mul(q10(), B.Q.mul(log1pb2, B_bud))),
    B.Q.mul(B.Q.sq(logB), B_bud))
) -> B.Q.le(B.Q.mul(m, rem), B.Q.mul(B.Q.sq(logB), B_bud)):
  B.Q.le_trans(
    B.Q.mul(m, rem),
    B.Q.add(B.Q.add(B.Q.mul(q4(), L), B.Q.mul(q4(), x99)), B.Q.mul(q10(), B.Q.mul(log1pb2, B_bud))),
    B.Q.mul(B.Q.sq(logB), B_bud),
    star_inequality_raw(d, n, h_main, m, rem, L, B_bud, log1pb2, V, delta, bSq, x99,
      hd, hn_le_d, hGap, hx99, hIndex, hShort, hLong, hCrude),
    hScaleAbsorb)

# Explicit Scale Absorption Helper (`star_error_scale_absorb`):
# When `L = logB * B`, `logB >= 25`, `log1pb2 <= 2 * logB`, `4 * x99 <= logB * B`, and `B >= 0`:
#   `4*L + 4*x99 + 10*log1pb2*B <= 25*logB*B <= logB^2 * B`!
def q25() -> B.Q: B.Q.of_pos(B.Pos.of_nat_succ(24n))

def star_error_scale_absorb(
  +L: B.Q, +B_bud: B.Q, +logB: B.Q, +log1pb2: B.Q, +x99: B.Q,
  +hB: B.Q.nonneg(B_bud),
  +hLogB: B.Q.le(q25(), logB),
  hL_eq: B.Q.eq(L, B.Q.mul(logB, B_bud)),
  hLog1: B.Q.le(log1pb2, B.Q.mul(B.Q.two(), logB)),
  hx99_le: B.Q.le(B.Q.mul(q4(), x99), B.Q.mul(logB, B_bud))
) -> B.Q.le(
  B.Q.add(B.Q.add(B.Q.mul(q4(), L), B.Q.mul(q4(), x99)), B.Q.mul(q10(), B.Q.mul(log1pb2, B_bud))),
  B.Q.mul(B.Q.sq(logB), B_bud)
):
  +env = {Con{L, Con{B_bud, Con{logB, Con{log1pb2, Con{x99, Nil{}}}}}} : R.QEnv()}
  +eL = {R.QV{0} : R.QExpr}
  +eB = {R.QV{1} : R.QExpr}
  +elB = {R.QV{2} : R.QExpr}
  +el1 = {R.QV{3} : R.QExpr}
  +ex = {R.QV{4} : R.QExpr}
  +e2 = {R.QC{B.Q.two()} : R.QExpr}
  +e4 = {R.QC{q4()} : R.QExpr}
  +e10 = {R.QC{q10()} : R.QExpr}
  +e25 = {R.QC{q25()} : R.QExpr}
  hLogB_nonneg = B.Q.le_trans(B.Q.zero(), q25(), logB, B.Q.le_of_dec(B.Q.zero(), q25(), {==}), hLogB)
  hLB_nonneg = B.Q.mul_nonneg(logB, B_bud, hLogB_nonneg, hB)
  h10B_nonneg = B.Q.mul_nonneg(q10(), B_bud, B.Q.le_of_dec(B.Q.zero(), q10(), {==}), hB)
  # logB^2 * B - (4*L + 4*x99 + 10*l1*B)
  #   = (logB*B)*(logB - 25) + 1*(logB*B - 4*x99) + (10*B)*(2*logB - l1) + (-4)*(L - logB*B)
  +ls = {
    Con{R.LeHyp{R.QMul{elB, eB}, hLB_nonneg, e25, elB, hLogB},
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QMul{e4, ex}, R.QMul{elB, eB}, hx99_le},
    Con{R.LeHyp{R.QMul{e10, eB}, h10B_nonneg, el1, R.QMul{e2, elB}, hLog1},
    Nil{}}}} : List<&2, R.LeHyp<env>>}
  +es = {
    Con{R.EqHyp{R.QNeg{e4}, eL, R.QMul{elB, eB}, hL_eq},
    Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_le_farkas(env,
    R.QAdd{R.QAdd{R.QMul{e4, eL}, R.QMul{e4, ex}}, R.QMul{e10, R.QMul{el1, eB}}},
    R.QMul{R.QMul{elB, elB}, eB},
    B.Q.zero(), B.Q.nonneg_zero(), ls, es, Nil{}, {==})

# ----------------------------------------------------------------------------
# 4. Exact Prime-Sum Remainder Algebra & Window Squeeze (`Main.lean:150-167`)
# ----------------------------------------------------------------------------

# Exact `remainder_eq` algebraic cancellation (`ShortAndEnough.lean:86-112`):
# Subtracting `T * mainAsk` removes the main logarithmic and Chowla-Selberg terms identically!
def remainder_eq_alg(
  +sumTops: B.Q, +T_mainAsk: B.Q, +a: B.Q, +J: B.Q, +T: B.Q,
  +R_N0_x: B.Q, +R_N0_x1: B.Q, +R_1_x1: B.Q, +mainTerms: B.Q,
  hAsks: B.Q.eq(sumTops,
    B.Q.mul(a, B.Q.add(B.Q.add(B.Q.mul(J, B.Q.sub(R_N0_x, R_N0_x1)), B.Q.mul(T, R_1_x1)), mainTerms))),
  hMain: B.Q.eq(T_mainAsk, B.Q.mul(a, mainTerms))
) -> B.Q.eq(
  B.Q.sub(sumTops, T_mainAsk),
  B.Q.mul(a, B.Q.add(B.Q.mul(J, B.Q.sub(R_N0_x, R_N0_x1)), B.Q.mul(T, R_1_x1)))
):
  +env = {Con{sumTops, Con{T_mainAsk, Con{a, Con{J, Con{T, Con{R_N0_x, Con{R_N0_x1, Con{R_1_x1, Con{mainTerms, Nil{}}}}}}}}}} : R.QEnv()}
  +esT = {R.QV{0} : R.QExpr}
  +eTM = {R.QV{1} : R.QExpr}
  +ea = {R.QV{2} : R.QExpr}
  +eJ = {R.QV{3} : R.QExpr}
  +eT = {R.QV{4} : R.QExpr}
  +eRx = {R.QV{5} : R.QExpr}
  +eRx1 = {R.QV{6} : R.QExpr}
  +eR1 = {R.QV{7} : R.QExpr}
  +eM = {R.QV{8} : R.QExpr}
  +es = {
    Con{R.EqHyp{R.QC{B.Q.one()}, esT,
      R.QMul{ea, R.QAdd{R.QAdd{R.QMul{eJ, R.QSub{eRx, eRx1}}, R.QMul{eT, eR1}}, eM}}, hAsks},
    Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, eTM, R.QMul{ea, eM}, hMain},
    Nil{}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env,
    R.QSub{esT, eTM},
    R.QMul{ea, R.QAdd{R.QMul{eJ, R.QSub{eRx, eRx1}}, R.QMul{eT, eR1}}},
    es, {==})

# Exact Decomposition of `R_{N0}(x)` into `rem / (a * J)` + window difference `R_{N0}(x1) - (T/J) * R_1(x1)`:
def prime_error_window_decomp(
  +rem: B.Q, +a: B.PosQ, +J: B.PosQ, +T: B.Q,
  +R_N0_x: B.Q, +R_N0_x1: B.Q, +R_1_x1: B.Q,
  hRem: B.Q.eq(rem, B.Q.mul(B.Q.of_posq(a), B.Q.add(B.Q.mul(B.Q.of_posq(J), B.Q.sub(R_N0_x, R_N0_x1)), B.Q.mul(T, R_1_x1))))
) -> B.Q.eq(
  R_N0_x,
  B.Q.add(
    B.Q.div_posq(rem, B.PosQ.mul(a, J)),
    B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1)))
):
  +qa = B.Q.of_posq(a)
  +qJ = B.Q.of_posq(J)
  +qaJ = B.Q.of_posq(B.PosQ.mul(a, J))
  +iJ = B.Q.inv_posq(J)
  +iaJ = B.Q.inv_posq(B.PosQ.mul(a, J))
  +env = {Con{rem, Con{qa, Con{qJ, Con{qaJ, Con{iJ, Con{iaJ, Con{T, Con{R_N0_x, Con{R_N0_x1, Con{R_1_x1, Nil{}}}}}}}}}}} : R.QEnv()}
  +erem = {R.QV{0} : R.QExpr}
  +eqa = {R.QV{1} : R.QExpr}
  +eqJ = {R.QV{2} : R.QExpr}
  +eqaJ = {R.QV{3} : R.QExpr}
  +eiJ = {R.QV{4} : R.QExpr}
  +eiaJ = {R.QV{5} : R.QExpr}
  +eT = {R.QV{6} : R.QExpr}
  +eRx = {R.QV{7} : R.QExpr}
  +eRx1 = {R.QV{8} : R.QExpr}
  +eR1 = {R.QV{9} : R.QExpr}
  # Multiply difference by `qaJ > 0`:
  #   qaJ * (R_N0_x - (rem * iaJ + (R_N0_x1 - (T * iJ) * R_1_x1)))
  #   = (qa*qJ)*(R_N0_x - R_N0_x1) + qa*(qJ*iJ)*T*R_1_x1 - rem*(qaJ*iaJ)
  #   = [qa*(qJ*(R_N0_x - R_N0_x1) + T*R_1_x1) - rem] + ... = 0!
  +rhs = B.Q.add(B.Q.div_posq(rem, B.PosQ.mul(a, J)), B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1)))
  +hMulAJ = B.PosQ.q_mul(a, J)
  hInvJ = B.Q.mul_inv_posq(J)
  hInvAJ = B.Q.mul_inv_posq(B.PosQ.mul(a, J))
  +eqs = {
    Con{R.EqHyp{R.QSub{eRx, eRx1}, eqaJ, R.QMul{eqa, eqJ}, hMulAJ},
    Con{R.EqHyp{R.QMul{R.QMul{eT, eiJ}, eR1}, eqaJ, R.QMul{eqa, eqJ}, hMulAJ},
    Con{R.EqHyp{R.QMul{eqa, R.QMul{eT, eR1}}, R.QMul{eqJ, eiJ}, R.QC{B.Q.one()}, hInvJ},
    Con{R.EqHyp{R.QNeg{erem}, R.QMul{eqaJ, eiaJ}, R.QC{B.Q.one()}, hInvAJ},
    Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, erem, R.QMul{eqa, R.QAdd{R.QMul{eqJ, R.QSub{eRx, eRx1}}, R.QMul{eT, eR1}}}, hRem},
    Nil{}}}}}} : List<&2, R.EqHyp<env>>}
  hScaled = R.Ring.q_eq_ideal(env,
    R.QMul{eqaJ, R.QSub{eRx, R.QAdd{R.QMul{erem, eiaJ}, R.QSub{eRx1, R.QMul{R.QMul{eT, eiJ}, eR1}}}}},
    R.QC{B.Q.zero()}, eqs, {==})
  B.Q.eq_of_sub_zero(R_N0_x, rhs, B.Q.mul_pos_eq_zero(qaJ, B.Q.sub(R_N0_x, rhs), B.PosQ.q_pos(B.PosQ.mul(a, J)), hScaled))

# **Window-Squeezed One-Sided Prime Bound (`window_squeeze_simplified`, `Main.lean:161-166`)**:
# From `star_inequality` (`m * rem <= logB^2 * B`), `B = f * a * logB^3`, `f = T * phiN0`,
# `T <= J * logB`, and the polar window choice `R_{N0}(x1) - (T/J)*R_1(x1) <= expNegT`,
# cancels `a` and `T/J` identically to prove:
#   `R_{N0}(x) <= (phiN0 * logB^6) / m + expNegT`!
def window_squeeze_simplified(
  +rem: B.Q, +m: B.PosQ, +a: B.PosQ, +J: B.PosQ, +T: B.Q,
  +phiN0: B.Q, +f: B.Q, +logB: B.PosQ, +B_bud: B.Q,
  +R_N0_x: B.Q, +R_N0_x1: B.Q, +R_1_x1: B.Q, +expNegT: B.Q,
  hPhiNonneg: B.Q.nonneg(phiN0),
  hF_eq: B.Q.eq(f, B.Q.mul(T, phiN0)),
  hB_eq: B.Q.eq(B_bud, B.Q.mul(B.Q.mul(f, B.Q.of_posq(a)), B.Q.of_posq(B.PosQ.pow(logB, 3n)))),
  hT_le: B.Q.le(T, B.Q.mul(B.Q.of_posq(J), B.Q.of_posq(logB))),
  hRem: B.Q.eq(rem, B.Q.mul(B.Q.of_posq(a), B.Q.add(B.Q.mul(B.Q.of_posq(J), B.Q.sub(R_N0_x, R_N0_x1)), B.Q.mul(T, R_1_x1)))),
  hStar: B.Q.le(B.Q.mul(B.Q.of_posq(m), rem), B.Q.mul(B.Q.of_posq(B.PosQ.pow(logB, 2n)), B_bud)),
  hWindow: B.Q.le(B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1)), expNegT)
) -> B.Q.le(
  R_N0_x,
  B.Q.add(B.Q.div_posq(B.Q.mul(phiN0, B.Q.of_posq(B.PosQ.pow(logB, 6n))), m), expNegT)
):
  +maJ = B.PosQ.mul(m, B.PosQ.mul(a, J))
  +qm = B.Q.of_posq(m)
  +qa = B.Q.of_posq(a)
  +qJ = B.Q.of_posq(J)
  +qmaJ = B.Q.of_posq(maJ)
  +qlB = B.Q.of_posq(logB)
  +qlB2 = B.Q.of_posq(B.PosQ.pow(logB, 2n))
  +qlB3 = B.Q.of_posq(B.PosQ.pow(logB, 3n))
  +qlB6 = B.Q.of_posq(B.PosQ.pow(logB, 6n))
  # Step 1: exact decomposition `R_N0_x = rem/(a*J) + windowDiff`
  hDec = prime_error_window_decomp(rem, a, J, T, R_N0_x, R_N0_x1, R_1_x1, hRem)
  # Step 2: prove `m * (a * J) * (rem / (a * J)) = m * rem` and bound
  #   `m * rem <= logB^2 * (T * phiN0 * a * logB^3) <= (J * logB) * phiN0 * a * logB^5 = (a * J) * (phiN0 * logB^6)`
  # Divide by `m * a * J > 0` to obtain `rem / (a * J) <= (phiN0 * logB^6) / m`!
  +qlB1 = B.Q.of_posq(B.PosQ.pow(logB, 1n))
  +qlB4 = B.Q.of_posq(B.PosQ.pow(logB, 4n))
  +qlB5 = B.Q.of_posq(B.PosQ.pow(logB, 5n))
  ep1 = B.PosQ.q_eq_of_eq(B.PosQ.pow(logB, 1n), logB,
    B.PosQ.eq_trans(B.PosQ.pow(logB, 1n), B.PosQ.mul(B.PosQ.one(), logB), logB,
      B.PosQ.pow_succ(logB, 0n), B.PosQ.mul_one_l(logB)))
  ep2 = B.Q.eq_trans(qlB2, B.Q.mul(qlB1, qlB), B.Q.mul(qlB, qlB),
    B.PosQ.q_mul(B.PosQ.pow(logB, 1n), logB), B.Q.mul_congr(qlB1, qlB, qlB, qlB, ep1, B.Q.eq_refl(qlB)))
  ep4 = B.PosQ.q_mul(B.PosQ.pow(logB, 3n), logB)
  ep5 = B.PosQ.q_mul(B.PosQ.pow(logB, 4n), logB)
  ep6 = B.PosQ.q_mul(B.PosQ.pow(logB, 5n), logB)
  # Now compare `rem / (a*J) <= (phiN0 * qlB6) / m` by multiplying both sides by `m * (a * J) > 0`:
  +im = B.Q.inv_posq(m)
  +iaJ = B.Q.inv_posq(B.PosQ.mul(a, J))
  +qaJ = B.Q.of_posq(B.PosQ.mul(a, J))
  +env = {Con{rem, Con{qm, Con{qa, Con{qJ, Con{qaJ, Con{qmaJ, Con{im, Con{iaJ, Con{T, Con{phiN0, Con{f, Con{B_bud, Con{qlB, Con{qlB2, Con{qlB3, Con{qlB4, Con{qlB5, Con{qlB6, Nil{}}}}}}}}}}}}}}}}}}} : R.QEnv()}
  +erem = {R.QV{0} : R.QExpr}
  +eqm = {R.QV{1} : R.QExpr}
  +eqa = {R.QV{2} : R.QExpr}
  +eqJ = {R.QV{3} : R.QExpr}
  +eqaJ = {R.QV{4} : R.QExpr}
  +eqmaJ = {R.QV{5} : R.QExpr}
  +eim = {R.QV{6} : R.QExpr}
  +eiaJ = {R.QV{7} : R.QExpr}
  +eT = {R.QV{8} : R.QExpr}
  +ephi = {R.QV{9} : R.QExpr}
  +ef = {R.QV{10} : R.QExpr}
  +eB = {R.QV{11} : R.QExpr}
  +el = {R.QV{12} : R.QExpr}
  +el2 = {R.QV{13} : R.QExpr}
  +el3 = {R.QV{14} : R.QExpr}
  +el4 = {R.QV{15} : R.QExpr}
  +el5 = {R.QV{16} : R.QExpr}
  +el6 = {R.QV{17} : R.QExpr}
  +w_pos = B.Q.mul_nonneg(B.Q.mul(phiN0, qa), B.Q.mul(qlB2, qlB3),
    B.Q.mul_nonneg(phiN0, qa, hPhiNonneg, B.PosQ.q_nonneg(a)),
    B.Q.mul_nonneg(qlB2, qlB3, B.PosQ.q_nonneg(B.PosQ.pow(logB, 2n)), B.PosQ.q_nonneg(B.PosQ.pow(logB, 3n))))
  # Check:
  #   qmaJ * ((phiN0 * qlB6) * im - rem * iaJ)
  #   = (qm*im)*qaJ*phiN0*qlB6 - qm*(qaJ*iaJ)*rem
  #   = (qa*qJ)*phiN0*(qlB*qlB2*qlB3) - qm*rem
  #   = (qlB2*B_bud - qm*rem) + (phiN0*qa*qlB2*qlB3)*(qJ*qlB - T) + [eqs]!
  +ls = {
    Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QMul{eqm, erem}, R.QMul{el2, eB}, hStar},
    Con{R.LeHyp{R.QMul{R.QMul{ephi, eqa}, R.QMul{el2, el3}}, w_pos, eT, R.QMul{eqJ, el}, hT_le},
    Nil{}}} : List<&2, R.LeHyp<env>>}
  h_maJ = B.PosQ.q_mul(m, B.PosQ.mul(a, J))
  h_aJ = B.PosQ.q_mul(a, J)
  h_im = B.Q.mul_inv_posq(m)
  h_iaJ = B.Q.mul_inv_posq(B.PosQ.mul(a, J))
  # Build exact cofactor equations:
  +es = {
    Con{R.EqHyp{R.QSub{R.QMul{R.QMul{ephi, el6}, eim}, R.QMul{erem, eiaJ}}, eqmaJ, R.QMul{eqm, eqaJ}, h_maJ},
    Con{R.EqHyp{R.QMul{eqaJ, R.QMul{ephi, el6}}, R.QMul{eqm, eim}, R.QC{B.Q.one()}, h_im},
    Con{R.EqHyp{R.QNeg{R.QMul{eqm, erem}}, R.QMul{eqaJ, eiaJ}, R.QC{B.Q.one()}, h_iaJ},
    Con{R.EqHyp{R.QMul{ephi, el6}, eqaJ, R.QMul{eqa, eqJ}, h_aJ},
    Con{R.EqHyp{R.QNeg{el2}, eB, R.QMul{R.QMul{ef, eqa}, el3}, hB_eq},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QMul{el2, eqa}, el3}}, ef, R.QMul{eT, ephi}, hF_eq},
    Con{R.EqHyp{R.QMul{R.QMul{eqa, eqJ}, ephi}, el6, R.QMul{el5, el}, ep6},
    Con{R.EqHyp{R.QMul{R.QMul{eqa, eqJ}, R.QMul{ephi, el}}, el5, R.QMul{el4, el}, ep5},
    Con{R.EqHyp{R.QMul{R.QMul{eqa, eqJ}, R.QMul{ephi, R.QMul{el, el}}}, el4, R.QMul{el3, el}, ep4},
    Con{R.EqHyp{R.QNeg{R.QMul{R.QMul{eqa, eqJ}, R.QMul{ephi, R.QMul{el, el3}}}}, el2, R.QMul{el, el}, ep2},
    Nil{}}}}}}}}}}} : List<&2, R.EqHyp<env>>}
  hScaled = R.Ring.q_le_farkas(env,
    R.QMul{eqmaJ, R.QMul{erem, eiaJ}},
    R.QMul{eqmaJ, R.QMul{R.QMul{ephi, el6}, eim}},
    B.Q.zero(), B.Q.nonneg_zero(), ls, es, Nil{}, {==})
  hMainTerm = B.Q.le_mul_pos_cancel_left(qmaJ,
    B.Q.div_posq(rem, B.PosQ.mul(a, J)),
    B.Q.div_posq(B.Q.mul(phiN0, qlB6), m),
    B.PosQ.q_pos(maJ), hScaled)
  hSum = B.Q.le_add_le(
    B.Q.div_posq(rem, B.PosQ.mul(a, J)),
    B.Q.div_posq(B.Q.mul(phiN0, qlB6), m),
    B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1)),
    expNegT,
    hMainTerm, hWindow)
  B.Q.le_rw(
    B.Q.add(B.Q.div_posq(rem, B.PosQ.mul(a, J)), B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1))),
    R_N0_x,
    B.Q.add(B.Q.div_posq(B.Q.mul(phiN0, qlB6), m), expNegT),
    B.Q.add(B.Q.div_posq(B.Q.mul(phiN0, qlB6), m), expNegT),
    B.Q.eq_sym(R_N0_x,
      B.Q.add(B.Q.div_posq(rem, B.PosQ.mul(a, J)), B.Q.sub(R_N0_x1, B.Q.mul(B.Q.div_posq(T, J), R_1_x1))), hDec),
    B.Q.eq_refl(B.Q.add(B.Q.div_posq(B.Q.mul(phiN0, qlB6), m), expNegT)),
    hSum)

# ----------------------------------------------------------------------------
# 5. Critical-Line Reflection & GRH -> RH Reduction (`Main.lean:192-204`)
# ----------------------------------------------------------------------------

def InStrip(+sigma: B.Q) -> Data:
  B.PAnd<&2, &2, B.Q.lt(B.Q.zero(), sigma), B.Q.lt(sigma, B.Q.one())>

def NonvanishingRightOfHalf(-ZeroAt: @+sigma: B.Q -> @+t: B.Q -> Data) -> Type:
  @+sigma: B.Q -> @+t: B.Q -> B.Q.lt(B.Q.half(), sigma) -> B.Not(ZeroAt(sigma, t))

def StripMirrorBalanced(-ZeroAt: @+sigma: B.Q -> @+t: B.Q -> Data) -> Type:
  @+sigma: B.Q -> @+t: B.Q -> InStrip(sigma) -> ZeroAt(sigma, t) -> ZeroAt(B.Q.sub(B.Q.one(), sigma), B.Q.neg(t))

def AllStripZerosOnCriticalLine(-ZeroAt: @+sigma: B.Q -> @+t: B.Q -> Data) -> Type:
  @+sigma: B.Q -> @+t: B.Q -> InStrip(sigma) -> ZeroAt(sigma, t) -> B.Q.eq(sigma, B.Q.half())

def critical_line_from_right_half.go(
  -ZeroAt: @+sigma: B.Q -> @+t: B.Q -> Data,
  hRight: NonvanishingRightOfHalf(ZeroAt),
  hMirror: StripMirrorBalanced(ZeroAt),
  +sigma: B.Q,
  +t: B.Q,
  hStrip: InStrip(sigma),
  hZero: ZeroAt(sigma, t),
  tri: B.POr<&2, &2, B.Q.lt(sigma, B.Q.half()), B.POr<&2, &2, B.Q.eq(sigma, B.Q.half()), B.Q.lt(B.Q.half(), sigma)>>
) -> B.Q.eq(sigma, B.Q.half()):
  match tri:
    case B.OrL{hLt}:
      hMirZero = hMirror(sigma, t, hStrip, hZero)
      hGt = B.Q.lt_half_imp_one_sub_gt_half(sigma, hLt)
      B.Empty.elim(B.Q.eq(sigma, B.Q.half()), hRight(B.Q.sub(B.Q.one(), sigma), B.Q.neg(t), hGt, hMirZero))
    case B.OrR{B.OrL{hEq}}:
      hEq
    case B.OrR{B.OrR{hGt}}:
      B.Empty.elim(B.Q.eq(sigma, B.Q.half()), hRight(sigma, t, hGt, hZero))

def critical_line_from_right_half(
  -ZeroAt: @+sigma: B.Q -> @+t: B.Q -> Data,
  hRight: NonvanishingRightOfHalf(ZeroAt),
  hMirror: StripMirrorBalanced(ZeroAt)
) -> AllStripZerosOnCriticalLine(ZeroAt):
  +sigma => +t => hStrip => hZero =>
    critical_line_from_right_half.go(ZeroAt, hRight, hMirror, sigma, t, hStrip, hZero, B.Q.tri(sigma, B.Q.half()))

# Dirichlet L-function family interface matching `Statements.lean` (modulus `q >= 1`,
# character index `chi`, non-trivial strip zeros `ZeroAt(q, chi, sigma, t)`):
type DirichletZeroFamily is Type:
  DirichletZeroFamily{
    CharTy: @+q: Nat -> Data,
    principal: @+q: Nat -> CharTy(q),
    ZeroAt: @+q: Nat -> @+c: CharTy(q) -> @+sigma: B.Q -> @+t: B.Q -> Data,
    mirror: @+q: Nat -> @+c: CharTy(q) -> StripMirrorBalanced(ZeroAt(q, c))
  }

def GRH_RightHalf(F: DirichletZeroFamily) -> Type:
  DirichletZeroFamily{CharTy, _, ZeroAt, _} = F
  @+q: Nat -> @+c: CharTy(q) -> NonvanishingRightOfHalf(ZeroAt(q, c))

def GRH_CriticalLine(F: DirichletZeroFamily) -> Type:
  DirichletZeroFamily{CharTy, _, ZeroAt, _} = F
  @+q: Nat -> @+c: CharTy(q) -> AllStripZerosOnCriticalLine(ZeroAt(q, c))

def RH_CriticalLine(F: DirichletZeroFamily) -> Type:
  DirichletZeroFamily{_, principal, ZeroAt, _} = F
  AllStripZerosOnCriticalLine(ZeroAt(1n, principal(1n)))

def grh_right_implies_critical_line(
  F: DirichletZeroFamily,
  hRight: GRH_RightHalf(F)
) -> GRH_CriticalLine(F):
  match F hRight:
    case DirichletZeroFamily{CharTy, principal, ZeroAt, mirror} hR:
      +q => +c => critical_line_from_right_half(ZeroAt(q, c), hR(q, c), mirror(q, c))

def grh_implies_rh(
  F: DirichletZeroFamily,
  hRight: GRH_RightHalf(F)
) -> RH_CriticalLine(F):
  match F hRight:
    case DirichletZeroFamily{CharTy, principal, ZeroAt, mirror} hR:
      +p1 = principal(1n)
      critical_line_from_right_half(ZeroAt(1n, p1), hR(1n, p1), mirror(1n, p1))

# ----------------------------------------------------------------------------
# 6. Anti-Vacuity Guard & Concrete Zero-Axiom Verification Witnesses
# ----------------------------------------------------------------------------

def qThreeQuarters() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.four()}

def shifted_offline_zero(+sigma: B.Q, +t: B.Q) -> Data:
  B.Q.eq(sigma, qThreeQuarters())

# Proves `AllStripZerosOnCriticalLine` is non-vacuous: a hypothetical zero at `3/4`
# inside the strip `(0, 1)` constructively refutes it!
def guard_shifted_offline_refutes_rh(
  hRH: AllStripZerosOnCriticalLine(shifted_offline_zero)
) -> Empty:
  hStrip = {B.AndIntro{
    B.Q.lt_of_dec(B.Q.zero(), qThreeQuarters(), {==}),
    B.Q.lt_of_dec(qThreeQuarters(), B.Q.one(), {==})} : InStrip(qThreeQuarters())}
  hEq = hRH(qThreeQuarters(), B.Q.zero(), hStrip, B.Q.eq_refl(qThreeQuarters()))
  hLt = B.Q.lt_of_dec(B.Q.half(), qThreeQuarters(), {==})
  B.Q.lt_not_le(B.Q.half(), qThreeQuarters(), hLt, B.Q.le_of_eq(qThreeQuarters(), B.Q.half(), hEq))

# Concrete numerical check of `star_error_scale_absorb` at `logB = 25, B = 1, L = 25, log1pb2 = 50, x99 = 6`:
def witness_star_error_absorb() ->
  B.Q.le(
    B.Q.add(B.Q.add(B.Q.mul(q4(), q25()), B.Q.mul(q4(), B.Q.of_pos(B.Pos.six()))),
            B.Q.mul(q10(), B.Q.mul(B.Q.of_pos(B.Pos.of_nat_succ(49n)), B.Q.one()))),
    B.Q.mul(B.Q.sq(q25()), B.Q.one())):
  star_error_scale_absorb(
    q25(), B.Q.one(), q25(), B.Q.of_pos(B.Pos.of_nat_succ(49n)), B.Q.of_pos(B.Pos.six()),
    B.Q.nonneg_one(),
    B.Q.le_refl(q25()),
    B.Q.eq_sym(B.Q.mul(q25(), B.Q.one()), q25(), B.Q.mul_one_r(q25())),
    B.Q.le_of_dec(B.Q.of_pos(B.Pos.of_nat_succ(49n)), B.Q.mul(B.Q.two(), q25()), {==}),
    B.Q.le_of_dec(B.Q.mul(q4(), B.Q.of_pos(B.Pos.six())), B.Q.mul(q25(), B.Q.one()), {==}))
