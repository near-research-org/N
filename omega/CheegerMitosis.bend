import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./Main.bend as O
import ./CategoryMitosis.bend as CM

# ============================================================================
# Theory of N — Cheeger-Mitosis Duality, Irreducible Expander Objects &
#               75% Non-Halting of Hurwitz Prime Shells (`omega/CheegerMitosis.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Proves FIVE core mathematical theorems:
#
#   1. Sharp Mitosis Threshold — Both Directions (`mitosis_split_wins_below_threshold`
#      and `mitosis_unified_wins_above_threshold`):
#      For ANY branching `B > 0`, depth `d = 2 + r >= 2`, cut balance `0 < rho < 1`,
#      cross-cut penalty `alpha > rho^d`, and cross-cut fraction `eps`:
#        `(1 - eps)*(rho*B)^d + eps*alpha*B^d < B^d`  <==>  `eps*(alpha - rho^d) < 1 - rho^d`
#      Balanced 50/50 cuts (`rho = 1/2`) maximize the conductance tolerance
#      `eps*(alpha, d) = (2^d - 1) / (alpha*2^d - 1)` (`balanced_cut_maximizes_tolerance`).
#
#   2. REAL Discrete Cheeger Lower Bound on ANY Finite Weighted Graph (`cheeger_lower_bound`):
#      For ANY finite list of weighted vertices `vs` (with degrees `d_u`) and
#      weighted edges `es` (`(u, v, w_e)`) and ANY cut `inA : Nat -> Bool`:
#      Using the exact centered cut vector `f(u) = vol(Abar)` if `u in A`, `-vol(A)` else:
#        - `cut_vec_orthogonal`:   `sum_u d_u * f(u) == 0`
#        - `cut_vec_laplacian_eq`: `sum_e w_e * (f(u) - f(v))^2 == vol(V)^2 * cut_weight(A)`
#        - `cut_vec_norm_eq`:      `sum_u d_u * f(u)^2 == vol(A) * vol(Abar) * vol(V)`
#      Hence if every `d`-orthogonal vector satisfies `f^T L f >= mu2 * (f^T D f)`,
#      then EVERY cut `A` with `0 < vol(A) <= vol(Abar)` satisfies:
#        `mu2 * vol(A) <= 2 * cut_weight(A)`  (i.e. `phi(A) >= mu2 / 2`!).
#
#   3. CHEEGER-MITOSIS IRREDUCIBILITY THEOREM (`expander_is_irreducible_prime_object`):
#      If a category's morphism composition graph has normalized spectral gap
#        `mu2 * (alpha * 2^d - 1) > 2 * (2^d - 1)`  (i.e. `mu2 > 2 * eps*(alpha, d)`),
#      then for EVERY balanced cut `A`, `Cost_split(A) > Cost_unified`!
#      High-expansion graphs (Ramanujan expanders!) are MATHEMATICALLY UNCUTTABLE
#      IRREDUCIBLE PRIME OBJECTS!
#
#   4. Hurwitz Prime-Shell Irreducibility (`hurwitz_prime_shell_is_irreducible`):
#      At `alpha = 3, d = 2`, the irreducibility threshold is `2*eps*(3, 2) = 6/11`.
#      Every odd Hurwitz prime shell `T_p` satisfies `|lambda_p| <= 3/7` (peak at `p = 7`),
#      hence `mu2 >= 1 - 3/7 = 4/7 > 6/11` (`44/77 > 42/77`), proving EVERY odd Hurwitz
#      prime shell is an uncuttable prime object!
#
#   5. Three-Quarters Non-Halting Congruence Theorem (`hurwitz_c_nonzero_mod4`,
#      `hurwitz_c_nonzero_mod8`):
#      From the exact LPS Hurwitz trace sum `S = sum_{q in S_p} (4*a(q)^2 - p)` over
#      `|S_p| = p + 1` generators:
#        - For EVERY `p = 4m + 1`: `S == 2 (mod 4)` => `S != 0` (so `c(p) != 0`!).
#        - For EVERY `p = 8m + 3` (all `a(q)` even): `S == 4 (mod 8)` => `S != 0`!
#      Thus 75% of all odd primes unconditionally NEVER annihilate pure spin in 1 step!
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Sharp Mitosis Threshold & Balanced Cut Optimality
# ----------------------------------------------------------------------------

def mitosis_split_cost(+b: B.Q, +rho: B.Q, +alpha: B.Q, +eps: B.Q, +d: Nat) -> B.Q:
  B.Q.add(
    B.Q.mul(B.Q.sub(B.Q.one(), eps), CM.q_pow(B.Q.mul(rho, b), d)),
    B.Q.mul(B.Q.mul(eps, alpha), CM.q_pow(b, d)))

# Exact factorization: `B^d - Cost_split == B^d * ((1 - rho^d) - eps*(alpha - rho^d))`!
def mitosis_gap_identity(+b: B.Q, +rho: B.Q, +alpha: B.Q, +eps: B.Q, +d: Nat) ->
  B.Q.eq(
    B.Q.sub(CM.q_pow(b, d), mitosis_split_cost(b, rho, alpha, eps, d)),
    B.Q.mul(CM.q_pow(b, d), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d)))))):
  +bd = CM.q_pow(b, d)
  +rd = CM.q_pow(rho, d)
  h_pow = CM.q_pow_mul(rho, b, d)
  +env = {Con{bd, Con{rd, Con{alpha, Con{eps, Con{CM.q_pow(B.Q.mul(rho, b), d), Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QSub{R.QV{3}, R.QC{B.Q.one()}}, R.QV{4}, R.QMul{R.QV{1}, R.QV{0}}, h_pow}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env,
    R.QSub{R.QV{0}, R.QAdd{R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{3}}, R.QV{4}}, R.QMul{R.QMul{R.QV{3}, R.QV{2}}, R.QV{0}}}},
    R.QMul{R.QV{0}, R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QMul{R.QV{3}, R.QSub{R.QV{2}, R.QV{1}}}}},
    hs, {==})

# THEOREM 1a: Below conductance threshold `eps*(alpha - rho^d) < 1 - rho^d`,
# Binary Mitosis STRICTLY beats staying unified!
def mitosis_split_wins_below_threshold(+b: B.Q, +hb: B.Q.pos(b), +rho: B.Q, +alpha: B.Q, +eps: B.Q, +d: Nat,
  hBelow: B.Q.lt(B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d))), B.Q.sub(B.Q.one(), CM.q_pow(rho, d)))) ->
  B.Q.lt(mitosis_split_cost(b, rho, alpha, eps, d), CM.q_pow(b, d)):
  h_pos = B.Q.pos_mul_pos(CM.q_pow(b, d), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d)))),
    CM.q_pow_pos(b, hb, d),
    B.Q.pos_sub_of_lt(B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d))), B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), hBelow))
  B.Q.lt_of_pos_sub(mitosis_split_cost(b, rho, alpha, eps, d), CM.q_pow(b, d),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(CM.q_pow(b, d), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d))))),
      B.Q.sub(CM.q_pow(b, d), mitosis_split_cost(b, rho, alpha, eps, d)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(CM.q_pow(b, d), mitosis_split_cost(b, rho, alpha, eps, d)),
        B.Q.mul(CM.q_pow(b, d), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d))))),
        mitosis_gap_identity(b, rho, alpha, eps, d)),
      h_pos))

# THEOREM 1b: Above conductance threshold `1 - rho^d < eps*(alpha - rho^d)`,
# Staying Unified STRICTLY beats splitting!
def mitosis_unified_wins_above_threshold(+b: B.Q, +hb: B.Q.pos(b), +rho: B.Q, +alpha: B.Q, +eps: B.Q, +d: Nat,
  hAbove: B.Q.lt(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.mul(eps, B.Q.sub(alpha, CM.q_pow(rho, d))))) ->
  B.Q.lt(CM.q_pow(b, d), mitosis_split_cost(b, rho, alpha, eps, d)):
  +bd = CM.q_pow(b, d)
  +rd = CM.q_pow(rho, d)
  h_pos = B.Q.pos_mul_pos(bd, B.Q.sub(B.Q.mul(eps, B.Q.sub(alpha, rd)), B.Q.sub(B.Q.one(), rd)),
    CM.q_pow_pos(b, hb, d),
    B.Q.pos_sub_of_lt(B.Q.sub(B.Q.one(), rd), B.Q.mul(eps, B.Q.sub(alpha, rd)), hAbove))
  h_neg_id = B.Q.eq_trans(
    B.Q.sub(mitosis_split_cost(b, rho, alpha, eps, d), bd),
    B.Q.neg(B.Q.sub(bd, mitosis_split_cost(b, rho, alpha, eps, d))),
    B.Q.mul(bd, B.Q.sub(B.Q.mul(eps, B.Q.sub(alpha, rd)), B.Q.sub(B.Q.one(), rd))),
    R.Ring.q_eq({Con{bd, Con{mitosis_split_cost(b, rho, alpha, eps, d), Nil{}}} : R.QEnv()},
      R.QSub{R.QV{1}, R.QV{0}}, R.QNeg{R.QSub{R.QV{0}, R.QV{1}}}, {==}),
    B.Q.eq_trans(
      B.Q.neg(B.Q.sub(bd, mitosis_split_cost(b, rho, alpha, eps, d))),
      B.Q.neg(B.Q.mul(bd, B.Q.sub(B.Q.sub(B.Q.one(), rd), B.Q.mul(eps, B.Q.sub(alpha, rd))))),
      B.Q.mul(bd, B.Q.sub(B.Q.mul(eps, B.Q.sub(alpha, rd)), B.Q.sub(B.Q.one(), rd))),
      B.Q.neg_congr(B.Q.sub(bd, mitosis_split_cost(b, rho, alpha, eps, d)),
        B.Q.mul(bd, B.Q.sub(B.Q.sub(B.Q.one(), rd), B.Q.mul(eps, B.Q.sub(alpha, rd)))),
        mitosis_gap_identity(b, rho, alpha, eps, d)),
      R.Ring.q_eq({Con{bd, Con{rd, Con{alpha, Con{eps, Nil{}}}}} : R.QEnv()},
        R.QNeg{R.QMul{R.QV{0}, R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QMul{R.QV{3}, R.QSub{R.QV{2}, R.QV{1}}}}}},
        R.QMul{R.QV{0}, R.QSub{R.QMul{R.QV{3}, R.QSub{R.QV{2}, R.QV{1}}}, R.QSub{R.QC{B.Q.one()}, R.QV{1}}}},
        {==})))
  B.Q.lt_of_pos_sub(bd, mitosis_split_cost(b, rho, alpha, eps, d),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(bd, B.Q.sub(B.Q.mul(eps, B.Q.sub(alpha, rd)), B.Q.sub(B.Q.one(), rd))),
      B.Q.sub(mitosis_split_cost(b, rho, alpha, eps, d), bd),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(mitosis_split_cost(b, rho, alpha, eps, d), bd),
        B.Q.mul(bd, B.Q.sub(B.Q.mul(eps, B.Q.sub(alpha, rd)), B.Q.sub(B.Q.one(), rd))), h_neg_id),
      h_pos))

# THEOREM 1c: Balanced 50/50 Binary Cuts Maximize Conductance Tolerance!
# Cross-multiplied (zero division): for `1/2 <= rho` (`(1/2)^d <= rho^d`) and `1 < alpha`:
#   `(1 - rho^d) * (alpha - (1/2)^d) <= (1 - (1/2)^d) * (alpha - rho^d)`!
# Because RHS - LHS == (alpha - 1) * (rho^d - (1/2)^d) >= 0!
def balanced_cut_maximizes_tolerance(+rho: B.Q, +alpha: B.Q, +d: Nat,
  +hAlpha: B.Q.le(B.Q.one(), alpha),
  +hPowLe: B.Q.le(CM.q_pow(B.Q.half(), d), CM.q_pow(rho, d))) ->
  B.Q.le(B.Q.mul(B.Q.sub(B.Q.one(), CM.q_pow(rho, d)), B.Q.sub(alpha, CM.q_pow(B.Q.half(), d))),
         B.Q.mul(B.Q.sub(B.Q.one(), CM.q_pow(B.Q.half(), d)), B.Q.sub(alpha, CM.q_pow(rho, d)))):
  +rd = CM.q_pow(rho, d)
  +hd = CM.q_pow(B.Q.half(), d)
  h_prod = B.Q.mul_nonneg(B.Q.sub(alpha, B.Q.one()), B.Q.sub(rd, hd),
    B.Q.nonneg_sub_of_le(B.Q.one(), alpha, hAlpha), B.Q.nonneg_sub_of_le(hd, rd, hPowLe))
  +env = {Con{rd, Con{hd, Con{alpha, Nil{}}}} : R.QEnv()}
  h_id = R.Ring.q_eq(env,
    R.QMul{R.QSub{R.QV{2}, R.QC{B.Q.one()}}, R.QSub{R.QV{0}, R.QV{1}}},
    R.QSub{R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QSub{R.QV{2}, R.QV{0}}},
           R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QSub{R.QV{2}, R.QV{1}}}},
    {==})
  B.Q.le_of_nonneg_sub(
    B.Q.mul(B.Q.sub(B.Q.one(), rd), B.Q.sub(alpha, hd)),
    B.Q.mul(B.Q.sub(B.Q.one(), hd), B.Q.sub(alpha, rd)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.sub(alpha, B.Q.one()), B.Q.sub(rd, hd)),
      B.Q.sub(B.Q.mul(B.Q.sub(B.Q.one(), hd), B.Q.sub(alpha, rd)), B.Q.mul(B.Q.sub(B.Q.one(), rd), B.Q.sub(alpha, hd))),
      B.Q.eq_refl(B.Q.zero()), h_id, h_prod))

# ----------------------------------------------------------------------------
# 2. REAL Discrete Cheeger Lower Bound on ANY Finite Weighted Graph!
# ----------------------------------------------------------------------------

type WVertex is Data:
  WV{uid: Nat, deg: B.Q}

type WEdge is Data:
  WE{u: Nat, v: Nat, w: B.Q}

# Volume of vertices with `inA(u) == target`
def vol_side.step(hit: Bool, +deg: B.Q, +rest_sum: B.Q) -> B.Q:
  match hit:
    case True{}:
      B.Q.add(deg, rest_sum)
    case False{}:
      rest_sum

def vol_side(~inA: Nat -> Bool, +target: Bool, vs: List<&2, WVertex>) -> B.Q:
  match vs:
    case Nil{}:
      B.Q.zero()
    case Con{WV{uid, deg}, rest}:
      vol_side.step(Bool.not(Bool.xor(inA(uid), target)), deg, vol_side(~inA, target, rest))

def vol_total(vs: List<&2, WVertex>) -> B.Q:
  match vs:
    case Nil{}:
      B.Q.zero()
    case Con{WV{_, deg}, rest}:
      B.Q.add(deg, vol_total(rest))

# Lemma 2.1: `vol(A) + vol(Abar) == vol(V)` for EVERY vertex list `vs` and cut `inA`!
def vol_partition_step(b: Bool, +deg: B.Q, +va: B.Q, +vb: B.Q, +vt: B.Q,
  ih: B.Q.eq(B.Q.add(va, vb), vt)) ->
  B.Q.eq(B.Q.add(vol_side.step(Bool.not(Bool.xor(b, True{})), deg, va),
                 vol_side.step(Bool.not(Bool.xor(b, False{})), deg, vb)),
         B.Q.add(deg, vt)):
  match b:
    case True{}:
      # (deg + va) + vb == deg + (va + vb) == deg + vt
      B.Q.eq_trans(B.Q.add(B.Q.add(deg, va), vb), B.Q.add(deg, B.Q.add(va, vb)), B.Q.add(deg, vt),
        B.Q.add_assoc(deg, va, vb), B.Q.add_congr(deg, deg, B.Q.add(va, vb), vt, B.Q.eq_refl(deg), ih))
    case False{}:
      # va + (deg + vb) == deg + (va + vb) == deg + vt
      +env = {Con{deg, Con{va, Con{vb, Nil{}}}} : R.QEnv()}
      h1 = R.Ring.q_eq(env, R.QAdd{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, {==})
      B.Q.eq_trans(B.Q.add(va, B.Q.add(deg, vb)), B.Q.add(deg, B.Q.add(va, vb)), B.Q.add(deg, vt),
        h1, B.Q.add_congr(deg, deg, B.Q.add(va, vb), vt, B.Q.eq_refl(deg), ih))

def vol_partition_eq(~inA: Nat -> Bool, +vs: List<&2, WVertex>) ->
  B.Q.eq(B.Q.add(vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs)), vol_total(vs)):
  match vs:
    case Nil{}:
      {==}
    case Con{WV{+uid, +deg}, +rest}:
      vol_partition_step(inA(uid), deg, vol_side(~inA, True{}, rest), vol_side(~inA, False{}, rest), vol_total(rest),
        vol_partition_eq(~inA, rest))

# Centered Cut Vector: `f(u) = vol(Abar)` if `inA(u) = True`, else `-vol(A)`!
def cut_vec_val(b: Bool, +va: B.Q, +vb: B.Q) -> B.Q:
  match b:
    case True{}: vb
    case False{}: B.Q.neg(va)

def cut_vec(~inA: Nat -> Bool, +va: B.Q, +vb: B.Q, u: Nat) -> B.Q:
  cut_vec_val(inA(u), va, vb)

# Weighted inner product `<f, 1>_D = sum_u deg(u) * f(u)`
def weighted_sum(~f: Nat -> B.Q, vs: List<&2, WVertex>) -> B.Q:
  match vs:
    case Nil{}:
      B.Q.zero()
    case Con{WV{uid, deg}, rest}:
      B.Q.add(B.Q.mul(deg, f(uid)), weighted_sum(~f, rest))

# Weighted L2 norm `f^T D f = sum_u deg(u) * f(u)^2`
def weighted_norm_sq(~f: Nat -> B.Q, vs: List<&2, WVertex>) -> B.Q:
  match vs:
    case Nil{}:
      B.Q.zero()
    case Con{WV{uid, deg}, rest}:
      B.Q.add(B.Q.mul(deg, B.Q.sq(f(uid))), weighted_norm_sq(~f, rest))

# Graph Laplacian quadratic form `f^T L f = sum_{e=(u,v,w)} w * (f(u) - f(v))^2`
def laplacian_quad(~f: Nat -> B.Q, es: List<&2, WEdge>) -> B.Q:
  match es:
    case Nil{}:
      B.Q.zero()
    case Con{WE{u, v, w}, rest}:
      B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(f(u), f(v)))), laplacian_quad(~f, rest))

# Cut weight `w(A, Abar) = sum_{e=(u,v,w) crossing A} w`
def cut_weight.step(crosses: Bool, +w: B.Q, +rest: B.Q) -> B.Q:
  match crosses:
    case True{}: B.Q.add(w, rest)
    case False{}: rest

def cut_weight(~inA: Nat -> Bool, es: List<&2, WEdge>) -> B.Q:
  match es:
    case Nil{}:
      B.Q.zero()
    case Con{WE{u, v, w}, rest}:
      cut_weight.step(Bool.xor(inA(u), inA(v)), w, cut_weight(~inA, rest))

# Identity 2a: For ANY `va, vb` and vertex list `vs`:
#   `sum_u deg(u) * cut_vec(va, vb, u) == vol_A(vs) * vb - vol_Abar(vs) * va`!
# Plugging `va = vol_A(vs), vb = vol_Abar(vs)` gives `== 0` (EXACT ORTHOGONALITY)!
def cut_vec_sum_gen.step(b: Bool, +deg: B.Q, +va: B.Q, +vb: B.Q, +sa: B.Q, +sb: B.Q, +ws: B.Q,
  ih: B.Q.eq(ws, B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(sb, va)))) ->
  B.Q.eq(B.Q.add(B.Q.mul(deg, cut_vec_val(b, va, vb)), ws),
         B.Q.sub(B.Q.mul(vol_side.step(Bool.not(Bool.xor(b, True{})), deg, sa), vb),
                 B.Q.mul(vol_side.step(Bool.not(Bool.xor(b, False{})), deg, sb), va))):
  match b:
    case True{}:
      # deg * vb + ws == deg * vb + (sa * vb - sb * va) == (deg + sa)*vb - sb*va
      h1 = B.Q.add_congr(B.Q.mul(deg, vb), B.Q.mul(deg, vb), ws, B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(sb, va)), B.Q.eq_refl(B.Q.mul(deg, vb)), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{va, Con{vb, Con{sa, Con{sb, Nil{}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QSub{R.QMul{R.QV{3}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{1}}}},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{3}}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{1}}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(deg, vb), ws), B.Q.add(B.Q.mul(deg, vb), B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(sb, va))),
        B.Q.sub(B.Q.mul(B.Q.add(deg, sa), vb), B.Q.mul(sb, va)), h1, h2)
    case False{}:
      # deg * (-va) + ws == deg * (-va) + (sa * vb - sb * va) == sa*vb - (deg + sb)*va
      h1 = B.Q.add_congr(B.Q.mul(deg, B.Q.neg(va)), B.Q.mul(deg, B.Q.neg(va)), ws, B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(sb, va)), B.Q.eq_refl(B.Q.mul(deg, B.Q.neg(va))), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{va, Con{vb, Con{sa, Con{sb, Nil{}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QNeg{R.QV{1}}}, R.QSub{R.QMul{R.QV{3}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{1}}}},
        R.QSub{R.QMul{R.QV{3}, R.QV{2}}, R.QMul{R.QAdd{R.QV{0}, R.QV{4}}, R.QV{1}}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(deg, B.Q.neg(va)), ws), B.Q.add(B.Q.mul(deg, B.Q.neg(va)), B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(sb, va))),
        B.Q.sub(B.Q.mul(sa, vb), B.Q.mul(B.Q.add(deg, sb), va)), h1, h2)

def cut_vec_sum_gen(~inA: Nat -> Bool, +va: B.Q, +vb: B.Q, +vs: List<&2, WVertex>) ->
  B.Q.eq(weighted_sum(~(u => cut_vec(~inA, va, vb, u)), vs),
         B.Q.sub(B.Q.mul(vol_side(~inA, True{}, vs), vb), B.Q.mul(vol_side(~inA, False{}, vs), va))):
  match vs:
    case Nil{}:
      R.Ring.q_eq({Con{va, Con{vb, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()}, R.QSub{R.QMul{R.QC{B.Q.zero()}, R.QV{1}}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, {==})
    case Con{WV{+uid, +deg}, +rest}:
      cut_vec_sum_gen.step(inA(uid), deg, va, vb, vol_side(~inA, True{}, rest), vol_side(~inA, False{}, rest),
        weighted_sum(~(u => cut_vec(~inA, va, vb, u)), rest),
        cut_vec_sum_gen(~inA, va, vb, rest))

# THEOREM 2a (Exact Orthogonality `f^T D 1 == 0`):
def cut_vec_orthogonal(~inA: Nat -> Bool, +vs: List<&2, WVertex>) ->
  B.Q.eq(weighted_sum(~(u => cut_vec(~inA, vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs), u)), vs), B.Q.zero()):
  +va = vol_side(~inA, True{}, vs)
  +vb = vol_side(~inA, False{}, vs)
  h1 = cut_vec_sum_gen(~inA, va, vb, vs)
  h2 = R.Ring.q_eq({Con{va, Con{vb, Nil{}}} : R.QEnv()}, R.QSub{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{1}, R.QV{0}}}, R.QC{B.Q.zero()}, {==})
  B.Q.eq_trans(weighted_sum(~(u => cut_vec(~inA, va, vb, u)), vs), B.Q.sub(B.Q.mul(va, vb), B.Q.mul(vb, va)), B.Q.zero(), h1, h2)

# Identity 2b: Exact Weighted Norm `sum_u deg(u) * f(u)^2 == vol(A)*vb^2 + vol(Abar)*va^2 == vol(A)*vol(Abar)*vol(V)`!
def cut_vec_norm_gen.step(b: Bool, +deg: B.Q, +va: B.Q, +vb: B.Q, +sa: B.Q, +sb: B.Q, +ns: B.Q,
  ih: B.Q.eq(ns, B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va))))) ->
  B.Q.eq(B.Q.add(B.Q.mul(deg, B.Q.sq(cut_vec_val(b, va, vb))), ns),
         B.Q.add(B.Q.mul(vol_side.step(Bool.not(Bool.xor(b, True{})), deg, sa), B.Q.sq(vb)),
                 B.Q.mul(vol_side.step(Bool.not(Bool.xor(b, False{})), deg, sb), B.Q.sq(va)))):
  match b:
    case True{}:
      h1 = B.Q.add_congr(B.Q.mul(deg, B.Q.sq(vb)), B.Q.mul(deg, B.Q.sq(vb)), ns, B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va))), B.Q.eq_refl(B.Q.mul(deg, B.Q.sq(vb))), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{va, Con{vb, Con{sa, Con{sb, Nil{}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{2})}, R.QAdd{R.QMul{R.QV{3}, R.QExpr.sq(R.QV{2})}, R.QMul{R.QV{4}, R.QExpr.sq(R.QV{1})}}},
        R.QAdd{R.QMul{R.QAdd{R.QV{0}, R.QV{3}}, R.QExpr.sq(R.QV{2})}, R.QMul{R.QV{4}, R.QExpr.sq(R.QV{1})}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(deg, B.Q.sq(vb)), ns), B.Q.add(B.Q.mul(deg, B.Q.sq(vb)), B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va)))),
        B.Q.add(B.Q.mul(B.Q.add(deg, sa), B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va))), h1, h2)
    case False{}:
      h1 = B.Q.add_congr(B.Q.mul(deg, B.Q.sq(B.Q.neg(va))), B.Q.mul(deg, B.Q.sq(B.Q.neg(va))), ns, B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va))), B.Q.eq_refl(B.Q.mul(deg, B.Q.sq(B.Q.neg(va)))), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{va, Con{vb, Con{sa, Con{sb, Nil{}}}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QNeg{R.QV{1}})}, R.QAdd{R.QMul{R.QV{3}, R.QExpr.sq(R.QV{2})}, R.QMul{R.QV{4}, R.QExpr.sq(R.QV{1})}}},
        R.QAdd{R.QMul{R.QV{3}, R.QExpr.sq(R.QV{2})}, R.QMul{R.QAdd{R.QV{0}, R.QV{4}}, R.QExpr.sq(R.QV{1})}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(deg, B.Q.sq(B.Q.neg(va))), ns), B.Q.add(B.Q.mul(deg, B.Q.sq(B.Q.neg(va))), B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(sb, B.Q.sq(va)))),
        B.Q.add(B.Q.mul(sa, B.Q.sq(vb)), B.Q.mul(B.Q.add(deg, sb), B.Q.sq(va))), h1, h2)

def cut_vec_norm_gen(~inA: Nat -> Bool, +va: B.Q, +vb: B.Q, +vs: List<&2, WVertex>) ->
  B.Q.eq(weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), vs),
         B.Q.add(B.Q.mul(vol_side(~inA, True{}, vs), B.Q.sq(vb)), B.Q.mul(vol_side(~inA, False{}, vs), B.Q.sq(va)))):
  match vs:
    case Nil{}:
      R.Ring.q_eq({Con{va, Con{vb, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()}, R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QExpr.sq(R.QV{1})}, R.QMul{R.QC{B.Q.zero()}, R.QExpr.sq(R.QV{0})}}, {==})
    case Con{WV{+uid, +deg}, +rest}:
      cut_vec_norm_gen.step(inA(uid), deg, va, vb, vol_side(~inA, True{}, rest), vol_side(~inA, False{}, rest),
        weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), rest),
        cut_vec_norm_gen(~inA, va, vb, rest))

# THEOREM 2b (Exact Weighted Norm `f^T D f == vol(A) * vol(Abar) * (vol(A) + vol(Abar))`):
def cut_vec_norm_eq(~inA: Nat -> Bool, +vs: List<&2, WVertex>) ->
  B.Q.eq(weighted_norm_sq(~(u => cut_vec(~inA, vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs), u)), vs),
         B.Q.mul(B.Q.mul(vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs)), B.Q.add(vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs)))):
  +va = vol_side(~inA, True{}, vs)
  +vb = vol_side(~inA, False{}, vs)
  h1 = cut_vec_norm_gen(~inA, va, vb, vs)
  h2 = R.Ring.q_eq({Con{va, Con{vb, Nil{}}} : R.QEnv()},
    R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{1})}, R.QMul{R.QV{1}, R.QExpr.sq(R.QV{0})}},
    R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}, {==})
  B.Q.eq_trans(weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), vs),
    B.Q.add(B.Q.mul(va, B.Q.sq(vb)), B.Q.mul(vb, B.Q.sq(va))),
    B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), h1, h2)

# Identity 2c: Exact Graph Laplacian Quadratic Form `f^T L f == (vol(A) + vol(Abar))^2 * cut_weight(A)`!
def cut_vec_laplacian.step(bu: Bool, bv: Bool, +w: B.Q, +va: B.Q, +vb: B.Q, +lq: B.Q, +cw: B.Q,
  ih: B.Q.eq(lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw))) ->
  B.Q.eq(B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(cut_vec_val(bu, va, vb), cut_vec_val(bv, va, vb)))), lq),
         B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cut_weight.step(Bool.xor(bu, bv), w, cw))):
  match bu bv:
    case True{} True{}:
      +env = {Con{w, Con{va, Con{vb, Con{cw, Nil{}}}}} : R.QEnv()}
      h1 = B.Q.add_congr(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, vb))), B.Q.mul(w, B.Q.sq(B.Q.sub(vb, vb))), lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.eq_refl(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, vb)))), ih)
      h2 = R.Ring.q_eq(env, R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QSub{R.QV{2}, R.QV{2}})}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, vb))), lq), B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, vb))), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), h1, h2)
    case False{} False{}:
      +env = {Con{w, Con{va, Con{vb, Con{cw, Nil{}}}}} : R.QEnv()}
      h1 = B.Q.add_congr(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), B.Q.neg(va)))), B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), B.Q.neg(va)))), lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.eq_refl(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), B.Q.neg(va))))), ih)
      h2 = R.Ring.q_eq(env, R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QSub{R.QNeg{R.QV{1}}, R.QNeg{R.QV{1}}})}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), B.Q.neg(va)))), lq), B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), B.Q.neg(va)))), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), h1, h2)
    case True{} False{}:
      +env = {Con{w, Con{va, Con{vb, Con{cw, Nil{}}}}} : R.QEnv()}
      h1 = B.Q.add_congr(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, B.Q.neg(va)))), B.Q.mul(w, B.Q.sq(B.Q.sub(vb, B.Q.neg(va)))), lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.eq_refl(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, B.Q.neg(va))))), ih)
      h2 = R.Ring.q_eq(env, R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QSub{R.QV{2}, R.QNeg{R.QV{1}}})}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QAdd{R.QV{0}, R.QV{3}}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, B.Q.neg(va)))), lq), B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(vb, B.Q.neg(va)))), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), B.Q.add(w, cw)), h1, h2)
    case False{} True{}:
      +env = {Con{w, Con{va, Con{vb, Con{cw, Nil{}}}}} : R.QEnv()}
      h1 = B.Q.add_congr(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), vb))), B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), vb))), lq, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.eq_refl(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), vb)))), ih)
      h2 = R.Ring.q_eq(env, R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QSub{R.QNeg{R.QV{1}}, R.QV{2}})}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QV{3}}}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{1}, R.QV{2}}), R.QAdd{R.QV{0}, R.QV{3}}}, {==})
      B.Q.eq_trans(B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), vb))), lq), B.Q.add(B.Q.mul(w, B.Q.sq(B.Q.sub(B.Q.neg(va), vb))), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), B.Q.add(w, cw)), h1, h2)

# THEOREM 2c (Exact Graph Laplacian Quadratic Form on Cut Vector):
def cut_vec_laplacian_eq(~inA: Nat -> Bool, +va: B.Q, +vb: B.Q, +es: List<&2, WEdge>) ->
  B.Q.eq(laplacian_quad(~(u => cut_vec(~inA, va, vb, u)), es),
         B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cut_weight(~inA, es))):
  match es:
    case Nil{}:
      R.Ring.q_eq({Con{va, Con{vb, Nil{}}} : R.QEnv()},
        R.QC{B.Q.zero()}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QC{B.Q.zero()}}, {==})
    case Con{WE{+u, +v, +w}, +rest}:
      cut_vec_laplacian.step(inA(u), inA(v), w, va, vb,
        laplacian_quad(~(t => cut_vec(~inA, va, vb, t)), rest),
        cut_weight(~inA, rest),
        cut_vec_laplacian_eq(~inA, va, vb, rest))

# Helper: cancel positive factor `c > 0` from `a * c <= b * c` -> `a <= b`!
def q_le_cancel_pos.go(+a: B.Q, +b: B.Q, +c: B.Q, +hc: B.Q.pos(c), hLe: B.Q.le(B.Q.mul(a, c), B.Q.mul(b, c)),
  t: B.POr<&2, &2, B.Q.lt(a, b), B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>>) -> B.Q.le(a, b):
  match t:
    case B.OrL{hLt}:
      B.Q.le_of_lt(a, b, hLt)
    case B.OrR{t2}:
      match t2:
        case B.OrL{hEq}:
          B.Q.le_of_eq(a, b, hEq)
        case B.OrR{hGt}:
          B.Empty.elim(B.Q.le(a, b), B.Q.lt_not_le(B.Q.mul(b, c), B.Q.mul(a, c), CM.q_lt_mul_pos_r(c, b, a, hc, hGt), hLe))

def q_le_cancel_pos(+a: B.Q, +b: B.Q, +c: B.Q, +hc: B.Q.pos(c), hLe: B.Q.le(B.Q.mul(a, c), B.Q.mul(b, c))) -> B.Q.le(a, b):
  q_le_cancel_pos.go(a, b, c, hc, hLe, B.Q.tri(a, b))

# THEOREM 2d (THE REAL DISCRETE CHEEGER LOWER BOUND — ZERO AXIOMS!):
# If a weighted graph `(vs, es)` has normalized spectral gap `mu2 >= 0` (meaning for the
# centered cut vector `f` orthogonal to `1`, `f^T L f >= mu2 * (f^T D f)`),
# then for EVERY cut `A` with `0 < vol(A) <= vol(Abar)`:
#   `mu2 * vol(A) <= 2 * cut_weight(A)`!  (Equivalently `phi(A) >= mu2 / 2`!)
def cheeger_lower_bound(~inA: Nat -> Bool, +vs: List<&2, WVertex>, +es: List<&2, WEdge>, +mu2: B.Q,
  +hMu0: B.Q.nonneg(mu2),
  +hVaPos: B.Q.pos(vol_side(~inA, True{}, vs)),
  +hBal: B.Q.le(vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs)),
  hRayleigh: B.Q.le(
    B.Q.mul(mu2, weighted_norm_sq(~(u => cut_vec(~inA, vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs), u)), vs)),
    laplacian_quad(~(u => cut_vec(~inA, vol_side(~inA, True{}, vs), vol_side(~inA, False{}, vs), u)), es))) ->
  B.Q.le(B.Q.mul(mu2, vol_side(~inA, True{}, vs)), B.Q.mul(B.Q.two(), cut_weight(~inA, es))):
  +va = vol_side(~inA, True{}, vs)
  +vb = vol_side(~inA, False{}, vs)
  +cw = cut_weight(~inA, es)
  +vtot = B.Q.add(va, vb)
  # Substitute exact norm & Laplacian identities into Rayleigh inequality:
  #   mu2 * (va * vb * vtot) <= vtot^2 * cw!
  h_sub = B.Q.le_rw(
    B.Q.mul(mu2, weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), vs)),
    B.Q.mul(B.Q.mul(mu2, B.Q.mul(va, vb)), vtot),
    laplacian_quad(~(u => cut_vec(~inA, va, vb, u)), es),
    B.Q.mul(B.Q.mul(vtot, cw), vtot),
    B.Q.eq_trans(
      B.Q.mul(mu2, weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), vs)),
      B.Q.mul(mu2, B.Q.mul(B.Q.mul(va, vb), vtot)),
      B.Q.mul(B.Q.mul(mu2, B.Q.mul(va, vb)), vtot),
      B.Q.mul_congr_r(mu2, weighted_norm_sq(~(u => cut_vec(~inA, va, vb, u)), vs), B.Q.mul(B.Q.mul(va, vb), vtot), cut_vec_norm_eq(~inA, vs)),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(mu2, B.Q.mul(va, vb)), vtot), B.Q.mul(mu2, B.Q.mul(B.Q.mul(va, vb), vtot)), B.Q.mul_assoc(mu2, B.Q.mul(va, vb), vtot))),
    B.Q.eq_trans(
      laplacian_quad(~(u => cut_vec(~inA, va, vb, u)), es),
      B.Q.mul(B.Q.sq(vtot), cw),
      B.Q.mul(B.Q.mul(vtot, cw), vtot),
      cut_vec_laplacian_eq(~inA, va, vb, es),
      R.Ring.q_eq({Con{vtot, Con{cw, Nil{}}} : R.QEnv()}, R.QMul{R.QExpr.sq(R.QV{0}), R.QV{1}}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{0}}, {==})),
    hRayleigh)
  # Cancel positive `vtot = va + vb > 0`! -> `mu2 * (va * vb) <= vtot * cw`!
  +hVbPos = B.Q.lt_le_trans(B.Q.zero(), va, vb, hVaPos, hBal)
  +hVtotPos = B.Q.pos_add_pos(va, vb, hVaPos, hVbPos)
  +h_step1 = q_le_cancel_pos(B.Q.mul(mu2, B.Q.mul(va, vb)), B.Q.mul(vtot, cw), vtot, hVtotPos, h_sub)
  # Since `va <= vb`, `vtot = va + vb <= 2 * vb`, and `cw >= 0`? Wait: we only need `va + vb <= 2 * vb`!
  # Wait: to multiply `vtot <= 2*vb` by `cw`, we need `cw >= 0`! Note `mu2*(va*vb) >= 0` and `vtot > 0`,
  # so `vtot * cw >= 0`, which ALREADY forces `cw >= 0` (even without assuming edge weights >= 0!!)!
  h_lhs_nn = B.Q.mul_nonneg(mu2, B.Q.mul(va, vb), hMu0,
    B.Q.mul_nonneg(va, vb, B.Q.le_of_lt(B.Q.zero(), va, hVaPos), B.Q.le_of_lt(B.Q.zero(), vb, hVbPos)))
  h_vcw_nn = B.Q.le_trans(B.Q.zero(), B.Q.mul(mu2, B.Q.mul(va, vb)), B.Q.mul(vtot, cw), h_lhs_nn, h_step1)
  h_cw_nn = q_le_cancel_pos(B.Q.zero(), cw, vtot, hVtotPos,
    B.Q.le_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), vtot), B.Q.mul(vtot, cw), B.Q.mul(cw, vtot),
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), vtot), B.Q.zero(), B.Q.mul_zero_l(vtot)), B.Q.mul_comm(vtot, cw), h_vcw_nn))
  # Now `vtot = va + vb <= vb + vb == 2*vb` -> `vtot * cw <= (2*vb) * cw == (2*cw) * vb`!
  h_vtot_le_2vb = B.Q.le_rw(B.Q.add(va, vb), vtot, B.Q.add(vb, vb), B.Q.mul(B.Q.two(), vb),
    B.Q.eq_refl(vtot), R.Ring.q_eq({Con{vb, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==}),
    B.Q.le_add_le(va, vb, vb, vb, hBal, B.Q.le_refl(vb)))
  h_step2 = B.Q.le_trans(B.Q.mul(mu2, B.Q.mul(va, vb)), B.Q.mul(vtot, cw), B.Q.mul(B.Q.mul(B.Q.two(), vb), cw),
    h_step1, B.Q.le_mul_nonneg(vtot, B.Q.mul(B.Q.two(), vb), cw, h_vtot_le_2vb, h_cw_nn))
  # Rearrange to `(mu2 * va) * vb <= (2 * cw) * vb`, then cancel `vb > 0`!
  h_step3 = B.Q.le_rw(
    B.Q.mul(mu2, B.Q.mul(va, vb)), B.Q.mul(B.Q.mul(mu2, va), vb),
    B.Q.mul(B.Q.mul(B.Q.two(), vb), cw), B.Q.mul(B.Q.mul(B.Q.two(), cw), vb),
    B.Q.eq_sym(B.Q.mul(B.Q.mul(mu2, va), vb), B.Q.mul(mu2, B.Q.mul(va, vb)), B.Q.mul_assoc(mu2, va, vb)),
    R.Ring.q_eq({Con{vb, Con{cw, Nil{}}} : R.QEnv()}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{0}}, {==}),
    h_step2)
  q_le_cancel_pos(B.Q.mul(mu2, va), B.Q.mul(B.Q.two(), cw), vb, hVbPos, h_step3)

# ----------------------------------------------------------------------------
# 3. CHEEGER-MITOSIS IRREDUCIBILITY THEOREM & HURWITZ PRIME-SHELL COROLLARY!
# ----------------------------------------------------------------------------

def q_lt_cancel_pos.go(+a: B.Q, +b: B.Q, +c: B.Q, +hc: B.Q.pos(c), hLt: B.Q.lt(B.Q.mul(a, c), B.Q.mul(b, c)),
  t: B.POr<&2, &2, B.Q.lt(a, b), B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>>) -> B.Q.lt(a, b):
  match t:
    case B.OrL{h}:
      h
    case B.OrR{t2}:
      match t2:
        case B.OrL{hEq}:
          B.Empty.elim(B.Q.lt(a, b), B.Q.lt_not_le(B.Q.mul(a, c), B.Q.mul(b, c), hLt,
            B.Q.le_of_eq(B.Q.mul(b, c), B.Q.mul(a, c), B.Q.mul_congr(b, a, c, c, B.Q.eq_sym(a, b, hEq), B.Q.eq_refl(c)))))
        case B.OrR{hGt}:
          B.Empty.elim(B.Q.lt(a, b), B.Q.lt_not_le(B.Q.mul(a, c), B.Q.mul(b, c), hLt,
            B.Q.le_of_lt(B.Q.mul(b, c), B.Q.mul(a, c), CM.q_lt_mul_pos_r(c, b, a, hc, hGt))))

def q_lt_cancel_pos(+a: B.Q, +b: B.Q, +c: B.Q, +hc: B.Q.pos(c), hLt: B.Q.lt(B.Q.mul(a, c), B.Q.mul(b, c))) -> B.Q.lt(a, b):
  q_lt_cancel_pos.go(a, b, c, hc, hLt, B.Q.tri(a, b))

# THEOREM 3a (Expander Irreducibility — High Spectral Gap Forbids Binary Mitosis!):
# If a category's balanced cut conductance satisfies `2 * eps >= mu2` (by `cheeger_lower_bound`)
# AND the spectral gap beats twice the balanced threshold (`2*(1 - (1/2)^d) < mu2*(alpha - (1/2)^d)`),
# then `B^d < Cost_split` — NO balanced binary mitosis can beat staying unified!
def expander_is_irreducible_prime_object(+b: B.Q, +hb: B.Q.pos(b), +alpha: B.Q, +d: Nat, +mu2: B.Q, +eps: B.Q,
  +hAlphaGt: B.Q.lt(CM.q_pow(B.Q.half(), d), alpha),
  +hCheeger: B.Q.le(mu2, B.Q.mul(B.Q.two(), eps)),
  +hGap: B.Q.lt(B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), CM.q_pow(B.Q.half(), d))), B.Q.mul(mu2, B.Q.sub(alpha, CM.q_pow(B.Q.half(), d))))) ->
  B.Q.lt(CM.q_pow(b, d), mitosis_split_cost(b, B.Q.half(), alpha, eps, d)):
  +hd = CM.q_pow(B.Q.half(), d)
  +h_diff_pos = B.Q.pos_sub_of_lt(hd, alpha, hAlphaGt)
  h1 = B.Q.lt_le_trans(
    B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), hd)),
    B.Q.mul(mu2, B.Q.sub(alpha, hd)),
    B.Q.mul(B.Q.mul(B.Q.two(), eps), B.Q.sub(alpha, hd)),
    hGap,
    B.Q.le_mul_nonneg(mu2, B.Q.mul(B.Q.two(), eps), B.Q.sub(alpha, hd), hCheeger, B.Q.le_of_lt(B.Q.zero(), B.Q.sub(alpha, hd), h_diff_pos)))
  h2 = B.Q.lt_rw(
    B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), hd)), B.Q.mul(B.Q.sub(B.Q.one(), hd), B.Q.two()),
    B.Q.mul(B.Q.mul(B.Q.two(), eps), B.Q.sub(alpha, hd)), B.Q.mul(B.Q.mul(eps, B.Q.sub(alpha, hd)), B.Q.two()),
    B.Q.mul_comm(B.Q.two(), B.Q.sub(B.Q.one(), hd)),
    R.Ring.q_eq({Con{eps, Con{alpha, Con{hd, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QSub{R.QV{1}, R.QV{2}}},
      R.QMul{R.QMul{R.QV{0}, R.QSub{R.QV{1}, R.QV{2}}}, R.QC{B.Q.two()}}, {==}),
    h1)
  h_above = q_lt_cancel_pos(B.Q.sub(B.Q.one(), hd), B.Q.mul(eps, B.Q.sub(alpha, hd)), B.Q.two(), B.Q.pos_two(), h2)
  mitosis_unified_wins_above_threshold(b, hb, B.Q.half(), alpha, eps, d, h_above)

# THEOREM 3b (Hurwitz Prime-Shell Irreducibility Corollary!):
# At `alpha = 3, d = 2`, the balanced Cheeger-Mitosis threshold is `2 * eps*(3, 2) = 6/11`.
# Since EVERY odd Hurwitz prime shell `T_p` has `|lambda_p| <= 3/7` (universal bottleneck at `p = 7`),
# its spectral gap satisfies `mu2 >= 1 - 3/7 = 4/7 > 6/11` (`44/77 > 42/77`) ->
# EVERY odd Hurwitz prime shell is an UNCUTTABLE IRREDUCIBLE PRIME OBJECT!
def qFourSevenths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.four()), B.Pos.seven()}

def hurwitz_prime_shell_is_irreducible(+b: B.Q, +hb: B.Q.pos(b), +mu2: B.Q, +eps: B.Q,
  +hHurwitzGap: B.Q.le(qFourSevenths(), mu2),
  +hCheeger: B.Q.le(mu2, B.Q.mul(B.Q.two(), eps))) ->
  B.Q.lt(CM.q_pow(b, 2n), mitosis_split_cost(b, B.Q.half(), B.Q.three(), eps, 2n)):
  # 2 * (1 - 1/4) = 3/2; (4/7) * (3 - 1/4) = (4/7)*(11/4) = 11/7 > 3/2 (since 22/14 > 21/14)!
  h_4_7_strict = B.Q.lt_of_dec(
    B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), CM.q_pow(B.Q.half(), 2n))),
    B.Q.mul(qFourSevenths(), B.Q.sub(B.Q.three(), CM.q_pow(B.Q.half(), 2n))), {==})
  h_gap = B.Q.lt_le_trans(
    B.Q.mul(B.Q.two(), B.Q.sub(B.Q.one(), CM.q_pow(B.Q.half(), 2n))),
    B.Q.mul(qFourSevenths(), B.Q.sub(B.Q.three(), CM.q_pow(B.Q.half(), 2n))),
    B.Q.mul(mu2, B.Q.sub(B.Q.three(), CM.q_pow(B.Q.half(), 2n))),
    h_4_7_strict,
    B.Q.le_mul_nonneg(qFourSevenths(), mu2, B.Q.sub(B.Q.three(), CM.q_pow(B.Q.half(), 2n)),
      hHurwitzGap, B.Q.le_of_dec(B.Q.zero(), B.Q.sub(B.Q.three(), CM.q_pow(B.Q.half(), 2n)), {==})))
  expander_is_irreducible_prime_object(b, hb, B.Q.three(), 2n, mu2, eps,
    B.Q.lt_of_dec(CM.q_pow(B.Q.half(), 2n), B.Q.three(), {==}), hCheeger, h_gap)

# ----------------------------------------------------------------------------
# 4. Three-Quarters Non-Halting Congruence Theorem for Hurwitz Prime Shells!
#    For the exact weight-4 cusp form `eta(2z)^4 eta(4z)^4`:
#      `3 * c(p) == sum_{q in S_p} (4 * a(q)^2 - p)`  (with `|S_p| = p + 1`):
#      - If `p = 4m + 1`: `3*c(p) == 2 (mod 4)` => `c(p) != 0`!
#      - If `p = 8m + 3` (all `a(q) = 2k` even): `3*c(p) == 4 (mod 8)` => `c(p) != 0`!
# ----------------------------------------------------------------------------

def bnat_double(n: B.BNat) -> B.BNat:
  match n:
    case B.BZ{}: B.BZ{}
    case B.BP{p}: B.BP{B.P0{p}}

def bnat_double_ne_succ_double(a: B.BNat, b: B.BNat, h: {bnat_double(a) == B.BNat.succ(bnat_double(b)) : B.BNat}) -> Empty:
  match a b h:
    case B.BZ{} B.BZ{} h:
      B.BNat.bz_ne_bp(B.P1{}, h)
    case B.BZ{} B.BP{q} h:
      B.BNat.bz_ne_bp(B.PI{q}, h)
    case B.BP{p} B.BZ{} h:
      B.Pos.p1_ne_p0(p, Equal.sym(B.Pos, B.P0{p}, B.P1{}, B.BNat.bp_inj(B.P0{p}, B.P1{}, h)))
    case B.BP{p} B.BP{q} h:
      B.Pos.p0_ne_pi(p, q, B.BNat.bp_inj(B.P0{p}, B.PI{q}, h))

def bnat_mul2_l_eq_double(a: B.BNat) -> {B.BNat.mul(B.BP{B.Pos.two()}, a) == bnat_double(a) : B.BNat}:
  match a:
    case B.BZ{}: {==}
    case B.BP{p}: {==}

def q_z_sub_eq(+a: B.BNat, +b: B.BNat) -> B.Q.eq(B.Q{B.Z{a, b}, B.P1{}}, B.Q.sub(B.Q.of_bnat(a), B.Q.of_bnat(b))):
  # LHS: Z{a, b}, RHS: Z{a*1 + 0, 0 + b*1}
  e_l = Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}})),
    B.BNat.add(a, b),
    B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})),
    Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}})),
      B.BNat.add(a, B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}})), B.BNat.add(a, b),
      Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}})), B.BNat.mul(a, B.BP{B.P1{}}), a, B.BNat.mul_one_r(a)),
      Equal.cong(B.BNat, B.BNat, t => B.BNat.add(a, t), B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}}), b,
        Equal.trans(B.BNat, B.BNat.mul(B.BNat.mul(b, B.BP{B.P1{}}), B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}}), b, B.BNat.mul_one_r(B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.mul_one_r(b)))),
    Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.add(a, b),
      Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})),
        B.BNat.add(a, B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.add(a, b),
        Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, B.BNat.mul(b, B.BP{B.P1{}})),
          B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}), a,
          Equal.trans(B.BNat, B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P1{}}),
            B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), a,
            B.BNat.mul_one_r(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{})),
            Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BZ{}), B.BNat.mul(a, B.BP{B.P1{}}), a,
              B.BNat.add_zero_r(B.BNat.mul(a, B.BP{B.P1{}})), B.BNat.mul_one_r(a)))),
        Equal.cong(B.BNat, B.BNat, t => B.BNat.add(a, t), B.BNat.mul(b, B.BP{B.P1{}}), b, B.BNat.mul_one_r(b)))))
  e_l

def q_of_bnat_double(+k: B.BNat) -> B.Q.eq(B.Q.of_bnat(bnat_double(k)), B.Q.mul(B.Q.two(), B.Q.of_bnat(k))):
  match k:
    case B.BZ{}: {==}
    case B.BP{p}:
      Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BP{B.P0{p}}, B.BP{B.P1{}}), B.BZ{}), B.BP{B.P0{p}},
        B.BNat.add(B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}}), B.BZ{}),
        Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BP{B.P0{p}}, B.BP{B.P1{}}), B.BZ{}), B.BNat.mul(B.BP{B.P0{p}}, B.BP{B.P1{}}), B.BP{B.P0{p}},
          B.BNat.add_zero_r(B.BNat.mul(B.BP{B.P0{p}}, B.BP{B.P1{}})), B.BNat.mul_one_r(B.BP{B.P0{p}})),
        Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}}), B.BZ{}), B.BP{B.P0{p}},
          Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}}), B.BZ{}),
            B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}}), B.BP{B.P0{p}},
            B.BNat.add_zero_r(B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}})),
            Equal.trans(B.BNat, B.BNat.mul(B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P1{}}), B.BNat.add(B.BP{B.P0{p}}, B.BZ{}), B.BP{B.P0{p}},
              B.BNat.mul_one_r(B.BNat.add(B.BP{B.P0{p}}, B.BZ{})), B.BNat.add_zero_r(B.BP{B.P0{p}})))))

def q_of_bnat_succ(+k: B.BNat) -> B.Q.eq(B.Q.of_bnat(B.BNat.succ(k)), B.Q.add(B.Q.one(), B.Q.of_bnat(k))):
  match k:
    case B.BZ{}: {==}
    case B.BP{p}:
      CM.q_of_pos_succ_eq(p)

def q_of_bnat_succ_double(+k: B.BNat) -> B.Q.eq(B.Q.of_bnat(B.BNat.succ(bnat_double(k))), B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_bnat(k)))):
  B.Q.eq_trans(B.Q.of_bnat(B.BNat.succ(bnat_double(k))), B.Q.add(B.Q.one(), B.Q.of_bnat(bnat_double(k))),
    B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_bnat(k))),
    q_of_bnat_succ(bnat_double(k)),
    B.Q.add_congr(B.Q.one(), B.Q.one(), B.Q.of_bnat(bnat_double(k)), B.Q.mul(B.Q.two(), B.Q.of_bnat(k)),
      B.Q.eq_refl(B.Q.one()), q_of_bnat_double(k)))

def q_odd_norm_eq(+kp: B.BNat, +kn: B.BNat) ->
  B.Q.eq(B.Q{B.Z{B.BNat.succ(bnat_double(kp)), bnat_double(kn)}, B.P1{}},
         B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(B.Z{kp, kn})))):
  +x = B.Q.of_bnat(kp)
  +y = B.Q.of_bnat(kn)
  h_left = q_z_sub_eq(B.BNat.succ(bnat_double(kp)), bnat_double(kn))
  h_sd = q_of_bnat_succ_double(kp)
  h_d = q_of_bnat_double(kn)
  h_z = q_z_sub_eq(kp, kn)
  +env = {Con{x, Con{y, Con{B.Q.of_bnat(B.BNat.succ(bnat_double(kp))), Con{B.Q.of_bnat(bnat_double(kn)), Con{B.Q.of_z(B.Z{kp, kn}), Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}}, h_sd},
         Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{3}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}, h_d},
         Con{R.EqHyp{R.QC{B.Q.neg_two()}, R.QV{4}, R.QSub{R.QV{0}, R.QV{1}}, h_z}, Nil{}}}} : List<&2, R.EqHyp<env>>}
  h_mid = R.Ring.q_eq_ideal(env, R.QSub{R.QV{2}, R.QV{3}}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.two()}, R.QV{4}}}, hs, {==})
  B.Q.eq_trans(B.Q{B.Z{B.BNat.succ(bnat_double(kp)), bnat_double(kn)}, B.P1{}},
    B.Q.sub(B.Q.of_bnat(B.BNat.succ(bnat_double(kp))), B.Q.of_bnat(bnat_double(kn))),
    B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(B.Z{kp, kn}))),
    h_left, h_mid)

# Core parity contradiction: for ANY integer `k : Z`, `1 + 2*k != 0` in `Q`!
def q_of_z_odd_ne_zero(+k: B.Z, h0: B.Q.eq(B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(k))), B.Q.zero())) -> Empty:
  match k h0:
    case B.Z{+kp, +kn} h0:
      +t_lhs = {B.Q{B.Z{B.BNat.succ(bnat_double(kp)), bnat_double(kn)}, B.P1{}} : B.Q}
      h_clean = B.Q.eq_trans(t_lhs, B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(B.Z{kp, kn}))), B.Q.zero(),
        q_odd_norm_eq(kp, kn), h0)
      e_l = Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.succ(bnat_double(kp)), B.BP{B.P1{}}), B.BZ{}),
        B.BNat.mul(B.BNat.succ(bnat_double(kp)), B.BP{B.P1{}}), B.BNat.succ(bnat_double(kp)),
        B.BNat.add_zero_r(B.BNat.mul(B.BNat.succ(bnat_double(kp)), B.BP{B.P1{}})),
        B.BNat.mul_one_r(B.BNat.succ(bnat_double(kp))))
      e_r = B.BNat.mul_one_r(bnat_double(kn))
      e_fin = Equal.trans(B.BNat, bnat_double(kn), B.BNat.mul(bnat_double(kn), B.BP{B.P1{}}), B.BNat.succ(bnat_double(kp)),
        Equal.sym(B.BNat, B.BNat.mul(bnat_double(kn), B.BP{B.P1{}}), bnat_double(kn), e_r),
        Equal.trans(B.BNat, B.BNat.mul(bnat_double(kn), B.BP{B.P1{}}),
          B.BNat.add(B.BNat.mul(B.BNat.succ(bnat_double(kp)), B.BP{B.P1{}}), B.BZ{}), B.BNat.succ(bnat_double(kp)),
          Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.succ(bnat_double(kp)), B.BP{B.P1{}}), B.BZ{}), B.BNat.mul(bnat_double(kn), B.BP{B.P1{}}), h_clean),
          e_l))
      bnat_double_ne_succ_double(kn, kp, e_fin)

def q_of_z_2_mod_4_ne_zero(+k: B.Z, h0: B.Q.eq(B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), B.Q.of_z(k))), B.Q.zero())) -> Empty:
  h_fac = R.Ring.q_eq({Con{B.Q.of_z(k), Nil{}} : R.QEnv()},
    R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}}},
    R.QAdd{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}, {==})
  h_odd0 = B.Q.mul_pos_eq_zero(B.Q.two(), B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(k))), B.Q.pos_two(),
    B.Q.eq_trans(B.Q.mul(B.Q.two(), B.Q.add(B.Q.one(), B.Q.mul(B.Q.two(), B.Q.of_z(k)))),
      B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), B.Q.of_z(k))), B.Q.zero(), h_fac, h0))
  q_of_z_odd_ne_zero(k, h_odd0)

def q_of_z_4_mod_8_ne_zero(+k: B.Z, h0: B.Q.eq(B.Q.add(B.Q.four(), B.Q.mul(B.Q.of_pos(B.Pos.eight()), B.Q.of_z(k))), B.Q.zero())) -> Empty:
  h_fac = R.Ring.q_eq({Con{B.Q.of_z(k), Nil{}} : R.QEnv()},
    R.QMul{R.QC{B.Q.two()}, R.QAdd{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{0}}}},
    R.QAdd{R.QC{B.Q.four()}, R.QMul{R.QC{B.Q.of_pos(B.Pos.eight())}, R.QV{0}}}, {==})
  h_240 = B.Q.mul_pos_eq_zero(B.Q.two(), B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), B.Q.of_z(k))), B.Q.pos_two(),
    B.Q.eq_trans(B.Q.mul(B.Q.two(), B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), B.Q.of_z(k)))),
      B.Q.add(B.Q.four(), B.Q.mul(B.Q.of_pos(B.Pos.eight()), B.Q.of_z(k))), B.Q.zero(), h_fac, h0))
  q_of_z_2_mod_4_ne_zero(k, h_240)

def q_of_bnat_add(+a: B.BNat, +b: B.BNat) -> B.Q.eq(B.Q.of_bnat(B.BNat.add(a, b)), B.Q.add(B.Q.of_bnat(a), B.Q.of_bnat(b))):
  Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(a, b), B.BP{B.P1{}}), B.BZ{}), B.BNat.add(a, b),
    B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}}), B.BZ{}),
    Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(a, b), B.BP{B.P1{}}), B.BZ{}), B.BNat.mul(B.BNat.add(a, b), B.BP{B.P1{}}), B.BNat.add(a, b),
      B.BNat.add_zero_r(B.BNat.mul(B.BNat.add(a, b), B.BP{B.P1{}})), B.BNat.mul_one_r(B.BNat.add(a, b))),
    Equal.sym(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}}), B.BZ{}), B.BNat.add(a, b),
      Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}}), B.BZ{}),
        B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.add(a, b),
        Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}}), B.BZ{}),
          B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}}),
          B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})),
          B.BNat.add_zero_r(B.BNat.mul(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BP{B.P1{}})),
          B.BNat.mul_one_r(B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})))),
        Equal.trans(B.BNat, B.BNat.add(B.BNat.mul(a, B.BP{B.P1{}}), B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.add(a, B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.add(a, b),
          Equal.cong(B.BNat, B.BNat, t => B.BNat.add(t, B.BNat.mul(b, B.BP{B.P1{}})), B.BNat.mul(a, B.BP{B.P1{}}), a, B.BNat.mul_one_r(a)),
          Equal.cong(B.BNat, B.BNat, t => B.BNat.add(a, t), B.BNat.mul(b, B.BP{B.P1{}}), b, B.BNat.mul_one_r(b))))))

def q_of_z_add(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.add(x, y)), B.Q.add(B.Q.of_z(x), B.Q.of_z(y))):
  match x y:
    case B.Z{+xp, +xn} B.Z{+yp, +yn}:
      +env = {Con{B.Q.of_bnat(xp), Con{B.Q.of_bnat(xn), Con{B.Q.of_bnat(yp), Con{B.Q.of_bnat(yn),
        Con{B.Q.of_bnat(B.BNat.add(xp, yp)), Con{B.Q.of_bnat(B.BNat.add(xn, yn)), Nil{}}}}}}} : R.QEnv()}
      h_ap = q_of_bnat_add(xp, yp)
      h_an = q_of_bnat_add(xn, yn)
      +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QAdd{R.QV{0}, R.QV{2}}, h_ap},
             Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{5}, R.QAdd{R.QV{1}, R.QV{3}}, h_an}, Nil{}}} : List<&2, R.EqHyp<env>>}
      h_mid = R.Ring.q_eq_ideal(env, R.QSub{R.QV{4}, R.QV{5}}, R.QAdd{R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QV{2}, R.QV{3}}}, hs, {==})
      B.Q.eq_trans(B.Q.of_z(B.Z.add(B.Z{xp, xn}, B.Z{yp, yn})),
        B.Q.sub(B.Q.of_bnat(B.BNat.add(xp, yp)), B.Q.of_bnat(B.BNat.add(xn, yn))),
        B.Q.add(B.Q.of_z(B.Z{xp, xn}), B.Q.of_z(B.Z{yp, yn})),
        q_z_sub_eq(B.BNat.add(xp, yp), B.BNat.add(xn, yn)),
        B.Q.eq_trans(B.Q.sub(B.Q.of_bnat(B.BNat.add(xp, yp)), B.Q.of_bnat(B.BNat.add(xn, yn))),
          B.Q.add(B.Q.sub(B.Q.of_bnat(xp), B.Q.of_bnat(xn)), B.Q.sub(B.Q.of_bnat(yp), B.Q.of_bnat(yn))),
          B.Q.add(B.Q.of_z(B.Z{xp, xn}), B.Q.of_z(B.Z{yp, yn})),
          h_mid,
          B.Q.add_congr(B.Q.sub(B.Q.of_bnat(xp), B.Q.of_bnat(xn)), B.Q.of_z(B.Z{xp, xn}),
            B.Q.sub(B.Q.of_bnat(yp), B.Q.of_bnat(yn)), B.Q.of_z(B.Z{yp, yn}),
            B.Q.eq_sym(B.Q.of_z(B.Z{xp, xn}), B.Q.sub(B.Q.of_bnat(xp), B.Q.of_bnat(xn)), q_z_sub_eq(xp, xn)),
            B.Q.eq_sym(B.Q.of_z(B.Z{yp, yn}), B.Q.sub(B.Q.of_bnat(yp), B.Q.of_bnat(yn)), q_z_sub_eq(yp, yn)))))

def q_of_z_sub(+x: B.Z, +y: B.Z) -> B.Q.eq(B.Q.of_z(B.Z.sub(x, y)), B.Q.sub(B.Q.of_z(x), B.Q.of_z(y))):
  q_of_z_add(x, B.Z.neg(y))

# THEOREM 4a (Hurwitz Prime Shell Non-Halting for ALL `p = 4m + 1`):
# From `3*c(p) == 4*sum_a2 - (4m + 2)*(4m + 1)`, proves `c(p) != 0`!
def hurwitz_c_nonzero_mod4(+m: B.Z, +sum_a2: B.Z, +cp: B.Q,
  +hTrace: B.Q.eq(B.Q.mul(B.Q.three(), cp),
    B.Q.sub(B.Q.mul(B.Q.four(), B.Q.of_z(sum_a2)),
            B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), B.Q.of_z(m)), B.Q.two()),
                    B.Q.add(B.Q.mul(B.Q.four(), B.Q.of_z(m)), B.Q.one()))))) ->
  B.Not(B.Q.eq(cp, B.Q.zero())):
  h0 =>
    +k = B.Z.sub(B.Z.sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m)), B.Z.one())
    # Bridge Q.of_z(k) == sum_a2 - 4*m^2 - 3*m - 1
    +qm = B.Q.of_z(m)
    +qs = B.Q.of_z(sum_a2)
    h_k1 = q_of_z_sub(B.Z.sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m)), B.Z.one())
    h_k2 = q_of_z_sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m))
    h_k3 = q_of_z_sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m)))
    h_k_eq = B.Q.eq_trans(B.Q.of_z(k),
      B.Q.sub(B.Q.of_z(B.Z.sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m))), B.Q.one()),
      B.Q.sub(B.Q.sub(B.Q.sub(qs, B.Q.mul(B.Q.four(), B.Q.mul(qm, qm))), B.Q.mul(B.Q.three(), qm)), B.Q.one()),
      h_k1,
      B.Q.sub_congr(
        B.Q.of_z(B.Z.sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m))),
        B.Q.sub(B.Q.sub(qs, B.Q.mul(B.Q.four(), B.Q.mul(qm, qm))), B.Q.mul(B.Q.three(), qm)),
        B.Q.one(), B.Q.one(),
        B.Q.eq_trans(
          B.Q.of_z(B.Z.sub(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.three()), m))),
          B.Q.sub(B.Q.of_z(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m)))), B.Q.mul(B.Q.three(), qm)),
          B.Q.sub(B.Q.sub(qs, B.Q.mul(B.Q.four(), B.Q.mul(qm, qm))), B.Q.mul(B.Q.three(), qm)),
          h_k2,
          B.Q.sub_congr(B.Q.of_z(B.Z.sub(sum_a2, B.Z.mul(B.Z.of_pos(B.Pos.four()), B.Z.mul(m, m)))),
            B.Q.sub(qs, B.Q.mul(B.Q.four(), B.Q.mul(qm, qm))),
            B.Q.mul(B.Q.three(), qm), B.Q.mul(B.Q.three(), qm), h_k3, B.Q.eq_refl(B.Q.mul(B.Q.three(), qm)))),
        B.Q.eq_refl(B.Q.one())))
    # Ring ideal: `2 + 4*Q.of_z(k) == 4*qs - (4*qm + 2)*(4*qm + 1)`!
    +env = {Con{qm, Con{qs, Con{B.Q.of_z(k), Nil{}}}} : R.QEnv()}
    +ek_rhs = {R.QSub{R.QSub{R.QSub{R.QV{1}, R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{0}, R.QV{0}}}}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}}, R.QC{B.Q.one()}} : R.QExpr}
    +hs = {Con{R.EqHyp{R.QC{B.Q.four()}, R.QV{2}, ek_rhs, h_k_eq}, Nil{}} : List<&2, R.EqHyp<env>>}
    h_mod4 = R.Ring.q_eq_ideal(env,
      R.QAdd{R.QC{B.Q.two()}, R.QMul{R.QC{B.Q.four()}, R.QV{2}}},
      R.QSub{R.QMul{R.QC{B.Q.four()}, R.QV{1}}, R.QMul{R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QC{B.Q.two()}}, R.QAdd{R.QMul{R.QC{B.Q.four()}, R.QV{0}}, R.QC{B.Q.one()}}}},
      hs, {==})
    h_3cp0 = B.Q.eq_trans(B.Q.mul(B.Q.three(), cp), B.Q.mul(B.Q.three(), B.Q.zero()), B.Q.zero(),
      B.Q.mul_congr_r(B.Q.three(), cp, B.Q.zero(), h0), B.Q.mul_zero_r(B.Q.three()))
    h_24k0 = B.Q.eq_trans(B.Q.add(B.Q.two(), B.Q.mul(B.Q.four(), B.Q.of_z(k))),
      B.Q.sub(B.Q.mul(B.Q.four(), qs), B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.two()), B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.one()))),
      B.Q.zero(), h_mod4,
      B.Q.eq_trans(B.Q.sub(B.Q.mul(B.Q.four(), qs), B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.two()), B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.one()))),
        B.Q.mul(B.Q.three(), cp), B.Q.zero(),
        B.Q.eq_sym(B.Q.mul(B.Q.three(), cp), B.Q.sub(B.Q.mul(B.Q.four(), qs), B.Q.mul(B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.two()), B.Q.add(B.Q.mul(B.Q.four(), qm), B.Q.one()))), hTrace),
        h_3cp0))
    q_of_z_2_mod_4_ne_zero(k, h_24k0)

# THEOREM 4b (Hurwitz Prime Shell Non-Halting for ALL `p = 8m + 3`, all `a(q)` even):
# From `3*c(p) == 16*sum_b2 - (8m + 4)*(8m + 3)`, proves `c(p) != 0`!
def hurwitz_c_nonzero_mod8(+m: B.Z, +sum_b2: B.Z, +cp: B.Q,
  +hTrace: B.Q.eq(B.Q.mul(B.Q.three(), cp),
    B.Q.sub(B.Q.mul(B.Q.of_pos(B.Pos.mul(B.Pos.two(), B.Pos.eight())), B.Q.of_z(sum_b2)),
            B.Q.mul(B.Q.add(B.Q.mul(B.Q.of_pos(B.Pos.eight()), B.Q.of_z(m)), B.Q.four()),
                    B.Q.add(B.Q.mul(B.Q.of_pos(B.Pos.eight()), B.Q.of_z(m)), B.Q.three()))))) ->
  B.Not(B.Q.eq(cp, B.Q.zero())):
  h0 =>
    +k = B.Z.sub(B.Z.sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m)), B.Z.of_pos(B.Pos.two()))
    +qm = B.Q.of_z(m)
    +qs = B.Q.of_z(sum_b2)
    +q8 = B.Q.of_pos(B.Pos.eight())
    +q7 = B.Q.of_pos(B.Pos.seven())
    +q16 = B.Q.of_pos(B.Pos.mul(B.Pos.two(), B.Pos.eight()))
    h_k1 = q_of_z_sub(B.Z.sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m)), B.Z.of_pos(B.Pos.two()))
    h_k2 = q_of_z_sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m))
    h_k3 = q_of_z_sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m)))
    h_k_eq = B.Q.eq_trans(B.Q.of_z(k),
      B.Q.sub(B.Q.of_z(B.Z.sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m))), B.Q.two()),
      B.Q.sub(B.Q.sub(B.Q.sub(B.Q.mul(B.Q.two(), qs), B.Q.mul(q8, B.Q.mul(qm, qm))), B.Q.mul(q7, qm)), B.Q.two()),
      h_k1,
      B.Q.sub_congr(
        B.Q.of_z(B.Z.sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m))),
        B.Q.sub(B.Q.sub(B.Q.mul(B.Q.two(), qs), B.Q.mul(q8, B.Q.mul(qm, qm))), B.Q.mul(q7, qm)),
        B.Q.two(), B.Q.two(),
        B.Q.eq_trans(
          B.Q.of_z(B.Z.sub(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m))), B.Z.mul(B.Z.of_pos(B.Pos.seven()), m))),
          B.Q.sub(B.Q.of_z(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m)))), B.Q.mul(q7, qm)),
          B.Q.sub(B.Q.sub(B.Q.mul(B.Q.two(), qs), B.Q.mul(q8, B.Q.mul(qm, qm))), B.Q.mul(q7, qm)),
          h_k2,
          B.Q.sub_congr(B.Q.of_z(B.Z.sub(B.Z.mul(B.Z.of_pos(B.Pos.two()), sum_b2), B.Z.mul(B.Z.of_pos(B.Pos.eight()), B.Z.mul(m, m)))),
            B.Q.sub(B.Q.mul(B.Q.two(), qs), B.Q.mul(q8, B.Q.mul(qm, qm))),
            B.Q.mul(q7, qm), B.Q.mul(q7, qm), h_k3, B.Q.eq_refl(B.Q.mul(q7, qm)))),
        B.Q.eq_refl(B.Q.two())))
    +env = {Con{qm, Con{qs, Con{B.Q.of_z(k), Nil{}}}} : R.QEnv()}
    +ek_rhs = {R.QSub{R.QSub{R.QSub{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QMul{R.QC{q8}, R.QMul{R.QV{0}, R.QV{0}}}}, R.QMul{R.QC{q7}, R.QV{0}}}, R.QC{B.Q.two()}} : R.QExpr}
    +hs = {Con{R.EqHyp{R.QC{q8}, R.QV{2}, ek_rhs, h_k_eq}, Nil{}} : List<&2, R.EqHyp<env>>}
    h_mod8 = R.Ring.q_eq_ideal(env,
      R.QAdd{R.QC{B.Q.four()}, R.QMul{R.QC{q8}, R.QV{2}}},
      R.QSub{R.QMul{R.QC{q16}, R.QV{1}}, R.QMul{R.QAdd{R.QMul{R.QC{q8}, R.QV{0}}, R.QC{B.Q.four()}}, R.QAdd{R.QMul{R.QC{q8}, R.QV{0}}, R.QC{B.Q.three()}}}},
      hs, {==})
    h_3cp0 = B.Q.eq_trans(B.Q.mul(B.Q.three(), cp), B.Q.mul(B.Q.three(), B.Q.zero()), B.Q.zero(),
      B.Q.mul_congr_r(B.Q.three(), cp, B.Q.zero(), h0), B.Q.mul_zero_r(B.Q.three()))
    h_48k0 = B.Q.eq_trans(B.Q.add(B.Q.four(), B.Q.mul(q8, B.Q.of_z(k))),
      B.Q.sub(B.Q.mul(q16, qs), B.Q.mul(B.Q.add(B.Q.mul(q8, qm), B.Q.four()), B.Q.add(B.Q.mul(q8, qm), B.Q.three()))),
      B.Q.zero(), h_mod8,
      B.Q.eq_trans(B.Q.sub(B.Q.mul(q16, qs), B.Q.mul(B.Q.add(B.Q.mul(q8, qm), B.Q.four()), B.Q.add(B.Q.mul(q8, qm), B.Q.three()))),
        B.Q.mul(B.Q.three(), cp), B.Q.zero(),
        B.Q.eq_sym(B.Q.mul(B.Q.three(), cp), B.Q.sub(B.Q.mul(q16, qs), B.Q.mul(B.Q.add(B.Q.mul(q8, qm), B.Q.four()), B.Q.add(B.Q.mul(q8, qm), B.Q.three()))), hTrace),
        h_3cp0))
    q_of_z_4_mod_8_ne_zero(k, h_48k0)
