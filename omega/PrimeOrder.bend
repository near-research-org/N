import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./CategoryMitosis.bend as CM
import ./MitosisAndProperTime.bend as MP
import ./CheegerMitosis.bend as Ch
import ./SpectralFactorization.bend as SF

# ============================================================================
# Theory of N — The Forced Birth Order of Prime & Quasi-Prime Categories
#               (`omega/PrimeOrder.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Answers the foundational structural question: just as the integers force
# primes in a canonical order, do prime categories and quasi-prime (coarse-
# scale prime, fine-scale composite) categories obey a forced birth order?
#
# Proves FOUR exact structural theorems:
#
#   1. Universal Rayleigh Ceiling & Minimum-Degree Extraction
#      (`min_deg_le_average`, `universal_rayleigh_ceiling`,
#      `non_regular_strict_ceiling`):
#      For EVERY finite loopless weighted graph G on n >= 2 vertices:
#        - Constructively extracts a vertex u_min with n * d_min <= vol(V).
#        - Proves `(n - 1) * (f_{u_min}^T L f_{u_min}) <= n * (f_{u_min}^T D f_{u_min})`,
#          i.e., `Lambda(G) <= n / (n - 1)`, with STRICT inequality whenever G
#          is non-regular (`n * d_min < vol(V)`).
#
#   2. Complete-Prime Rigidity & Forced Prime Birth Order
#      (`prime_size_ceiling`, `kn_exact_rayleigh`, `kn_is_prime_at_birth`,
#      `regular_weighted_non_complete_breaks_strictly`,
#      `regular_unweighted_non_complete_breaks_strictly`):
#      - No loopless n-object category can be beta-prime below
#          `beta_birth(n) = 3 * (n - 1) / n`  (i.e. `n <= 3 / (3 - beta)` for `beta < 3`).
#      - The complete category `K_n` achieves `R_{K_n}(f_A) == n / (n - 1)` on EVERY
#        nontrivial cut and IS beta-prime at `beta = 3*(n-1)/n`.
#      - EVERY weighted d-regular loopless graph with any edge of weight `w_uv > d/(n-1)`
#        (in particular EVERY non-complete unweighted simple graph, `d < n - 1`)
#        STRICTLY breaks on the 2-vertex cut `{u, v}` at `beta = 3*(n-1)/n`!
#      - Hence the complete categories `K_2 (3/2) < K_3 (2) < K_4 (9/4) < K_5 (12/5) < ... -> 3`
#        are FORCED in strict canonical order as the UNIQUE extremal primes born at each
#        threshold, before sparse infinite expanders (like Hurwitz prime shells `T_p`)
#        emerge above the accumulation point `beta = 3`!
#
#   3. Quasi-Prime Renormalization Law & Two-Scale Existence
#      (`quotient_rayleigh_renormalization`, `quasiprime_coarse_atom_respecting_stable`,
#      `quasiprime_two_scale_existence`, `hurwitz_quasiprime_clique_example`):
#      For ANY composite category G built from m equal-volume prime atoms P_1..P_m
#      with internal gap `mu_in` and uniform external-to-internal coupling `gamma > 0`,
#      wired along a quotient meta-category H:
#        - Exact Renormalization Law: `R_G(f_S) == (gamma / (1 + gamma)) * R_H(f_S)`
#          for EVERY atom-respecting cut S!
#        - Two-Scale Quasi-Prime Theorem: whenever `mu_in > 2*gamma*(1+gamma)*(2+gamma)`
#          and `0 < mu_H <= 2`:
#            (a) At fine scale `beta_1`, G is STRICTLY COMPOSITE and uniquely factors
#                into its m prime atoms `{P_1, ..., P_m}`!
#            (b) At coarse scale `beta_2 >= 3*(1+gamma)/(gamma*mu_H)`, BOTH atom-respecting
#                stability AND atom un-crossing hold simultaneously, so G locks into a
#                SINGLE INDIVISIBLE QUASI-PRIME OBJECT!
#
#   4. Forced Quasi-Prime Birth Order & Infinite Scale-Separated Tower
#      (`quasiprime_size_ceiling`, `quasiprime_km_exact_birth`,
#      `quasiprime_tower_strictly_ascending`, `quasiprime_tower_unbounded`):
#      - Applying Complete-Prime Rigidity one level up via Renormalization forces
#        level-2 quasi-primes in the exact rescaled birth order:
#          `K_2[P] < K_3[P] < K_4[P] < ... -> 3*(1 + gamma)/gamma`
#        with `beta_birth^(2)(m) = 3*(1+gamma)*(m-1)/(gamma*m)`!
#      - Iterating produces an infinite, strictly ascending, unbounded tower of
#        scale-separated prime/quasi-prime epochs `3 * ((1 + gamma)/gamma)^L`!
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Universal Rayleigh Ceiling & Constructive Minimum-Degree Extraction
# ----------------------------------------------------------------------------

def wv_deg(wv: Ch.WVertex) -> B.Q:
  match wv:
    case Ch.WV{_, d}: d

def list_len_wv(vs: List<&2, Ch.WVertex>) -> Nat:
  match vs:
    case Nil{}: 0n
    case Con{_, rest}: 1n+list_len_wv(rest)

def q_le_of_tri_r(+a: B.Q, +b: B.Q, t: B.POr<&2, &2, B.Q.eq(a, b), B.Q.lt(b, a)>) -> B.Q.le(b, a):
  match t:
    case B.OrL{hEq}: B.Q.le_of_eq(b, a, B.Q.eq_sym(a, b, hEq))
    case B.OrR{hGt}: B.Q.le_of_lt(b, a, hGt)

def min_deg_pick_clean(+u1: Nat, +d1: B.Q, +u2: Nat, +d2: B.Q, +k: Nat, +vrest: B.Q,
  +ih: B.Q.le(B.Q.mul(CM.q_of_nat(k), d2), vrest),
  t: B.POr<&2, &2, B.Q.lt(d1, d2), B.POr<&2, &2, B.Q.eq(d1, d2), B.Q.lt(d2, d1)>>) ->
  B.PEx<&2, &2, Ch.WVertex, wv => B.Q.le(B.Q.mul(CM.q_of_nat(1n+k), wv_deg(wv)), B.Q.add(d1, vrest))>:
  match t:
    case B.OrL{hLt}:
      +hLe = B.Q.le_of_lt(d1, d2, hLt)
      h_kd1 = B.Q.le_trans(B.Q.mul(CM.q_of_nat(k), d1), B.Q.mul(CM.q_of_nat(k), d2), vrest,
        B.Q.le_rw(B.Q.mul(d1, CM.q_of_nat(k)), B.Q.mul(CM.q_of_nat(k), d1),
          B.Q.mul(d2, CM.q_of_nat(k)), B.Q.mul(CM.q_of_nat(k), d2),
          B.Q.mul_comm(d1, CM.q_of_nat(k)), B.Q.mul_comm(d2, CM.q_of_nat(k)),
          B.Q.le_mul_nonneg(d1, d2, CM.q_of_nat(k), hLe, MP.q_of_nat_nonneg(k))), ih)
      +h_succ = MP.q_of_nat_succ_eq(k)
      +env = {Con{d1, Con{CM.q_of_nat(k), Con{CM.q_of_nat(1n+k), Nil{}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QV{0}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, h_succ}, Nil{}} : List<&2, R.EqHyp<env>>}
      h_eq = R.Ring.q_eq_ideal(env, R.QMul{R.QV{2}, R.QV{0}}, R.QAdd{R.QV{0}, R.QMul{R.QV{1}, R.QV{0}}}, hs, {==})
      h_fin = B.Q.le_rw(B.Q.add(d1, B.Q.mul(CM.q_of_nat(k), d1)), B.Q.mul(CM.q_of_nat(1n+k), d1),
        B.Q.add(d1, vrest), B.Q.add(d1, vrest),
        B.Q.eq_sym(B.Q.mul(CM.q_of_nat(1n+k), d1), B.Q.add(d1, B.Q.mul(CM.q_of_nat(k), d1)), h_eq),
        B.Q.eq_refl(B.Q.add(d1, vrest)),
        B.Q.le_add_le(d1, d1, B.Q.mul(CM.q_of_nat(k), d1), vrest, B.Q.le_refl(d1), h_kd1))
      B.ExIntro{Ch.WV{u1, d1}, h_fin}
    case B.OrR{t2}:
      h_d2_le_d1 = q_le_of_tri_r(d1, d2, t2)
      +h_succ = MP.q_of_nat_succ_eq(k)
      +env = {Con{d2, Con{CM.q_of_nat(k), Con{CM.q_of_nat(1n+k), Nil{}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QV{0}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, h_succ}, Nil{}} : List<&2, R.EqHyp<env>>}
      h_eq = R.Ring.q_eq_ideal(env, R.QMul{R.QV{2}, R.QV{0}}, R.QAdd{R.QV{0}, R.QMul{R.QV{1}, R.QV{0}}}, hs, {==})
      h_fin = B.Q.le_rw(B.Q.add(d2, B.Q.mul(CM.q_of_nat(k), d2)), B.Q.mul(CM.q_of_nat(1n+k), d2),
        B.Q.add(d1, vrest), B.Q.add(d1, vrest),
        B.Q.eq_sym(B.Q.mul(CM.q_of_nat(1n+k), d2), B.Q.add(d2, B.Q.mul(CM.q_of_nat(k), d2)), h_eq),
        B.Q.eq_refl(B.Q.add(d1, vrest)),
        B.Q.le_add_le(d2, d1, B.Q.mul(CM.q_of_nat(k), d2), vrest, h_d2_le_d1, ih))
      B.ExIntro{Ch.WV{u2, d2}, h_fin}

def min_deg_unpack(+u1: Nat, +d1: B.Q, +k: Nat, +vrest: B.Q,
  w: B.PEx<&2, &2, Ch.WVertex, wv => B.Q.le(B.Q.mul(CM.q_of_nat(k), wv_deg(wv)), vrest)>) ->
  B.PEx<&2, &2, Ch.WVertex, wv => B.Q.le(B.Q.mul(CM.q_of_nat(1n+k), wv_deg(wv)), B.Q.add(d1, vrest))>:
  match w:
    case B.ExIntro{Ch.WV{+u2, +d2}, ih}:
      min_deg_pick_clean(u1, d1, u2, d2, k, vrest, ih, B.Q.tri(d1, d2))

# LEMMA 1a (Constructive Minimum-Degree Vertex <= Average Degree on ANY Non-Empty Graph!):
def min_deg_le_average(rest: List<&2, Ch.WVertex>, head: Ch.WVertex) ->
  B.PEx<&2, &2, Ch.WVertex, wv =>
    B.Q.le(B.Q.mul(CM.q_of_nat(1n+list_len_wv(rest)), wv_deg(wv)),
           Ch.vol_total(Con{head, rest}))>:
  match rest head:
    case Nil{} Ch.WV{+u, +d}:
      h1 = B.Q.le_of_eq(B.Q.mul(B.Q.one(), d), B.Q.add(d, B.Q.zero()),
        R.Ring.q_eq({Con{d, Nil{}} : R.QEnv()}, R.QMul{R.QC{B.Q.one()}, R.QV{0}}, R.QAdd{R.QV{0}, R.QC{B.Q.zero()}}, {==}))
      B.ExIntro{Ch.WV{u, d}, h1}
    case Con{+h2, +t2} Ch.WV{+u, +d}:
      min_deg_unpack(u, d, 1n+list_len_wv(t2), Ch.vol_total(Con{h2, t2}), min_deg_le_average(t2, h2))

# Exact Algebraic Core of the Universal Rayleigh Ceiling:
# For a loopless single-vertex cut (`va = d`, `vb = v - d`, `cw = d`, `v = va + vb`):
#   `n * (va * vb * v) - (n - 1) * (v^2 * d) == d * v * (v - n * d)`!
def singleton_ceiling_identity(+n: B.Q, +d: B.Q, +vb: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), B.Q.add(d, vb))),
      B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(B.Q.add(d, vb)), d))),
    B.Q.mul(B.Q.mul(d, B.Q.add(d, vb)), B.Q.sub(B.Q.add(d, vb), B.Q.mul(n, d)))):
  +en = {R.QV{0} : R.QExpr}
  +ed = {R.QV{1} : R.QExpr}
  +evb = {R.QV{2} : R.QExpr}
  +ev = {R.QAdd{ed, evb} : R.QExpr}
  R.Ring.q_eq({Con{n, Con{d, Con{vb, Nil{}}}} : R.QEnv()},
    R.QSub{R.QMul{en, R.QMul{R.QMul{ed, evb}, ev}},
           R.QMul{R.QSub{en, R.QC{B.Q.one()}}, R.QMul{R.QExpr.sq(ev), ed}}},
    R.QMul{R.QMul{ed, ev}, R.QSub{ev, R.QMul{en, ed}}}, {==})

# THEOREM 1a (THE UNIVERSAL RAYLEIGH CEILING ON EVERY LOOPLESS WEIGHTED GRAPH!):
# For ANY loopless single-vertex cut `inU` (`cut_weight(inU) == vol_side(inU, True) = d > 0`,
# `vol_total = v > 0`) with `n * d <= v`:
#   `(n - 1) * (f_U^T L f_U) <= n * (f_U^T D f_U)`   (i.e. `Lambda(G) <= n / (n - 1)`)!
def universal_rayleigh_ceiling(~inU: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +n: B.Q,
  +hDPos: B.Q.pos(Ch.vol_side(~inU, True{}, vs)),
  +hVbNN: B.Q.nonneg(Ch.vol_side(~inU, False{}, vs)),
  +hLoopless: B.Q.eq(Ch.cut_weight(~inU, es), Ch.vol_side(~inU, True{}, vs)),
  +hMinDeg: B.Q.le(B.Q.mul(n, Ch.vol_side(~inU, True{}, vs)), Ch.vol_total(vs))) ->
  B.Q.le(
    B.Q.mul(B.Q.sub(n, B.Q.one()), Ch.laplacian_quad(~(u => Ch.cut_vec(~inU, Ch.vol_side(~inU, True{}, vs), Ch.vol_side(~inU, False{}, vs), u)), es)),
    B.Q.mul(n, Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inU, Ch.vol_side(~inU, True{}, vs), Ch.vol_side(~inU, False{}, vs), u)), vs))):
  +d = Ch.vol_side(~inU, True{}, vs)
  +vb = Ch.vol_side(~inU, False{}, vs)
  +v = B.Q.add(d, vb)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inU, d, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inU, d, vb, u)), es)
  h_vpos = B.Q.pos_add_nonneg(d, vb, hDPos, hVbNN)
  h_min_v = B.Q.le_rw(B.Q.mul(n, d), B.Q.mul(n, d), Ch.vol_total(vs), v,
    B.Q.eq_refl(B.Q.mul(n, d)), B.Q.eq_sym(v, Ch.vol_total(vs), Ch.vol_partition_eq(~inU, vs)), hMinDeg)
  h_diff_nn = B.Q.mul_nonneg(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d)),
    B.Q.le_of_lt(B.Q.zero(), B.Q.mul(d, v), B.Q.pos_mul_pos(d, v, hDPos, h_vpos)),
    B.Q.nonneg_sub_of_le(B.Q.mul(n, d), v, h_min_v))
  h_raw = B.Q.le_of_nonneg_sub(
    B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d)),
    B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d))),
      B.Q.sub(B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d))),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d))),
        B.Q.mul(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d))), singleton_ceiling_identity(n, d, vb)),
      h_diff_nn))
  # Rewrite `v^2 * d == flap` and `d * vb * v == fnorm`!
  h_flap_eq = B.Q.eq_trans(flap, B.Q.mul(B.Q.sq(v), Ch.cut_weight(~inU, es)), B.Q.mul(B.Q.sq(v), d),
    Ch.cut_vec_laplacian_eq(~inU, d, vb, es), B.Q.mul_congr_r(B.Q.sq(v), Ch.cut_weight(~inU, es), d, hLoopless))
  B.Q.le_rw(
    B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d)), B.Q.mul(B.Q.sub(n, B.Q.one()), flap),
    B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(n, fnorm),
    B.Q.mul_congr_r(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d), flap, B.Q.eq_sym(flap, B.Q.mul(B.Q.sq(v), d), h_flap_eq)),
    B.Q.mul_congr_r(n, B.Q.mul(B.Q.mul(d, vb), v), fnorm, B.Q.eq_sym(fnorm, B.Q.mul(B.Q.mul(d, vb), v), Ch.cut_vec_norm_eq(~inU, vs))),
    h_raw)

# THEOREM 1b (STRICT CEILING FOR EVERY NON-REGULAR GRAPH!):
# Whenever `n * d_min < vol_total(vs)` (every non-regular loopless graph has such a vertex!),
# `(n - 1) * (f_U^T L f_U) < n * (f_U^T D f_U)` STRICTLY (`Lambda(G) < n / (n - 1)`)!
def non_regular_strict_ceiling(~inU: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +n: B.Q,
  +hDPos: B.Q.pos(Ch.vol_side(~inU, True{}, vs)),
  +hVbNN: B.Q.nonneg(Ch.vol_side(~inU, False{}, vs)),
  +hLoopless: B.Q.eq(Ch.cut_weight(~inU, es), Ch.vol_side(~inU, True{}, vs)),
  +hStrictMin: B.Q.lt(B.Q.mul(n, Ch.vol_side(~inU, True{}, vs)), Ch.vol_total(vs))) ->
  B.Q.lt(
    B.Q.mul(B.Q.sub(n, B.Q.one()), Ch.laplacian_quad(~(u => Ch.cut_vec(~inU, Ch.vol_side(~inU, True{}, vs), Ch.vol_side(~inU, False{}, vs), u)), es)),
    B.Q.mul(n, Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inU, Ch.vol_side(~inU, True{}, vs), Ch.vol_side(~inU, False{}, vs), u)), vs))):
  +d = Ch.vol_side(~inU, True{}, vs)
  +vb = Ch.vol_side(~inU, False{}, vs)
  +v = B.Q.add(d, vb)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inU, d, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inU, d, vb, u)), es)
  h_vpos = B.Q.pos_add_nonneg(d, vb, hDPos, hVbNN)
  h_min_v = B.Q.lt_rw(B.Q.mul(n, d), B.Q.mul(n, d), Ch.vol_total(vs), v,
    B.Q.eq_refl(B.Q.mul(n, d)), B.Q.eq_sym(v, Ch.vol_total(vs), Ch.vol_partition_eq(~inU, vs)), hStrictMin)
  h_diff_pos = B.Q.pos_mul_pos(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d)),
    B.Q.pos_mul_pos(d, v, hDPos, h_vpos), B.Q.pos_sub_of_lt(B.Q.mul(n, d), v, h_min_v))
  h_raw = B.Q.lt_of_pos_sub(
    B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d)),
    B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d))),
      B.Q.sub(B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d))),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d))),
        B.Q.mul(B.Q.mul(d, v), B.Q.sub(v, B.Q.mul(n, d))), singleton_ceiling_identity(n, d, vb)),
      h_diff_pos))
  h_flap_eq = B.Q.eq_trans(flap, B.Q.mul(B.Q.sq(v), Ch.cut_weight(~inU, es)), B.Q.mul(B.Q.sq(v), d),
    Ch.cut_vec_laplacian_eq(~inU, d, vb, es), B.Q.mul_congr_r(B.Q.sq(v), Ch.cut_weight(~inU, es), d, hLoopless))
  B.Q.lt_rw(
    B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d)), B.Q.mul(B.Q.sub(n, B.Q.one()), flap),
    B.Q.mul(n, B.Q.mul(B.Q.mul(d, vb), v)), B.Q.mul(n, fnorm),
    B.Q.mul_congr_r(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(v), d), flap, B.Q.eq_sym(flap, B.Q.mul(B.Q.sq(v), d), h_flap_eq)),
    B.Q.mul_congr_r(n, B.Q.mul(B.Q.mul(d, vb), v), fnorm, B.Q.eq_sym(fnorm, B.Q.mul(B.Q.mul(d, vb), v), Ch.cut_vec_norm_eq(~inU, vs))),
    h_raw)

# ----------------------------------------------------------------------------
# 2. Complete-Prime Rigidity & The Forced Prime Birth Order!
#    `K_2 (3/2) < K_3 (2) < K_4 (9/4) < K_5 (12/5) < ... -> 3`
# ----------------------------------------------------------------------------

# Helper: if `beta * (f^T L f) < 3 * (f^T D f)` on `(vs, es)`, then `Phi_2(A, Abar) < Phi_2(V)`!
def cubic_split_beats_unified_of_rayleigh(~inA: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q,
  hLt: B.Q.lt(
    B.Q.mul(beta, Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), es)),
    B.Q.mul(B.Q.three(), Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), vs)))) ->
  B.Q.lt(SF.cubic_mitosis_cost(~inA, vs, es, beta), SF.cubic_unified_cost(vs)):
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  h_pos = B.Q.pos_sub_of_lt(B.Q.mul(beta, flap), B.Q.mul(B.Q.three(), fnorm), hLt)
  B.Q.lt_of_pos_sub(SF.cubic_mitosis_cost(~inA, vs, es, beta), SF.cubic_unified_cost(vs),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(beta, flap)),
      B.Q.sub(SF.cubic_unified_cost(vs), SF.cubic_mitosis_cost(~inA, vs, es, beta)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(SF.cubic_unified_cost(vs), SF.cubic_mitosis_cost(~inA, vs, es, beta)),
        B.Q.sub(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(beta, flap)),
        SF.cubic_mitosis_exact_laplacian(~inA, vs, es, beta)),
      h_pos))

# THEOREM 2a (PRIME SIZE CEILING — NO n-OBJECT PRIME CAN EXIST BELOW `beta_birth(n) = 3*(n-1)/n`!):
# For ANY loopless graph on `n > 1` vertices and ANY `beta > 0` with `beta * n < 3 * (n - 1)`:
# the minimum-degree singleton cut STRICTLY splits the graph (`Phi_2(cut) < Phi_2(V)`)!
def prime_size_ceiling(~inU: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +n: B.Q, +beta: B.Q,
  +hNgt1: B.Q.lt(B.Q.one(), n),
  +hBeta: B.Q.pos(beta),
  +hDPos: B.Q.pos(Ch.vol_side(~inU, True{}, vs)),
  +hVbPos: B.Q.pos(Ch.vol_side(~inU, False{}, vs)),
  +hLoopless: B.Q.eq(Ch.cut_weight(~inU, es), Ch.vol_side(~inU, True{}, vs)),
  +hMinDeg: B.Q.le(B.Q.mul(n, Ch.vol_side(~inU, True{}, vs)), Ch.vol_total(vs)),
  +hBelowBirth: B.Q.lt(B.Q.mul(beta, n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())))) ->
  B.Q.lt(SF.cubic_mitosis_cost(~inU, vs, es, beta), SF.cubic_unified_cost(vs)):
  +d = Ch.vol_side(~inU, True{}, vs)
  +vb = Ch.vol_side(~inU, False{}, vs)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inU, d, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inU, d, vb, u)), es)
  +hNm1Pos = B.Q.pos_sub_of_lt(B.Q.one(), n, hNgt1)
  +hNormPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(d, vb), B.Q.add(d, vb)), fnorm,
    B.Q.eq_refl(B.Q.zero()), B.Q.eq_sym(fnorm, B.Q.mul(B.Q.mul(d, vb), B.Q.add(d, vb)), Ch.cut_vec_norm_eq(~inU, vs)),
    B.Q.pos_mul_pos(B.Q.mul(d, vb), B.Q.add(d, vb), B.Q.pos_mul_pos(d, vb, hDPos, hVbPos), B.Q.pos_add_pos(d, vb, hDPos, hVbPos)))
  h_ceil = universal_rayleigh_ceiling(~inU, vs, es, n, hDPos, B.Q.le_of_lt(B.Q.zero(), vb, hVbPos), hLoopless, hMinDeg)
  # Multiply ceiling `(n-1)*flap <= n*fnorm` by `beta > 0`:
  h1 = B.Q.le_rw(
    B.Q.mul(B.Q.mul(B.Q.sub(n, B.Q.one()), flap), beta), B.Q.mul(B.Q.mul(beta, flap), B.Q.sub(n, B.Q.one())),
    B.Q.mul(B.Q.mul(n, fnorm), beta), B.Q.mul(B.Q.mul(beta, n), fnorm),
    R.Ring.q_eq({Con{n, Con{flap, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QSub{R.QV{0}, R.QC{B.Q.one()}}, R.QV{1}}, R.QV{2}},
      R.QMul{R.QMul{R.QV{2}, R.QV{1}}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, {==}),
    R.Ring.q_eq({Con{n, Con{fnorm, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QMul{R.QV{2}, R.QV{0}}, R.QV{1}}, {==}),
    B.Q.le_mul_nonneg(B.Q.mul(B.Q.sub(n, B.Q.one()), flap), B.Q.mul(n, fnorm), beta, h_ceil, B.Q.le_of_lt(B.Q.zero(), beta, hBeta)))
  # Chain with `(beta * n) * fnorm < (3 * (n - 1)) * fnorm == (3 * fnorm) * (n - 1)`:
  h2 = B.Q.lt_rw(
    B.Q.mul(B.Q.mul(beta, n), fnorm), B.Q.mul(B.Q.mul(beta, n), fnorm),
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), fnorm), B.Q.mul(B.Q.mul(B.Q.three(), fnorm), B.Q.sub(n, B.Q.one())),
    B.Q.eq_refl(B.Q.mul(B.Q.mul(beta, n), fnorm)),
    R.Ring.q_eq({Con{n, Con{fnorm, Nil{}}} : R.QEnv()},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, R.QV{1}},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, {==}),
    CM.q_lt_mul_pos_r(fnorm, B.Q.mul(beta, n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), hNormPos, hBelowBirth))
  h_ray = Ch.q_lt_cancel_pos(B.Q.mul(beta, flap), B.Q.mul(B.Q.three(), fnorm), B.Q.sub(n, B.Q.one()), hNm1Pos,
    B.Q.le_lt_trans(B.Q.mul(B.Q.mul(beta, flap), B.Q.sub(n, B.Q.one())), B.Q.mul(B.Q.mul(beta, n), fnorm),
      B.Q.mul(B.Q.mul(B.Q.three(), fnorm), B.Q.sub(n, B.Q.one())), h1, h2))
  cubic_split_beats_unified_of_rayleigh(~inU, vs, es, beta, h_ray)

# THEOREM 2b (EXACT PRIMALITY OF THE COMPLETE CATEGORY K_n AT `beta >= 3*(n-1)/n`!):
# On the complete graph K_n (every edge weight `w0 > 0`), EVERY cut of `k` vs `n - k` vertices has:
#   `va = k*(n-1)*w0`, `vb = (n-k)*(n-1)*w0`, `cw = k*(n-k)*w0`,
#   and satisfies `(n - 1) * ((va+vb)^2 * cw) == n * (va * vb * (va+vb))` IDENTICALLY!
def kn_exact_rayleigh(+n: B.Q, +k: B.Q, +w0: B.Q) ->
  B.Q.eq(
    B.Q.mul(B.Q.sub(n, B.Q.one()),
      B.Q.mul(B.Q.sq(B.Q.add(B.Q.mul(B.Q.mul(k, B.Q.sub(n, B.Q.one())), w0), B.Q.mul(B.Q.mul(B.Q.sub(n, k), B.Q.sub(n, B.Q.one())), w0))),
              B.Q.mul(B.Q.mul(k, B.Q.sub(n, k)), w0))),
    B.Q.mul(n,
      B.Q.mul(B.Q.mul(B.Q.mul(B.Q.mul(k, B.Q.sub(n, B.Q.one())), w0), B.Q.mul(B.Q.mul(B.Q.sub(n, k), B.Q.sub(n, B.Q.one())), w0)),
              B.Q.add(B.Q.mul(B.Q.mul(k, B.Q.sub(n, B.Q.one())), w0), B.Q.mul(B.Q.mul(B.Q.sub(n, k), B.Q.sub(n, B.Q.one())), w0))))):
  +en = {R.QV{0} : R.QExpr}
  +ek = {R.QV{1} : R.QExpr}
  +ew = {R.QV{2} : R.QExpr}
  +en1 = {R.QSub{en, R.QC{B.Q.one()}} : R.QExpr}
  +eva = {R.QMul{R.QMul{ek, en1}, ew} : R.QExpr}
  +evb = {R.QMul{R.QMul{R.QSub{en, ek}, en1}, ew} : R.QExpr}
  +ev = {R.QAdd{eva, evb} : R.QExpr}
  +ecw = {R.QMul{R.QMul{ek, R.QSub{en, ek}}, ew} : R.QExpr}
  R.Ring.q_eq({Con{n, Con{k, Con{w0, Nil{}}}} : R.QEnv()},
    R.QMul{en1, R.QMul{R.QExpr.sq(ev), ecw}},
    R.QMul{en, R.QMul{R.QMul{eva, evb}, ev}}, {==})

# Hence for EVERY `beta` at or above birth (`3*(n-1) <= beta*n`), `K_n` is UNCUTTABLE on EVERY cut!
def kn_is_prime_at_birth(+n: B.Q, +k: B.Q, +w0: B.Q, +beta: B.Q,
  +hNgt1: B.Q.lt(B.Q.one(), n), +hKnn: B.Q.nonneg(k), +hKleN: B.Q.le(k, n), +hW0: B.Q.nonneg(w0),
  +hAtBirth: B.Q.le(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.mul(beta, n))) ->
  B.Q.le(
    MP.q_cube(B.Q.add(B.Q.mul(B.Q.mul(k, B.Q.sub(n, B.Q.one())), w0), B.Q.mul(B.Q.mul(B.Q.sub(n, k), B.Q.sub(n, B.Q.one())), w0))),
    SF.cubic_energy(B.Q.mul(B.Q.mul(k, B.Q.sub(n, B.Q.one())), w0), B.Q.mul(B.Q.mul(B.Q.sub(n, k), B.Q.sub(n, B.Q.one())), w0),
      B.Q.mul(B.Q.mul(k, B.Q.sub(n, k)), w0), beta)):
  +n1 = B.Q.sub(n, B.Q.one())
  +va = B.Q.mul(B.Q.mul(k, n1), w0)
  +vb = B.Q.mul(B.Q.mul(B.Q.sub(n, k), n1), w0)
  +v = B.Q.add(va, vb)
  +cw = B.Q.mul(B.Q.mul(k, B.Q.sub(n, k)), w0)
  +fn = B.Q.mul(B.Q.mul(va, vb), v)
  +fl = B.Q.mul(B.Q.sq(v), cw)
  +hN1Pos = B.Q.pos_sub_of_lt(B.Q.one(), n, hNgt1)
  +h_va_nn = B.Q.mul_nonneg(B.Q.mul(k, n1), w0, B.Q.mul_nonneg(k, n1, hKnn, B.Q.le_of_lt(B.Q.zero(), n1, hN1Pos)), hW0)
  +h_vb_nn = B.Q.mul_nonneg(B.Q.mul(B.Q.sub(n, k), n1), w0, B.Q.mul_nonneg(B.Q.sub(n, k), n1, B.Q.nonneg_sub_of_le(k, n, hKleN), B.Q.le_of_lt(B.Q.zero(), n1, hN1Pos)), hW0)
  h_fn_nn = B.Q.mul_nonneg(B.Q.mul(va, vb), v, B.Q.mul_nonneg(va, vb, h_va_nn, h_vb_nn),
    B.Q.le_rw(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), v, v, {==}, B.Q.eq_refl(v), B.Q.le_add_le(B.Q.zero(), va, B.Q.zero(), vb, h_va_nn, h_vb_nn)))
  # `(3*fn)*n1 == (3*n1)*fn <= (beta*n)*fn == beta*(n*fn) == beta*(n1*fl) == (beta*fl)*n1`!
  h_step1 = B.Q.le_mul_nonneg(B.Q.mul(B.Q.three(), n1), B.Q.mul(beta, n), fn, hAtBirth, h_fn_nn)
  h_kn = kn_exact_rayleigh(n, k, w0)
  +env = {Con{n, Con{n1, Con{beta, Con{fn, Con{fl, Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QV{2}, R.QMul{R.QV{1}, R.QV{4}}, R.QMul{R.QV{0}, R.QV{3}}, h_kn}, Nil{}} : List<&2, R.EqHyp<env>>}
  h_rhs_eq = R.Ring.q_eq_ideal(env, R.QMul{R.QMul{R.QV{2}, R.QV{4}}, R.QV{1}}, R.QMul{R.QMul{R.QV{2}, R.QV{0}}, R.QV{3}}, hs, {==})
  h_3_le_b = Ch.q_le_cancel_pos(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta, fl), n1, hN1Pos,
    B.Q.le_rw(B.Q.mul(B.Q.mul(B.Q.three(), n1), fn), B.Q.mul(B.Q.mul(B.Q.three(), fn), n1),
      B.Q.mul(B.Q.mul(beta, n), fn), B.Q.mul(B.Q.mul(beta, fl), n1),
      R.Ring.q_eq({Con{n1, Con{fn, Nil{}}} : R.QEnv()}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QV{0}}, {==}),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(beta, fl), n1), B.Q.mul(B.Q.mul(beta, n), fn), h_rhs_eq), h_step1))
  B.Q.le_of_nonneg_sub(MP.q_cube(v), SF.cubic_energy(va, vb, cw, beta),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(beta, fl), B.Q.mul(B.Q.three(), fn)),
      B.Q.sub(SF.cubic_energy(va, vb, cw, beta), MP.q_cube(v)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{va, Con{vb, Con{cw, Con{beta, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}},
               R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}}},
        R.QSub{R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
                      R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}},
               R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}}}, {==}),
      B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta, fl), h_3_le_b)))

# THEOREM 2c (COMPLETE-PRIME RIGIDITY — EVERY NON-COMPLETE REGULAR GRAPH BREAKS STRICTLY AT BIRTH!):
# For ANY d-regular loopless weighted graph on `n >= 3` vertices (`d > 0`, `n > 2`) with ANY edge `(u, v)`
# of weight `w_uv` strictly above the uniform complete average (`d < (n - 1) * w_uv`, e.g. ANY unweighted
# simple graph with `w_uv = 1` and `d < n - 1`!):
# The 2-vertex cut `A = {u, v}` (`va = 2*d`, `vb = (n - 2)*d`, `cw = 2*(d - w_uv)`) satisfies:
#   `(n - 1) * (f_A^T L f_A) < n * (f_A^T D f_A)`   STRICTLY!
# Hence at `beta = 3*(n - 1)/n`, EVERY non-complete weighted graph STRICTLY SPLITS!
def regular_pair_cut_identity(+n: B.Q, +d: B.Q, +wuv: B.Q) ->
  B.Q.eq(
    B.Q.sub(
      B.Q.mul(n, B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d)), B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d)))),
      B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sq(B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d))), B.Q.mul(B.Q.two(), B.Q.sub(d, wuv))))),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sq(n), B.Q.sq(d))), B.Q.sub(B.Q.mul(B.Q.sub(n, B.Q.one()), wuv), d))):
  +en = {R.QV{0} : R.QExpr}
  +ed = {R.QV{1} : R.QExpr}
  +ew = {R.QV{2} : R.QExpr}
  +eva = {R.QMul{R.QC{B.Q.two()}, ed} : R.QExpr}
  +evb = {R.QMul{R.QSub{en, R.QC{B.Q.two()}}, ed} : R.QExpr}
  +ev = {R.QAdd{eva, evb} : R.QExpr}
  +ecw = {R.QMul{R.QC{B.Q.two()}, R.QSub{ed, ew}} : R.QExpr}
  R.Ring.q_eq({Con{n, Con{d, Con{wuv, Nil{}}}} : R.QEnv()},
    R.QSub{R.QMul{en, R.QMul{R.QMul{eva, evb}, ev}},
           R.QMul{R.QSub{en, R.QC{B.Q.one()}}, R.QMul{R.QExpr.sq(ev), ecw}}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QExpr.sq(en), R.QExpr.sq(ed)}}, R.QSub{R.QMul{R.QSub{en, R.QC{B.Q.one()}}, ew}, ed}}, {==})

def regular_weighted_non_complete_breaks_strictly(+n: B.Q, +d: B.Q, +wuv: B.Q, +beta: B.Q,
  +hNgt2: B.Q.lt(B.Q.two(), n), +hDPos: B.Q.pos(d), +hBeta: B.Q.pos(beta),
  +hAboveAvg: B.Q.lt(d, B.Q.mul(B.Q.sub(n, B.Q.one()), wuv)),
  +hAtBirth: B.Q.le(B.Q.mul(beta, n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())))) ->
  B.Q.lt(
    SF.cubic_energy(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d), B.Q.mul(B.Q.two(), B.Q.sub(d, wuv)), beta),
    MP.q_cube(B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d)))):
  +va = B.Q.mul(B.Q.two(), d)
  +vb = B.Q.mul(B.Q.sub(n, B.Q.two()), d)
  +v = B.Q.add(va, vb)
  +cw = B.Q.mul(B.Q.two(), B.Q.sub(d, wuv))
  +fn = B.Q.mul(B.Q.mul(va, vb), v)
  +fl = B.Q.mul(B.Q.sq(v), cw)
  +hNPos = SF.q_lt_trans(B.Q.zero(), B.Q.two(), n, B.Q.pos_two(), hNgt2)
  +hN1Pos = B.Q.pos_sub_of_lt(B.Q.one(), n, SF.q_lt_trans(B.Q.one(), B.Q.two(), n, B.Q.lt_of_dec(B.Q.one(), B.Q.two(), {==}), hNgt2))
  +hN2Pos = B.Q.pos_sub_of_lt(B.Q.two(), n, hNgt2)
  +hVaPos = B.Q.pos_mul_pos(B.Q.two(), d, B.Q.pos_two(), hDPos)
  +hVbPos = B.Q.pos_mul_pos(B.Q.sub(n, B.Q.two()), d, hN2Pos, hDPos)
  +hFnPos = B.Q.pos_mul_pos(B.Q.mul(va, vb), v, B.Q.pos_mul_pos(va, vb, hVaPos, hVbPos), B.Q.pos_add_pos(va, vb, hVaPos, hVbPos))
  # Step 1: `(n - 1)*fl < n*fn` strictly from `regular_pair_cut_identity`!
  h_diff_pos = B.Q.pos_mul_pos(
    B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sq(n), B.Q.sq(d))),
    B.Q.sub(B.Q.mul(B.Q.sub(n, B.Q.one()), wuv), d),
    B.Q.pos_mul_pos(B.Q.two(), B.Q.mul(B.Q.sq(n), B.Q.sq(d)), B.Q.pos_two(), B.Q.pos_mul_pos(B.Q.sq(n), B.Q.sq(d), B.Q.pos_sq(n, hNPos), B.Q.pos_sq(d, hDPos))),
    B.Q.pos_sub_of_lt(d, B.Q.mul(B.Q.sub(n, B.Q.one()), wuv), hAboveAvg))
  h_strict = B.Q.lt_of_pos_sub(B.Q.mul(B.Q.sub(n, B.Q.one()), fl), B.Q.mul(n, fn),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sq(n), B.Q.sq(d))), B.Q.sub(B.Q.mul(B.Q.sub(n, B.Q.one()), wuv), d)),
      B.Q.sub(B.Q.mul(n, fn), B.Q.mul(B.Q.sub(n, B.Q.one()), fl)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(B.Q.mul(n, fn), B.Q.mul(B.Q.sub(n, B.Q.one()), fl)),
        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(B.Q.sq(n), B.Q.sq(d))), B.Q.sub(B.Q.mul(B.Q.sub(n, B.Q.one()), wuv), d)),
        regular_pair_cut_identity(n, d, wuv)), h_diff_pos))
  # Step 2: `(beta*fl)*(n-1) < (beta*n)*fn <= (3*fn)*(n-1)` -> `beta*fl < 3*fn`!
  h1 = B.Q.lt_rw(
    B.Q.mul(B.Q.mul(B.Q.sub(n, B.Q.one()), fl), beta), B.Q.mul(B.Q.mul(beta, fl), B.Q.sub(n, B.Q.one())),
    B.Q.mul(B.Q.mul(n, fn), beta), B.Q.mul(B.Q.mul(beta, n), fn),
    R.Ring.q_eq({Con{n, Con{fl, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QSub{R.QV{0}, R.QC{B.Q.one()}}, R.QV{1}}, R.QV{2}},
      R.QMul{R.QMul{R.QV{2}, R.QV{1}}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, {==}),
    R.Ring.q_eq({Con{n, Con{fn, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QMul{R.QV{2}, R.QV{0}}, R.QV{1}}, {==}),
    CM.q_lt_mul_pos_r(beta, B.Q.mul(B.Q.sub(n, B.Q.one()), fl), B.Q.mul(n, fn), hBeta, h_strict))
  h2 = B.Q.le_rw(
    B.Q.mul(B.Q.mul(beta, n), fn), B.Q.mul(B.Q.mul(beta, n), fn),
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), fn), B.Q.mul(B.Q.mul(B.Q.three(), fn), B.Q.sub(n, B.Q.one())),
    B.Q.eq_refl(B.Q.mul(B.Q.mul(beta, n), fn)),
    R.Ring.q_eq({Con{n, Con{fn, Nil{}}} : R.QEnv()},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, R.QV{1}},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, {==}),
    B.Q.le_mul_nonneg(B.Q.mul(beta, n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), fn, hAtBirth, B.Q.le_of_lt(B.Q.zero(), fn, hFnPos)))
  h_ray = Ch.q_lt_cancel_pos(B.Q.mul(beta, fl), B.Q.mul(B.Q.three(), fn), B.Q.sub(n, B.Q.one()), hN1Pos,
    B.Q.lt_le_trans(B.Q.mul(B.Q.mul(beta, fl), B.Q.sub(n, B.Q.one())), B.Q.mul(B.Q.mul(beta, n), fn),
      B.Q.mul(B.Q.mul(B.Q.three(), fn), B.Q.sub(n, B.Q.one())), h1, h2))
  B.Q.lt_of_pos_sub(SF.cubic_energy(va, vb, cw, beta), MP.q_cube(v),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta, fl)),
      B.Q.sub(MP.q_cube(v), SF.cubic_energy(va, vb, cw, beta)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{va, Con{vb, Con{cw, Con{beta, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
               R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
               R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
                      R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}}}, {==}),
      B.Q.pos_sub_of_lt(B.Q.mul(beta, fl), B.Q.mul(B.Q.three(), fn), h_ray)))

# Corollary for unweighted simple graphs (`wuv = 1`, `d < n - 1`):
def regular_unweighted_non_complete_breaks_strictly(+n: B.Q, +d: B.Q, +beta: B.Q,
  +hNgt2: B.Q.lt(B.Q.two(), n), +hDPos: B.Q.pos(d), +hBeta: B.Q.pos(beta),
  +hNonComplete: B.Q.lt(d, B.Q.sub(n, B.Q.one())),
  +hAtBirth: B.Q.le(B.Q.mul(beta, n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())))) ->
  B.Q.lt(
    SF.cubic_energy(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d), B.Q.mul(B.Q.two(), B.Q.sub(d, B.Q.one())), beta),
    MP.q_cube(B.Q.add(B.Q.mul(B.Q.two(), d), B.Q.mul(B.Q.sub(n, B.Q.two()), d)))):
  h_avg = B.Q.lt_rw(d, d, B.Q.sub(n, B.Q.one()), B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.one()),
    B.Q.eq_refl(d), B.Q.eq_sym(B.Q.mul(B.Q.sub(n, B.Q.one()), B.Q.one()), B.Q.sub(n, B.Q.one()), B.Q.mul_one_r(B.Q.sub(n, B.Q.one()))),
    hNonComplete)
  regular_weighted_non_complete_breaks_strictly(n, d, B.Q.one(), beta, hNgt2, hDPos, hBeta, h_avg, hAtBirth)

# Strict Monotonicity of the Forced Prime Birth Sequence: `beta_birth(n) < beta_birth(n + 1) < 3`!
# Cross-multiplied: `3*(n-1)*(n+1) < 3*n*n` (difference is `3 > 0`!) and `3*(n-1) < 3*n`!
def forced_prime_birth_strictly_increasing(+n: B.Q) ->
  B.PAnd<&2, &2,
    B.Q.lt(B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.add(n, B.Q.one())),
           B.Q.mul(B.Q.mul(B.Q.three(), n), n)),
    B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.mul(B.Q.three(), n))>:
  h1 = B.Q.lt_of_pos_sub(B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.add(n, B.Q.one())),
    B.Q.mul(B.Q.mul(B.Q.three(), n), n),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.three(),
      B.Q.sub(B.Q.mul(B.Q.mul(B.Q.three(), n), n), B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.add(n, B.Q.one()))),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{n, Nil{}} : R.QEnv()}, R.QC{B.Q.three()},
        R.QSub{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{0}},
               R.QMul{R.QMul{R.QC{B.Q.three()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, R.QAdd{R.QV{0}, R.QC{B.Q.one()}}}}, {==}),
      B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})))
  h2 = B.Q.lt_of_pos_sub(B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one())), B.Q.mul(B.Q.three(), n),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.three(),
      B.Q.sub(B.Q.mul(B.Q.three(), n), B.Q.mul(B.Q.three(), B.Q.sub(n, B.Q.one()))),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{n, Nil{}} : R.QEnv()}, R.QC{B.Q.three()},
        R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QMul{R.QC{B.Q.three()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}}, {==}),
      B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==})))
  B.AndIntro{h1, h2}

# ----------------------------------------------------------------------------
# 3. Quasi-Prime Renormalization Law & Two-Scale Existence!
#    `R_G(f_S) == (gamma / (1 + gamma)) * R_H(f_S)` for EVERY atom-respecting cut S!
# ----------------------------------------------------------------------------

# THEOREM 3a (EXACT QUOTIENT RAYLEIGH RENORMALIZATION IDENTITY):
# If an atom-respecting cut `S` has G-volumes `(va, vb)` and quotient H-volumes `(ha, hb)`
# related by uniform coupling `gamma * va == (1 + gamma) * ha` and `gamma * vb == (1 + gamma) * hb`,
# then for ANY spectral gap bound `muH * (ha*hb*(ha+hb)) <= (ha+hb)^2 * cw` on the quotient meta-graph H:
#   `gamma * muH * (va*vb*(va+vb)) <= (1 + gamma) * ((va+vb)^2 * cw)`!
# (i.e., `R_G(f_S) >= (gamma / (1 + gamma)) * muH` with ZERO approximation!)
def quotient_rayleigh_renormalization(+gamma: B.Q, +muH: B.Q, +va: B.Q, +vb: B.Q, +ha: B.Q, +hb: B.Q, +cw: B.Q,
  +hGamma: B.Q.pos(gamma),
  +hScaleA: B.Q.eq(B.Q.mul(gamma, va), B.Q.mul(B.Q.add(B.Q.one(), gamma), ha)),
  +hScaleB: B.Q.eq(B.Q.mul(gamma, vb), B.Q.mul(B.Q.add(B.Q.one(), gamma), hb)),
  hGapH: B.Q.le(B.Q.mul(muH, B.Q.mul(B.Q.mul(ha, hb), B.Q.add(ha, hb))), B.Q.mul(B.Q.sq(B.Q.add(ha, hb)), cw))) ->
  B.Q.le(
    B.Q.mul(B.Q.mul(gamma, muH), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb))),
    B.Q.mul(B.Q.add(B.Q.one(), gamma), B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw))):
  +g1 = B.Q.add(B.Q.one(), gamma)
  +hG1Pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
  +g1_3 = MP.q_cube(g1)
  +hG1_3_nn = B.Q.le_of_lt(B.Q.zero(), g1_3, B.Q.pos_mul_pos(g1, B.Q.sq(g1), hG1Pos, B.Q.pos_sq(g1, hG1Pos)))
  # Multiply H-bound by `(1 + gamma)^3 >= 0`!
  h_scaled = B.Q.le_mul_nonneg(B.Q.mul(muH, B.Q.mul(B.Q.mul(ha, hb), B.Q.add(ha, hb))),
    B.Q.mul(B.Q.sq(B.Q.add(ha, hb)), cw), g1_3, hGapH, hG1_3_nn)
  # Bridge LHS: `muH * (ha*hb*(ha+hb)) * g1^3 == (gamma * muH * va*vb*(va+vb)) * gamma^2`
  # and RHS: `(ha+hb)^2 * cw * g1^3 == (g1 * (va+vb)^2 * cw) * gamma^2`!
  +h_ab = B.Q.eq_trans(B.Q.mul(gamma, B.Q.add(va, vb)), B.Q.add(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)),
    B.Q.mul(g1, B.Q.add(ha, hb)),
    R.Ring.q_eq({Con{gamma, Con{va, Con{vb, Nil{}}}} : R.QEnv()},
      R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, {==}),
    B.Q.eq_trans(B.Q.add(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)), B.Q.add(B.Q.mul(g1, ha), B.Q.mul(g1, hb)),
      B.Q.mul(g1, B.Q.add(ha, hb)),
      B.Q.add_congr(B.Q.mul(gamma, va), B.Q.mul(g1, ha), B.Q.mul(gamma, vb), B.Q.mul(g1, hb), hScaleA, hScaleB),
      R.Ring.q_eq({Con{g1, Con{ha, Con{hb, Nil{}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, {==})))
  +h_prod3 = B.Q.mul_congr(
    B.Q.mul(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)), B.Q.mul(B.Q.mul(g1, ha), B.Q.mul(g1, hb)),
    B.Q.mul(gamma, B.Q.add(va, vb)), B.Q.mul(g1, B.Q.add(ha, hb)),
    B.Q.mul_congr(B.Q.mul(gamma, va), B.Q.mul(g1, ha), B.Q.mul(gamma, vb), B.Q.mul(g1, hb), hScaleA, hScaleB),
    h_ab)
  +h_sq2 = B.Q.mul_congr(B.Q.mul(gamma, B.Q.add(va, vb)), B.Q.mul(g1, B.Q.add(ha, hb)),
    B.Q.mul(gamma, B.Q.add(va, vb)), B.Q.mul(g1, B.Q.add(ha, hb)), h_ab, h_ab)
  +envL = {Con{gamma, Con{g1, Con{muH, Con{va, Con{vb, Con{ha, Con{hb, Nil{}}}}}}}} : R.QEnv()}
  +hsL = {Con{R.EqHyp{R.QV{2},
    R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{0}, R.QV{4}}}, R.QMul{R.QV{0}, R.QAdd{R.QV{3}, R.QV{4}}}},
    R.QMul{R.QMul{R.QMul{R.QV{1}, R.QV{5}}, R.QMul{R.QV{1}, R.QV{6}}}, R.QMul{R.QV{1}, R.QAdd{R.QV{5}, R.QV{6}}}},
    h_prod3}, Nil{}} : List<&2, R.EqHyp<envL>>}
  h_lhs_eq = R.Ring.q_eq_ideal(envL,
    R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QMul{R.QV{3}, R.QV{4}}, R.QAdd{R.QV{3}, R.QV{4}}}}, R.QExpr.sq(R.QV{0})},
    R.QMul{R.QMul{R.QV{2}, R.QMul{R.QMul{R.QV{5}, R.QV{6}}, R.QAdd{R.QV{5}, R.QV{6}}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
    hsL, {==})
  +envR = {Con{gamma, Con{g1, Con{cw, Con{va, Con{vb, Con{ha, Con{hb, Nil{}}}}}}}} : R.QEnv()}
  +hsR = {Con{R.EqHyp{R.QMul{R.QV{1}, R.QV{2}},
    R.QExpr.sq(R.QMul{R.QV{0}, R.QAdd{R.QV{3}, R.QV{4}}}),
    R.QExpr.sq(R.QMul{R.QV{1}, R.QAdd{R.QV{5}, R.QV{6}}}),
    h_sq2}, Nil{}} : List<&2, R.EqHyp<envR>>}
  h_rhs_eq = R.Ring.q_eq_ideal(envR,
    R.QMul{R.QMul{R.QV{1}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{3}, R.QV{4}}), R.QV{2}}}, R.QExpr.sq(R.QV{0})},
    R.QMul{R.QMul{R.QExpr.sq(R.QAdd{R.QV{5}, R.QV{6}}), R.QV{2}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
    hsR, {==})
  Ch.q_le_cancel_pos(
    B.Q.mul(B.Q.mul(gamma, muH), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb))),
    B.Q.mul(g1, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)),
    B.Q.sq(gamma), B.Q.pos_sq(gamma, hGamma),
    B.Q.le_rw(
      B.Q.mul(B.Q.mul(muH, B.Q.mul(B.Q.mul(ha, hb), B.Q.add(ha, hb))), g1_3),
      B.Q.mul(B.Q.mul(B.Q.mul(gamma, muH), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb))), B.Q.sq(gamma)),
      B.Q.mul(B.Q.mul(B.Q.sq(B.Q.add(ha, hb)), cw), g1_3),
      B.Q.mul(B.Q.mul(g1, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.sq(gamma)),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(B.Q.mul(gamma, muH), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb))), B.Q.sq(gamma)),
        B.Q.mul(B.Q.mul(muH, B.Q.mul(B.Q.mul(ha, hb), B.Q.add(ha, hb))), g1_3), h_lhs_eq),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(g1, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.sq(gamma)),
        B.Q.mul(B.Q.mul(B.Q.sq(B.Q.add(ha, hb)), cw), g1_3), h_rhs_eq),
      h_scaled))

# THEOREM 3b (COARSE-SCALE QUASI-PRIME STABILITY FOR EVERY ATOM-RESPECTING CUT!):
# At any coarse scale `beta2 > 0` satisfying `3*(1 + gamma) <= beta2 * gamma * muH`:
# EVERY atom-respecting cut `S` of the meta-category H satisfies `Phi_2(G) <= Phi_2(S, Sbar)`!
def quasiprime_coarse_atom_respecting_stable(+gamma: B.Q, +muH: B.Q, +beta2: B.Q,
  +va: B.Q, +vb: B.Q, +ha: B.Q, +hb: B.Q, +cw: B.Q,
  +hGamma: B.Q.pos(gamma), +hBeta2: B.Q.pos(beta2), +hVaNN: B.Q.nonneg(va), +hVbNN: B.Q.nonneg(vb),
  +hScaleA: B.Q.eq(B.Q.mul(gamma, va), B.Q.mul(B.Q.add(B.Q.one(), gamma), ha)),
  +hScaleB: B.Q.eq(B.Q.mul(gamma, vb), B.Q.mul(B.Q.add(B.Q.one(), gamma), hb)),
  hGapH: B.Q.le(B.Q.mul(muH, B.Q.mul(B.Q.mul(ha, hb), B.Q.add(ha, hb))), B.Q.mul(B.Q.sq(B.Q.add(ha, hb)), cw)),
  +hCoarse: B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), gamma)), B.Q.mul(beta2, B.Q.mul(gamma, muH)))) ->
  B.Q.le(MP.q_cube(B.Q.add(va, vb)), SF.cubic_energy(va, vb, cw, beta2)):
  +g1 = B.Q.add(B.Q.one(), gamma)
  +hG1Pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
  +v = B.Q.add(va, vb)
  +fn = B.Q.mul(B.Q.mul(va, vb), v)
  +fl = B.Q.mul(B.Q.sq(v), cw)
  h_fn_nn = B.Q.mul_nonneg(B.Q.mul(va, vb), v, B.Q.mul_nonneg(va, vb, hVaNN, hVbNN),
    B.Q.le_rw(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), v, v, {==}, B.Q.eq_refl(v), B.Q.le_add_le(B.Q.zero(), va, B.Q.zero(), vb, hVaNN, hVbNN)))
  h_ren = quotient_rayleigh_renormalization(gamma, muH, va, vb, ha, hb, cw, hGamma, hScaleA, hScaleB, hGapH)
  # `(3*fn)*g1 == (3*g1)*fn <= (beta2*(gamma*muH))*fn == (gamma*muH*fn)*beta2 <= (g1*fl)*beta2 == (beta2*fl)*g1`!
  h1 = B.Q.le_mul_nonneg(B.Q.mul(B.Q.three(), g1), B.Q.mul(beta2, B.Q.mul(gamma, muH)), fn, hCoarse, h_fn_nn)
  h2 = B.Q.le_mul_nonneg(B.Q.mul(B.Q.mul(gamma, muH), fn), B.Q.mul(g1, fl), beta2, h_ren, B.Q.le_of_lt(B.Q.zero(), beta2, hBeta2))
  h2_rw = B.Q.le_rw(B.Q.mul(B.Q.mul(B.Q.mul(gamma, muH), fn), beta2), B.Q.mul(B.Q.mul(beta2, B.Q.mul(gamma, muH)), fn),
    B.Q.mul(B.Q.mul(g1, fl), beta2), B.Q.mul(B.Q.mul(beta2, fl), g1),
    R.Ring.q_eq({Con{beta2, Con{gamma, Con{muH, Con{fn, Nil{}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}}, R.QV{0}},
      R.QMul{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QV{3}}, {==}),
    R.Ring.q_eq({Con{beta2, Con{g1, Con{fl, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{0}}, R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}}, {==}), h2)
  h_3_le_b = Ch.q_le_cancel_pos(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta2, fl), g1, hG1Pos,
    B.Q.le_rw(B.Q.mul(B.Q.mul(B.Q.three(), g1), fn), B.Q.mul(B.Q.mul(B.Q.three(), fn), g1),
      B.Q.mul(B.Q.mul(beta2, fl), g1), B.Q.mul(B.Q.mul(beta2, fl), g1),
      R.Ring.q_eq({Con{g1, Con{fn, Nil{}}} : R.QEnv()}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{1}}, R.QV{0}}, {==}),
      B.Q.eq_refl(B.Q.mul(B.Q.mul(beta2, fl), g1)),
      B.Q.le_trans(B.Q.mul(B.Q.mul(B.Q.three(), g1), fn), B.Q.mul(B.Q.mul(beta2, B.Q.mul(gamma, muH)), fn),
        B.Q.mul(B.Q.mul(beta2, fl), g1), h1, h2_rw)))
  B.Q.le_of_nonneg_sub(MP.q_cube(v), SF.cubic_energy(va, vb, cw, beta2),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(beta2, fl), B.Q.mul(B.Q.three(), fn)),
      B.Q.sub(SF.cubic_energy(va, vb, cw, beta2), MP.q_cube(v)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{va, Con{vb, Con{cw, Con{beta2, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}},
               R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}}},
        R.QSub{R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
                      R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}},
               R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}}}, {==}),
      B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta2, fl), h_3_le_b)))

# THEOREM 3c (TWO-SCALE QUASI-PRIME EXISTENCE THEOREM!):
# For ANY internal expander gap `mu_in`, coupling `gamma > 0` satisfying `mu_in > 2*gamma*(1+gamma)*(2+gamma)`,
# and ANY loopless meta-expander gap `0 < muH <= 2`:
# CONSTRUCTIVELY witnesses TWO scales `0 < beta1 < beta2` such that:
#   - At fine scale `beta1`: Atom Un-Crossing AND Composite Union Reducibility BOTH hold
#     (so G uniquely factors into its prime atoms `{P_1, ..., P_m}`!),
#   - At coarse scale `beta2`: Atom Un-Crossing STILL holds strictly AND Coarse Meta-Primality
#     `3*(1+gamma) <= beta2 * gamma * muH` holds (so NO atom-respecting OR atom-slicing cut can split G)!
def quasiprime_two_scale.go(+mu_in: B.Q, +gamma: B.Q, +muH: B.Q,
  +hGamma: B.Q.pos(gamma), +hMuHPos: B.Q.pos(muH), +hMuHLe2: B.Q.le(muH, B.Q.two()),
  wFine: B.PEx<&2, &2, B.Q, beta1 =>
    B.PAnd<&2, &2, B.Q.pos(beta1),
      B.PAnd<&2, &2,
        B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
               B.Q.mul(beta1, B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
        B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta1), gamma), B.Q.three())>>>,
  wDen: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), B.Q.mul(gamma, muH))>) ->
  B.PEx<&2, &2, B.Q, beta1 =>
    B.PEx<&2, &2, B.Q, beta2 =>
      B.PAnd<&2, &2, B.Q.lt(beta1, beta2),
        B.PAnd<&2, &2,
          B.PAnd<&2, &2,
            B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
                   B.Q.mul(beta1, B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
            B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta1), gamma), B.Q.three())>,
          B.PAnd<&2, &2,
            B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
                   B.Q.mul(beta2, B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
            B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), gamma)), B.Q.mul(beta2, B.Q.mul(gamma, muH)))>>>>>:
  match wFine wDen:
    case B.ExIntro{+b1, B.AndIntro{+hb1Pos, B.AndIntro{+hUnc1, +hRed1}}} B.ExIntro{+pGM, +hGM_eq}:
      +g1 = B.Q.add(B.Q.one(), gamma)
      +gm = B.Q.mul(gamma, muH)
      +d = B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))
      +b2 = B.Q.div_posq(B.Q.mul(B.Q.three(), g1), pGM)
      +hGMPos = B.Q.pos_mul_pos(gamma, muH, hGamma, hMuHPos)
      +hG1Pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
      # Exact cancellation: `b2 * (gamma * muH) == 3 * (1 + gamma)`!
      +h_b2_gm = B.Q.eq_trans(B.Q.mul(b2, gm), B.Q.mul(B.Q.of_posq(pGM), b2), B.Q.mul(B.Q.three(), g1),
        B.Q.eq_trans(B.Q.mul(b2, gm), B.Q.mul(gm, b2), B.Q.mul(B.Q.of_posq(pGM), b2),
          B.Q.mul_comm(b2, gm), B.Q.mul_congr(gm, B.Q.of_posq(pGM), b2, b2, B.Q.eq_sym(B.Q.of_posq(pGM), gm, hGM_eq), B.Q.eq_refl(b2))),
        B.Q.div_posq_cancel_left(pGM, B.Q.mul(B.Q.three(), g1)))
      # Prove `b1 < b2` via `b1 * (gamma * muH) <= 2*b1*gamma < 3 < 3*(1+gamma) == b2*(gamma*muH)`!
      h_b1gm_le = B.Q.le_rw(B.Q.mul(muH, B.Q.mul(b1, gamma)), B.Q.mul(b1, gm),
        B.Q.mul(B.Q.two(), B.Q.mul(b1, gamma)), B.Q.mul(B.Q.mul(B.Q.two(), b1), gamma),
        R.Ring.q_eq({Con{b1, Con{gamma, Con{muH, Nil{}}}} : R.QEnv()},
          R.QMul{R.QV{2}, R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, {==}),
        R.Ring.q_eq({Con{b1, Con{gamma, Nil{}}} : R.QEnv()},
          R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, {==}),
        B.Q.le_mul_nonneg(muH, B.Q.two(), B.Q.mul(b1, gamma), hMuHLe2, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(b1, gamma), B.Q.pos_mul_pos(b1, gamma, hb1Pos, hGamma))))
      h_3_lt_3g1 = B.Q.lt_rw(B.Q.mul(B.Q.three(), B.Q.one()), B.Q.three(), B.Q.mul(B.Q.three(), g1), B.Q.mul(B.Q.three(), g1),
        B.Q.mul_one_r(B.Q.three()), B.Q.eq_refl(B.Q.mul(B.Q.three(), g1)),
        CM.q_lt_mul_pos_l(B.Q.three(), B.Q.one(), g1, B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), B.Q.lt_add_pos_r(B.Q.one(), gamma, hGamma)))
      +h_b1_lt_b2 = Ch.q_lt_cancel_pos(b1, b2, gm, hGMPos,
        B.Q.lt_rw(B.Q.mul(b1, gm), B.Q.mul(b1, gm), B.Q.mul(B.Q.three(), g1), B.Q.mul(b2, gm),
          B.Q.eq_refl(B.Q.mul(b1, gm)), B.Q.eq_sym(B.Q.mul(b2, gm), B.Q.mul(B.Q.three(), g1), h_b2_gm),
          SF.q_lt_trans(B.Q.mul(b1, gm), B.Q.three(), B.Q.mul(B.Q.three(), g1),
            B.Q.le_lt_trans(B.Q.mul(b1, gm), B.Q.mul(B.Q.mul(B.Q.two(), b1), gamma), B.Q.three(), h_b1gm_le, hRed1), h_3_lt_3g1)))
      # Because `0 < 3*g1^2 < b1*d` and `b1 > 0`, we have `d > 0`, hence `b1*d < b2*d` -> Un-Crossing STILL holds at `b2`!
      h_b1d_pos = SF.q_lt_trans(B.Q.zero(), B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(b1, d),
        B.Q.pos_mul_pos(B.Q.three(), B.Q.sq(g1), B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), B.Q.pos_sq(g1, hG1Pos)), hUnc1)
      h_d_pos = Ch.q_lt_cancel_pos(B.Q.zero(), d, b1, hb1Pos,
        B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), b1), B.Q.mul(b1, d), B.Q.mul(d, b1),
          B.Q.eq_sym(B.Q.mul(B.Q.zero(), b1), B.Q.zero(), B.Q.mul_zero_l(b1)), B.Q.mul_comm(b1, d), h_b1d_pos))
      h_unc2 = SF.q_lt_trans(B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(b1, d), B.Q.mul(b2, d),
        hUnc1, CM.q_lt_mul_pos_r(d, b1, b2, h_d_pos, h_b1_lt_b2))
      h_coarse2 = B.Q.le_of_eq(B.Q.mul(B.Q.three(), g1), B.Q.mul(b2, gm), B.Q.eq_sym(B.Q.mul(b2, gm), B.Q.mul(B.Q.three(), g1), h_b2_gm))
      B.ExIntro{b1, B.ExIntro{b2, B.AndIntro{h_b1_lt_b2, B.AndIntro{B.AndIntro{hUnc1, hRed1}, B.AndIntro{h_unc2, h_coarse2}}}}}

def quasiprime_two_scale_existence(+mu_in: B.Q, +gamma: B.Q, +muH: B.Q,
  +hGamma: B.Q.pos(gamma), +hMuHPos: B.Q.pos(muH), +hMuHLe2: B.Q.le(muH, B.Q.two()),
  +hPhase: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma)), B.Q.add(B.Q.two(), gamma)), mu_in)) ->
  B.PEx<&2, &2, B.Q, beta1 =>
    B.PEx<&2, &2, B.Q, beta2 =>
      B.PAnd<&2, &2, B.Q.lt(beta1, beta2),
        B.PAnd<&2, &2,
          B.PAnd<&2, &2,
            B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
                   B.Q.mul(beta1, B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
            B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta1), gamma), B.Q.three())>,
          B.PAnd<&2, &2,
            B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
                   B.Q.mul(beta2, B.Q.sub(mu_in, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
            B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), gamma)), B.Q.mul(beta2, B.Q.mul(gamma, muH)))>>>>>:
  quasiprime_two_scale.go(mu_in, gamma, muH, hGamma, hMuHPos, hMuHLe2,
    SF.spectral_factorization_phase_boundary(mu_in, gamma, hGamma, hPhase),
    B.Q.pos_of_qpos(B.Q.mul(gamma, muH), B.Q.pos_mul_pos(gamma, muH, hGamma, hMuHPos)))

# ----------------------------------------------------------------------------
# 4. Forced Quasi-Prime Birth Order & Infinite Scale-Separated Tower!
#    `K_2[P] < K_3[P] < K_4[P] < ... -> 3*(1+gamma)/gamma`
#    and Level-L accumulation point `3 * ((1+gamma)/gamma)^L`!
# ----------------------------------------------------------------------------

# THEOREM 4a (QUASI-PRIME SIZE CEILING):
# No level-2 composite of `m > 1` equal-volume primes (coupled at ratio `gamma > 0` along a
# loopless meta-category H) can lock into a quasi-prime below `beta_birth^(2)(m) = 3*(1+gamma)*(m-1)/(gamma*m)`!
# For ANY `beta > 0` with `beta * gamma * m < 3*(1+gamma)*(m-1)`, the minimum-degree atom cut STRICTLY splits G!
def quasiprime_size_ceiling(+m: B.Q, +gamma: B.Q, +beta: B.Q, +va: B.Q, +vb: B.Q, +ha: B.Q, +hb: B.Q,
  +hMgt1: B.Q.lt(B.Q.one(), m), +hGamma: B.Q.pos(gamma), +hBeta: B.Q.pos(beta),
  +hHaPos: B.Q.pos(ha), +hHbPos: B.Q.pos(hb),
  +hScaleA: B.Q.eq(B.Q.mul(gamma, va), B.Q.mul(B.Q.add(B.Q.one(), gamma), ha)),
  +hScaleB: B.Q.eq(B.Q.mul(gamma, vb), B.Q.mul(B.Q.add(B.Q.one(), gamma), hb)),
  +hMinMeta: B.Q.le(B.Q.mul(m, ha), B.Q.add(ha, hb)),
  +hBelowBirth2: B.Q.lt(B.Q.mul(B.Q.mul(beta, gamma), m), B.Q.mul(B.Q.mul(B.Q.three(), B.Q.add(B.Q.one(), gamma)), B.Q.sub(m, B.Q.one())))) ->
  B.Q.lt(SF.cubic_energy(va, vb, ha, beta), MP.q_cube(B.Q.add(va, vb))):
  +g1 = B.Q.add(B.Q.one(), gamma)
  +m1 = B.Q.sub(m, B.Q.one())
  +hG1Pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
  +hM1Pos = B.Q.pos_sub_of_lt(B.Q.one(), m, hMgt1)
  +hv = B.Q.add(ha, hb)
  +hHvPos = B.Q.pos_add_pos(ha, hb, hHaPos, hHbPos)
  # First, from `m*ha <= ha+hb`, by `singleton_ceiling_identity`: `(m-1)*(hv^2*ha) <= m*(ha*hb*hv)`!
  h_meta_ceil = B.Q.le_of_nonneg_sub(
    B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha)), B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(ha, hv), B.Q.sub(hv, B.Q.mul(m, ha))),
      B.Q.sub(B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)), B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha))),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)), B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha))),
        B.Q.mul(B.Q.mul(ha, hv), B.Q.sub(hv, B.Q.mul(m, ha))), singleton_ceiling_identity(m, ha, hb)),
      B.Q.mul_nonneg(B.Q.mul(ha, hv), B.Q.sub(hv, B.Q.mul(m, ha)),
        B.Q.le_of_lt(B.Q.zero(), B.Q.mul(ha, hv), B.Q.pos_mul_pos(ha, hv, hHaPos, hHvPos)),
        B.Q.nonneg_sub_of_le(B.Q.mul(m, ha), hv, hMinMeta))))
  # Now rescale to G-volumes via exact scaling (`gamma*va == g1*ha`, `gamma*vb == g1*hb`):
  # `(m-1)*g1*(v^2*ha) <= m*gamma*(va*vb*v)`!
  +v = B.Q.add(va, vb)
  +fn = B.Q.mul(B.Q.mul(va, vb), v)
  +fl = B.Q.mul(B.Q.sq(v), ha)
  +hVaPos = Ch.q_lt_cancel_pos(B.Q.zero(), va, gamma, hGamma,
    B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), gamma), B.Q.mul(g1, ha), B.Q.mul(va, gamma),
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), gamma), B.Q.zero(), B.Q.mul_zero_l(gamma)),
      B.Q.eq_trans(B.Q.mul(g1, ha), B.Q.mul(gamma, va), B.Q.mul(va, gamma), B.Q.eq_sym(B.Q.mul(gamma, va), B.Q.mul(g1, ha), hScaleA), B.Q.mul_comm(gamma, va)),
      B.Q.pos_mul_pos(g1, ha, hG1Pos, hHaPos)))
  +hVbPos = Ch.q_lt_cancel_pos(B.Q.zero(), vb, gamma, hGamma,
    B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), gamma), B.Q.mul(g1, hb), B.Q.mul(vb, gamma),
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), gamma), B.Q.zero(), B.Q.mul_zero_l(gamma)),
      B.Q.eq_trans(B.Q.mul(g1, hb), B.Q.mul(gamma, vb), B.Q.mul(vb, gamma), B.Q.eq_sym(B.Q.mul(gamma, vb), B.Q.mul(g1, hb), hScaleB), B.Q.mul_comm(gamma, vb)),
      B.Q.pos_mul_pos(g1, hb, hG1Pos, hHbPos)))
  +hFnPos = B.Q.pos_mul_pos(B.Q.mul(va, vb), v, B.Q.pos_mul_pos(va, vb, hVaPos, hVbPos), B.Q.pos_add_pos(va, vb, hVaPos, hVbPos))
  # Multiply `h_meta_ceil` by `g1^3 > 0`, rewrite to `(m1*g1*fl)*gamma^2 <= (m*gamma*fn)*gamma^2`, cancel `gamma^2`!
  +g1_3 = MP.q_cube(g1)
  h_sc = B.Q.le_mul_nonneg(B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha)), B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)), g1_3, h_meta_ceil,
    B.Q.le_of_lt(B.Q.zero(), g1_3, B.Q.pos_mul_pos(g1, B.Q.sq(g1), hG1Pos, B.Q.pos_sq(g1, hG1Pos))))
  +h_ab = B.Q.eq_trans(B.Q.mul(gamma, v), B.Q.add(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)), B.Q.mul(g1, hv),
    R.Ring.q_eq({Con{gamma, Con{va, Con{vb, Nil{}}}} : R.QEnv()},
      R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, {==}),
    B.Q.eq_trans(B.Q.add(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)), B.Q.add(B.Q.mul(g1, ha), B.Q.mul(g1, hb)), B.Q.mul(g1, hv),
      B.Q.add_congr(B.Q.mul(gamma, va), B.Q.mul(g1, ha), B.Q.mul(gamma, vb), B.Q.mul(g1, hb), hScaleA, hScaleB),
      R.Ring.q_eq({Con{g1, Con{ha, Con{hb, Nil{}}}} : R.QEnv()},
        R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, R.QMul{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, {==})))
  +h_p3 = B.Q.mul_congr(B.Q.mul(B.Q.mul(gamma, va), B.Q.mul(gamma, vb)), B.Q.mul(B.Q.mul(g1, ha), B.Q.mul(g1, hb)),
    B.Q.mul(gamma, v), B.Q.mul(g1, hv),
    B.Q.mul_congr(B.Q.mul(gamma, va), B.Q.mul(g1, ha), B.Q.mul(gamma, vb), B.Q.mul(g1, hb), hScaleA, hScaleB), h_ab)
  +h_s2 = B.Q.mul_congr(B.Q.mul(gamma, v), B.Q.mul(g1, hv), B.Q.mul(gamma, v), B.Q.mul(g1, hv), h_ab, h_ab)
  +env1 = {Con{gamma, Con{g1, Con{m1, Con{va, Con{vb, Con{ha, Con{hb, Nil{}}}}}}}} : R.QEnv()}
  +hs1 = {Con{R.EqHyp{R.QMul{R.QV{2}, R.QMul{R.QV{1}, R.QV{5}}},
    R.QExpr.sq(R.QMul{R.QV{0}, R.QAdd{R.QV{3}, R.QV{4}}}), R.QExpr.sq(R.QMul{R.QV{1}, R.QAdd{R.QV{5}, R.QV{6}}}), h_s2}, Nil{}} : List<&2, R.EqHyp<env1>>}
  h_L = R.Ring.q_eq_ideal(env1,
    R.QMul{R.QMul{R.QMul{R.QV{2}, R.QV{1}}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{3}, R.QV{4}}), R.QV{5}}}, R.QExpr.sq(R.QV{0})},
    R.QMul{R.QMul{R.QV{2}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{5}, R.QV{6}}), R.QV{5}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}}, hs1, {==})
  +env2 = {Con{gamma, Con{g1, Con{m, Con{va, Con{vb, Con{ha, Con{hb, Nil{}}}}}}}} : R.QEnv()}
  +hs2 = {Con{R.EqHyp{R.QV{2},
    R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{0}, R.QV{4}}}, R.QMul{R.QV{0}, R.QAdd{R.QV{3}, R.QV{4}}}},
    R.QMul{R.QMul{R.QMul{R.QV{1}, R.QV{5}}, R.QMul{R.QV{1}, R.QV{6}}}, R.QMul{R.QV{1}, R.QAdd{R.QV{5}, R.QV{6}}}}, h_p3}, Nil{}} : List<&2, R.EqHyp<env2>>}
  h_R = R.Ring.q_eq_ideal(env2,
    R.QMul{R.QMul{R.QMul{R.QV{2}, R.QV{0}}, R.QMul{R.QMul{R.QV{3}, R.QV{4}}, R.QAdd{R.QV{3}, R.QV{4}}}}, R.QExpr.sq(R.QV{0})},
    R.QMul{R.QMul{R.QV{2}, R.QMul{R.QMul{R.QV{5}, R.QV{6}}, R.QAdd{R.QV{5}, R.QV{6}}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}}, hs2, {==})
  h_g_ceil = Ch.q_le_cancel_pos(B.Q.mul(B.Q.mul(m1, g1), fl), B.Q.mul(B.Q.mul(m, gamma), fn), B.Q.sq(gamma), B.Q.pos_sq(gamma, hGamma),
    B.Q.le_rw(B.Q.mul(B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha)), g1_3), B.Q.mul(B.Q.mul(B.Q.mul(m1, g1), fl), B.Q.sq(gamma)),
      B.Q.mul(B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)), g1_3), B.Q.mul(B.Q.mul(B.Q.mul(m, gamma), fn), B.Q.sq(gamma)),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(B.Q.mul(m1, g1), fl), B.Q.sq(gamma)), B.Q.mul(B.Q.mul(m1, B.Q.mul(B.Q.sq(hv), ha)), g1_3), h_L),
      B.Q.eq_sym(B.Q.mul(B.Q.mul(B.Q.mul(m, gamma), fn), B.Q.sq(gamma)), B.Q.mul(B.Q.mul(m, B.Q.mul(B.Q.mul(ha, hb), hv)), g1_3), h_R), h_sc))
  # Multiply by `beta > 0` and chain with `hBelowBirth2`: `(beta*fl)*(g1*m1) < (3*fn)*(g1*m1)`!
  h_step1 = B.Q.le_rw(
    B.Q.mul(B.Q.mul(B.Q.mul(m1, g1), fl), beta), B.Q.mul(B.Q.mul(beta, fl), B.Q.mul(g1, m1)),
    B.Q.mul(B.Q.mul(B.Q.mul(m, gamma), fn), beta), B.Q.mul(B.Q.mul(B.Q.mul(beta, gamma), m), fn),
    R.Ring.q_eq({Con{m1, Con{g1, Con{fl, Con{beta, Nil{}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QMul{R.QV{3}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{0}}}, {==}),
    R.Ring.q_eq({Con{m, Con{gamma, Con{fn, Con{beta, Nil{}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QV{3}},
      R.QMul{R.QMul{R.QMul{R.QV{3}, R.QV{1}}, R.QV{0}}, R.QV{2}}, {==}),
    B.Q.le_mul_nonneg(B.Q.mul(B.Q.mul(m1, g1), fl), B.Q.mul(B.Q.mul(m, gamma), fn), beta, h_g_ceil, B.Q.le_of_lt(B.Q.zero(), beta, hBeta)))
  h_step2 = B.Q.lt_rw(
    B.Q.mul(B.Q.mul(B.Q.mul(beta, gamma), m), fn), B.Q.mul(B.Q.mul(B.Q.mul(beta, gamma), m), fn),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.three(), g1), m1), fn), B.Q.mul(B.Q.mul(B.Q.three(), fn), B.Q.mul(g1, m1)),
    B.Q.eq_refl(B.Q.mul(B.Q.mul(B.Q.mul(beta, gamma), m), fn)),
    R.Ring.q_eq({Con{g1, Con{m1, Con{fn, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QV{1}}, R.QV{2}},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{1}}}, {==}),
    CM.q_lt_mul_pos_r(fn, B.Q.mul(B.Q.mul(beta, gamma), m), B.Q.mul(B.Q.mul(B.Q.three(), g1), m1), hFnPos, hBelowBirth2))
  h_ray = Ch.q_lt_cancel_pos(B.Q.mul(beta, fl), B.Q.mul(B.Q.three(), fn), B.Q.mul(g1, m1), B.Q.pos_mul_pos(g1, m1, hG1Pos, hM1Pos),
    B.Q.le_lt_trans(B.Q.mul(B.Q.mul(beta, fl), B.Q.mul(g1, m1)), B.Q.mul(B.Q.mul(B.Q.mul(beta, gamma), m), fn),
      B.Q.mul(B.Q.mul(B.Q.three(), fn), B.Q.mul(g1, m1)), h_step1, h_step2))
  B.Q.lt_of_pos_sub(SF.cubic_energy(va, vb, ha, beta), MP.q_cube(v),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(B.Q.three(), fn), B.Q.mul(beta, fl)),
      B.Q.sub(MP.q_cube(v), SF.cubic_energy(va, vb, ha, beta)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{va, Con{vb, Con{ha, Con{beta, Nil{}}}}} : R.QEnv()},
        R.QSub{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
               R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
               R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
                      R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}}}, {==}),
      B.Q.pos_sub_of_lt(B.Q.mul(beta, fl), B.Q.mul(B.Q.three(), fn), h_ray)))

# THEOREM 4b (THE INFINITE SCALE-SEPARATED QUASI-PRIME TOWER!):
# Each renormalization level multiplies the accumulation point by `s = (1 + gamma)/gamma = 1 + 1/gamma > 1`!
# For ANY coupling `gamma > 0` and renormalization multiplier `s` with `gamma * s == 1 + gamma`:
#   1. `1 < s`, so `3 * s^L < 3 * s^(L+1)` STRICTLY at EVERY level L (strictly separated prime epochs!).
#   2. `3 * s^L >= 3 * (1 + L / gamma)` (unbounded tower via Bernoulli!).
def tower_step_strictly_ascending(+gamma: B.Q, +s: B.Q, +L: Nat,
  +hGamma: B.Q.pos(gamma), +hScale: B.Q.eq(B.Q.mul(gamma, s), B.Q.add(B.Q.one(), gamma))) ->
  B.Q.lt(B.Q.mul(B.Q.three(), CM.q_pow(s, L)), B.Q.mul(B.Q.three(), CM.q_pow(s, 1n+L))):
  +h_1_lt_s = Ch.q_lt_cancel_pos(B.Q.one(), s, gamma, hGamma,
    B.Q.lt_rw(gamma, B.Q.mul(B.Q.one(), gamma), B.Q.add(B.Q.one(), gamma), B.Q.mul(s, gamma),
      B.Q.eq_sym(B.Q.mul(B.Q.one(), gamma), gamma, B.Q.mul_one_l(gamma)),
      B.Q.eq_trans(B.Q.add(B.Q.one(), gamma), B.Q.mul(gamma, s), B.Q.mul(s, gamma),
        B.Q.eq_sym(B.Q.mul(gamma, s), B.Q.add(B.Q.one(), gamma), hScale), B.Q.mul_comm(gamma, s)),
      B.Q.lt_rw(B.Q.add(B.Q.zero(), gamma), gamma, B.Q.add(B.Q.one(), gamma), B.Q.add(B.Q.one(), gamma),
        B.Q.add_zero_l(gamma), B.Q.eq_refl(B.Q.add(B.Q.one(), gamma)),
        B.Q.lt_of_pos_sub(B.Q.add(B.Q.zero(), gamma), B.Q.add(B.Q.one(), gamma),
          B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.one(), B.Q.sub(B.Q.add(B.Q.one(), gamma), B.Q.add(B.Q.zero(), gamma)),
            B.Q.eq_refl(B.Q.zero()), R.Ring.q_eq({Con{gamma, Nil{}} : R.QEnv()}, R.QC{B.Q.one()},
              R.QSub{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QAdd{R.QC{B.Q.zero()}, R.QV{0}}}, {==}), B.Q.pos_one())))))
  +hSPos = SF.q_lt_trans(B.Q.zero(), B.Q.one(), s, B.Q.pos_one(), h_1_lt_s)
  +hPowPos = CM.q_pow_pos(s, hSPos, L)
  h_pow_lt = B.Q.lt_rw(B.Q.mul(B.Q.one(), CM.q_pow(s, L)), CM.q_pow(s, L),
    B.Q.mul(s, CM.q_pow(s, L)), B.Q.mul(s, CM.q_pow(s, L)),
    B.Q.mul_one_l(CM.q_pow(s, L)), B.Q.eq_refl(B.Q.mul(s, CM.q_pow(s, L))),
    CM.q_lt_mul_pos_r(CM.q_pow(s, L), B.Q.one(), s, hPowPos, h_1_lt_s))
  CM.q_lt_mul_pos_l(B.Q.three(), CM.q_pow(s, L), CM.q_pow(s, 1n+L), B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), h_pow_lt)

def tower_bernoulli_unbounded(+gamma: B.Q, +s: B.Q, +L: Nat,
  +hGamma: B.Q.pos(gamma), +hScale: B.Q.eq(B.Q.mul(gamma, s), B.Q.add(B.Q.one(), gamma))) ->
  B.Q.le(B.Q.mul(B.Q.three(), B.Q.add(gamma, CM.q_of_nat(L))),
         B.Q.mul(B.Q.mul(B.Q.three(), gamma), CM.q_pow(s, L))):
  # Write `s == 1 + x` where `x = s - 1`, so `gamma * x == 1` (`x > 0`), and by `MP.bernoulli_ge`:
  # `1 + L * x <= (1 + x)^L == s^L` -> multiply by `3*gamma > 0`: `3*(gamma + L) <= 3*gamma*s^L`!
  +x = B.Q.sub(s, B.Q.one())
  +env = {Con{gamma, Con{s, Nil{}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, hScale}, Nil{}} : List<&2, R.EqHyp<env>>}
  +h_gx = R.Ring.q_eq_ideal(env, R.QMul{R.QV{0}, R.QSub{R.QV{1}, R.QC{B.Q.one()}}}, R.QC{B.Q.one()}, hs, {==})
  h_x_pos = Ch.q_lt_cancel_pos(B.Q.zero(), x, gamma, hGamma,
    B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), gamma), B.Q.one(), B.Q.mul(x, gamma),
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), gamma), B.Q.zero(), B.Q.mul_zero_l(gamma)),
      B.Q.eq_trans(B.Q.one(), B.Q.mul(gamma, x), B.Q.mul(x, gamma), B.Q.eq_sym(B.Q.mul(gamma, x), B.Q.one(), h_gx), B.Q.mul_comm(gamma, x)),
      B.Q.pos_one()))
  h_1px_eq_s = R.Ring.q_eq({Con{s, Nil{}} : R.QEnv()}, R.QAdd{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QC{B.Q.one()}}}, R.QV{0}, {==})
  h_bern = B.Q.le_rw(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(L), x)), B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(L), x)),
    CM.q_pow(B.Q.add(B.Q.one(), x), L), CM.q_pow(s, L),
    B.Q.eq_refl(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(L), x))), MP.q_pow_congr_base(B.Q.add(B.Q.one(), x), s, h_1px_eq_s, L),
    MP.bernoulli_ge(x, B.Q.le_of_lt(B.Q.zero(), x, h_x_pos), L))
  +g3 = B.Q.mul(B.Q.three(), gamma)
  h_g3_nn = B.Q.le_of_lt(B.Q.zero(), g3, B.Q.pos_mul_pos(B.Q.three(), gamma, B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), hGamma))
  +envL = {Con{gamma, Con{x, Con{CM.q_of_nat(L), Nil{}}}} : R.QEnv()}
  +hsL = {Con{R.EqHyp{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}, h_gx}, Nil{}} : List<&2, R.EqHyp<envL>>}
  h_lhs_eq = R.Ring.q_eq_ideal(envL,
    R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QMul{R.QV{2}, R.QV{1}}}, R.QMul{R.QC{B.Q.three()}, R.QV{0}}},
    R.QMul{R.QC{B.Q.three()}, R.QAdd{R.QV{0}, R.QV{2}}}, hsL, {==})
  B.Q.le_rw(
    B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(L), x)), g3), B.Q.mul(B.Q.three(), B.Q.add(gamma, CM.q_of_nat(L))),
    B.Q.mul(CM.q_pow(s, L), g3), B.Q.mul(g3, CM.q_pow(s, L)),
    h_lhs_eq, B.Q.mul_comm(CM.q_pow(s, L), g3),
    B.Q.le_mul_nonneg(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(L), x)), CM.q_pow(s, L), g3, h_bern, h_g3_nn))
