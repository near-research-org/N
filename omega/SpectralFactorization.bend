import Base
import ../n/base.bend as B
import ../n/ring.bend as R
import ./CategoryMitosis.bend as CM
import ./MitosisAndProperTime.bend as MP
import ./CheegerMitosis.bend as Ch

# ============================================================================
# Theory of N — Spectral Prime Factorization of Weighted Categories
#               (`omega/SpectralFactorization.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Establishes a new, unified mathematical theory combining spectral graph
# geometry, binary categorical composition, and modular proper time:
#
#   1. Depth-2 Laplacian Rigidity (`cubic_mitosis_exact_laplacian`,
#      `cubic_expander_globally_prime`, `depth_two_unique_exact_binary_laplacian`):
#      For volumetric depth-d mitosis energy `Phi_d(V) = vol(V)^(d+1)`,
#      `d = 2` (binary composition `f o g`) is the UNIQUE depth in all of math
#      that is simultaneously:
#        (a) Binary-mitosis optimal (`b = 2` beats all `b >= 3`; fails at `d = 1`),
#        (b) Balance-free Laplacian-exact (`Phi_2(V) - Phi_2(A, Abar) ==
#            3*(f_A^T D f_A) - beta*(f_A^T L f_A)` for EVERY cut of ANY balance,
#            with ZERO Cheeger factor-of-2 slack; fails strictly for EVERY `d >= 3`!).
#
#   2. Non-Associative Mitosis Curvature (`mitosis_tree_associator`):
#      Summing cubic mitosis over any binary tree `T` produces the exact
#      hierarchical energy `sum vol(C_i)^3 + beta * sum w_e * vol(LCA_T(u,v))^2`.
#      Its 3-block tree associator is:
#        `E_beta((AB)C) - E_beta(A(BC)) == beta * (a*(2v-a)*w_BC - c*(2v-c)*w_AB)`.
#
#   3. Exact Cubic Un-Crossing Theorem on Arbitrary Weighted Graphs
#      (`cubic_uncrossing_exact_identity`, `expander_atom_uncrossing`):
#      For ANY finite weighted graph `(vs, es)` and ANY internal expander block `P`
#      sliced by a cut `A` into `X = P /\ A` and `Y = P /\ Abar`, pushing `X` out
#      (`A_1 = A \ X`) or pulling `Y` in (`A_2 = A \/ Y`) satisfies the exact identity
#        `y*(Phi_2(A_1) - Phi_2(A)) + x*(Phi_2(A_2) - Phi_2(A)) == ...`
#      Whenever `beta*(mu - 2*gamma*(1+gamma)) > 3*(1+gamma)^2`, constructively
#      produces `Phi_2(A_1) < Phi_2(A) \/ Phi_2(A_2) < Phi_2(A)`: NO optimal cut
#      can EVER slice through a prime expander atom!
#
#   4. Cubic Phase Boundary & Unique Spectral Prime Factorization
#      (`union_of_primes_is_reducible`, `spectral_factorization_phase_boundary`,
#      `optimal_mitosis_tree_unique_primes`, `hurwitz_network_unique_factorization`):
#      Whenever `mu > 2*gamma*(1+gamma)*(2+gamma)`, constructs an explicit
#      mitosis penalty `beta > 0` where EVERY optimal binary mitosis tree terminates
#      with the EXACT UNIQUE set of prime expander leaves (Jordan-Holder confluence).
#      Holds for ALL coupled odd Hurwitz prime-shell networks (`mu >= 4/7`) up to
#      `gamma = 1/10` (10% cross-prime leakage) at `beta = 12`!
#
#   5. Sharp Counterexample (`c4_non_unique_prime_factorization`):
#      Exhaustive check over all 16 cuts of `C_4` and all 4 cuts of `K_2` at
#      `beta = 2` proving `C_4` has TWO globally optimal, crossing prime
#      factorizations (`{{0,1},{2,3}}` and `{{0,3},{1,2}}`) into strictly
#      irreducible `K_2` atoms!
#
#   6. Coupled Proper-Time Localization Phase Transition
#      (`coupled_proper_time_sandwich`, `coupled_proper_time_localized`,
#      `coupled_proper_time_thermalizes`):
#      Governed by the EXACT SAME boundary ratio `gamma >= 0`:
#        `1 - k*gamma <= (1 / (1 + gamma))^k <= 1 / (1 + k*gamma)`,
#      separating sub-extensive localization (`k*gamma < 1 - tau`) from extensive
#      global thermalization (`(1 + k*gamma)*tau > 1`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Depth-2 Laplacian Rigidity (Exact Cubic Mitosis Energy)
# ----------------------------------------------------------------------------

def q_three_fourths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.four()}
def q_quarter() -> B.Q: B.Q{B.Z.one(), B.Pos.four()}
def q_sixteen_thirds() -> B.Q: B.Q{B.Z.of_pos(B.Pos.mul(B.Pos.four(), B.Pos.four())), B.Pos.three()}

def cubic_energy(+va: B.Q, +vb: B.Q, +cw: B.Q, +beta: B.Q) -> B.Q:
  B.Q.add(
    B.Q.add(MP.q_cube(va), MP.q_cube(vb)),
    B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)))

def cubic_mitosis_cost(~inA: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q) -> B.Q:
  cubic_energy(Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), Ch.cut_weight(~inA, es), beta)

def cubic_unified_cost(+vs: List<&2, Ch.WVertex>) -> B.Q:
  MP.q_cube(Ch.vol_total(vs))

def q_cube_congr(+a: B.Q, +b: B.Q, +h: B.Q.eq(a, b)) -> B.Q.eq(MP.q_cube(a), MP.q_cube(b)):
  B.Q.mul_congr(a, b, B.Q.mul(a, a), B.Q.mul(b, b), h, B.Q.mul_congr(a, b, a, b, h, h))

def q_lt_trans(+a: B.Q, +b: B.Q, +c: B.Q, hab: B.Q.lt(a, b), hbc: B.Q.lt(b, c)) -> B.Q.lt(a, c):
  B.Q.lt_le_trans(a, b, c, hab, B.Q.le_of_lt(b, c, hbc))

# THEOREM 1a (EXACT BALANCE-FREE LAPLACIAN IDENTITY AT DEPTH d = 2):
# On EVERY finite weighted graph `(vs, es)` and EVERY cut `inA : Nat -> Bool` of ANY balance:
#   `Phi_2(V) - Phi_2(A, Abar) == 3 * (f_A^T D f_A) - beta * (f_A^T L f_A)`!
# Zero Cheeger factor-of-2 loss! Zero balance assumption!
def cubic_mitosis_exact_laplacian(~inA: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(cubic_unified_cost(vs), cubic_mitosis_cost(~inA, vs, es, beta)),
    B.Q.sub(
      B.Q.mul(B.Q.three(), Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), vs)),
      B.Q.mul(beta, Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), es)))):
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +vt = Ch.vol_total(vs)
  +cw = Ch.cut_weight(~inA, es)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  h_vpart = Ch.vol_partition_eq(~inA, vs)
  h_norm = Ch.cut_vec_norm_eq(~inA, vs)
  h_lap = Ch.cut_vec_laplacian_eq(~inA, va, vb, es)
  # First bridge `vt^3 == (va + vb)^3`
  h_vt3 = q_cube_congr(vt, B.Q.add(va, vb), B.Q.eq_sym(B.Q.add(va, vb), vt, h_vpart))
  # Ring ideal in `[va, vb, cw, beta, vt^3, fnorm, flap]`:
  #   vt^3 - (va^3 + vb^3 + beta*(va+vb)^2*cw) == 3*fnorm - beta*flap
  #   using:
  #     vt^3 - (va+vb)^3 = 0  (coeff +1)
  #     fnorm - va*vb*(va+vb) = 0  (coeff -3)
  #     flap - (va+vb)^2*cw = 0  (coeff +beta)
  +env = {Con{va, Con{vb, Con{cw, Con{beta, Con{MP.q_cube(vt), Con{fnorm, Con{flap, Nil{}}}}}}}} : R.QEnv()}
  +e_va3 = {R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}} : R.QExpr}
  +e_vb3 = {R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}} : R.QExpr}
  +e_vab = {R.QAdd{R.QV{0}, R.QV{1}} : R.QExpr}
  +e_vab3 = {R.QMul{e_vab, R.QMul{e_vab, e_vab}} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, e_vab3, h_vt3},
         Con{R.EqHyp{R.QC{B.Q.neg(B.Q.three())}, R.QV{5}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, e_vab}, h_norm},
         Con{R.EqHyp{R.QV{3}, R.QV{6}, R.QMul{R.QExpr.sq(e_vab), R.QV{2}}, h_lap}, Nil{}}}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env,
    R.QSub{R.QV{4}, R.QAdd{R.QAdd{e_va3, e_vb3}, R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(e_vab), R.QV{2}}}}},
    R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{5}}, R.QMul{R.QV{3}, R.QV{6}}},
    hs, {==})

# THEOREM 1b (SHARP GLOBAL EXPANDER PRIMALITY — ZERO BALANCE RESTRICTION!):
# If `beta > 0`, `3 <= mu2 * beta`, and `mu2 * (f_A^T D f_A) <= f_A^T L f_A` (with `f_A^T D f_A >= 0`),
# then `Phi_2(V) <= Phi_2(A, Abar)` for EVERY cut `A` of ANY balance!
def cubic_expander_globally_prime(~inA: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>,
  +mu2: B.Q, +beta: B.Q,
  +hBetaPos: B.Q.pos(beta),
  +hNormNN: B.Q.nonneg(Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), vs)),
  +hGap: B.Q.le(B.Q.three(), B.Q.mul(mu2, beta)),
  hRayleigh: B.Q.le(
    B.Q.mul(mu2, Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), vs)),
    Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), es))) ->
  B.Q.le(cubic_unified_cost(vs), cubic_mitosis_cost(~inA, vs, es, beta)):
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  # Step 1: 3 * fnorm <= (mu2 * beta) * fnorm
  h1 = B.Q.le_mul_nonneg(B.Q.three(), B.Q.mul(mu2, beta), fnorm, hGap, hNormNN)
  # Step 2: (mu2 * fnorm) * beta <= flap * beta
  h2 = B.Q.le_mul_nonneg(B.Q.mul(mu2, fnorm), flap, beta, hRayleigh, B.Q.le_of_lt(B.Q.zero(), beta, hBetaPos))
  # Step 3: 3 * fnorm <= beta * flap
  h2_rw = B.Q.le_rw(B.Q.mul(B.Q.mul(mu2, fnorm), beta), B.Q.mul(B.Q.mul(mu2, beta), fnorm),
    B.Q.mul(flap, beta), B.Q.mul(beta, flap),
    R.Ring.q_eq({Con{mu2, Con{fnorm, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}}, {==}),
    B.Q.mul_comm(flap, beta), h2)
  h3 = B.Q.le_trans(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(B.Q.mul(mu2, beta), fnorm), B.Q.mul(beta, flap), h1, h2_rw)
  # Step 4: 0 <= beta*flap - 3*fnorm == Phi_2(A, Abar) - Phi_2(V)!
  h_nn = B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(beta, flap), h3)
  h_id = cubic_mitosis_exact_laplacian(~inA, vs, es, beta)
  +env = {Con{cubic_unified_cost(vs), Con{cubic_mitosis_cost(~inA, vs, es, beta), Con{B.Q.mul(B.Q.three(), fnorm), Con{B.Q.mul(beta, flap), Nil{}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QV{2}, R.QV{3}}, h_id}, Nil{}} : List<&2, R.EqHyp<env>>}
  h_flip = R.Ring.q_eq_ideal(env, R.QSub{R.QV{3}, R.QV{2}}, R.QSub{R.QV{1}, R.QV{0}}, hs, {==})
  B.Q.le_of_nonneg_sub(cubic_unified_cost(vs), cubic_mitosis_cost(~inA, vs, es, beta),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(beta, flap), B.Q.mul(B.Q.three(), fnorm)),
      B.Q.sub(cubic_mitosis_cost(~inA, vs, es, beta), cubic_unified_cost(vs)),
      B.Q.eq_refl(B.Q.zero()), h_flip, h_nn))

# Exact Distortion Quotient at p = 1/2 vs p = 1/4 for ALL depths d:
#   Q_d(p) = (1 - p^(d+1) - (1-p)^(d+1)) / (p * (1 - p))
# At d = 2, 1 - p^3 - (1-p)^3 == 3 * p * (1-p) identically (Q_2(p) == 3 constant)!
def depth_two_exact_const(+p: B.Q) ->
  B.Q.eq(B.Q.sub(B.Q.sub(B.Q.one(), MP.q_cube(p)), MP.q_cube(B.Q.sub(B.Q.one(), p))),
         B.Q.mul(B.Q.three(), B.Q.mul(p, B.Q.sub(B.Q.one(), p)))):
  +ep = {R.QV{0} : R.QExpr}
  +eq = {R.QSub{R.QC{B.Q.one()}, R.QV{0}} : R.QExpr}
  R.Ring.q_eq({Con{p, Nil{}} : R.QEnv()},
    R.QSub{R.QSub{R.QC{B.Q.one()}, R.QMul{ep, R.QMul{ep, ep}}}, R.QMul{eq, R.QMul{eq, eq}}},
    R.QMul{R.QC{B.Q.three()}, R.QMul{ep, eq}}, {==})

def q_dist_half(+d: Nat) -> B.Q:
  B.Q.mul(B.Q.four(), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(B.Q.half(), 1n+d)), CM.q_pow(B.Q.half(), 1n+d)))

def q_dist_quarter(+d: Nat) -> B.Q:
  B.Q.mul(q_sixteen_thirds(), B.Q.sub(B.Q.sub(B.Q.one(), CM.q_pow(q_quarter(), 1n+d)), CM.q_pow(q_three_fourths(), 1n+d)))

# Helper: for all m : Nat, (1/4)^(5+m) + (3/4)^(5+m) < 1/4!
def quarter_three_quarters_pow_lt(+m: Nat) ->
  B.Q.lt(B.Q.add(CM.q_pow(q_quarter(), 5n+m), CM.q_pow(q_three_fourths(), 5n+m)), q_quarter()):
  match m:
    case 0n:
      B.Q.lt_of_dec(B.Q.add(CM.q_pow(q_quarter(), 5n), CM.q_pow(q_three_fourths(), 5n)), q_quarter(), {==})
    case 1n+k:
      +a = CM.q_pow(q_quarter(), 5n+k)
      +b = CM.q_pow(q_three_fourths(), 5n+k)
      h_ih = quarter_three_quarters_pow_lt(k)
      h_a_nn = B.Q.le_of_lt(B.Q.zero(), a, CM.q_pow_pos(q_quarter(), B.Q.lt_of_dec(B.Q.zero(), q_quarter(), {==}), 5n+k))
      # (1/4)*a <= (3/4)*a
      h_a_le = B.Q.le_mul_nonneg(q_quarter(), q_three_fourths(), a, B.Q.le_of_dec(q_quarter(), q_three_fourths(), {==}), h_a_nn)
      # (1/4)*a + (3/4)*b <= (3/4)*a + (3/4)*b == (3/4)*(a + b)
      h_step1 = B.Q.le_rw(
        B.Q.add(B.Q.mul(q_quarter(), a), B.Q.mul(q_three_fourths(), b)),
        B.Q.add(B.Q.mul(q_quarter(), a), B.Q.mul(q_three_fourths(), b)),
        B.Q.add(B.Q.mul(q_three_fourths(), a), B.Q.mul(q_three_fourths(), b)),
        B.Q.mul(q_three_fourths(), B.Q.add(a, b)),
        B.Q.eq_refl(B.Q.add(B.Q.mul(q_quarter(), a), B.Q.mul(q_three_fourths(), b))),
        R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()},
          R.QAdd{R.QMul{R.QC{q_three_fourths()}, R.QV{0}}, R.QMul{R.QC{q_three_fourths()}, R.QV{1}}},
          R.QMul{R.QC{q_three_fourths()}, R.QAdd{R.QV{0}, R.QV{1}}}, {==}),
        B.Q.le_add_le(B.Q.mul(q_quarter(), a), B.Q.mul(q_three_fourths(), a),
          B.Q.mul(q_three_fourths(), b), B.Q.mul(q_three_fourths(), b),
          h_a_le, B.Q.le_refl(B.Q.mul(q_three_fourths(), b))))
      # (3/4)*(a + b) < (3/4)*(1/4) < 1/4
      h_step2 = CM.q_lt_mul_pos_l(q_three_fourths(), B.Q.add(a, b), q_quarter(),
        B.Q.lt_of_dec(B.Q.zero(), q_three_fourths(), {==}), h_ih)
      B.Q.le_lt_trans(
        B.Q.add(B.Q.mul(q_quarter(), a), B.Q.mul(q_three_fourths(), b)),
        B.Q.mul(q_three_fourths(), B.Q.add(a, b)),
        q_quarter(),
        h_step1,
        q_lt_trans(B.Q.mul(q_three_fourths(), B.Q.add(a, b)),
          B.Q.mul(q_three_fourths(), q_quarter()), q_quarter(),
          h_step2, B.Q.lt_of_dec(B.Q.mul(q_three_fourths(), q_quarter()), q_quarter(), {==})))

# THEOREM 1c (For EVERY depth d = 3 + k >= 3, Q_d(1/2) < Q_d(1/4) strictly!):
# Exact balance-free Laplacian proportionality BREAKS for every depth d >= 3!
def depth_ge3_breaks_laplacian_constancy(+k: Nat) ->
  B.Q.lt(q_dist_half(3n+k), q_dist_quarter(3n+k)):
  match k:
    case 0n:
      B.Q.lt_of_dec(q_dist_half(3n), q_dist_quarter(3n), {==})
    case 1n+m:
      # For d = 4 + m:
      #   q_dist_half(4+m) = 4*(1 - 2*(1/2)^(5+m)) < 4  (since (1/2)^(5+m) > 0)
      #   q_dist_quarter(4+m) = (16/3)*(1 - ((1/4)^(5+m) + (3/4)^(5+m))) > (16/3)*(3/4) = 4!
      +p2 = CM.q_pow(B.Q.half(), 5n+m)
      h_p2_pos = CM.q_pow_pos(B.Q.half(), B.Q.pos_half(), 5n+m)
      # 4 - q_dist_half(4+m) == 8 * p2 > 0
      h_lhs_gap = B.Q.pos_mul_pos(B.Q.of_pos(B.Pos.eight()), p2,
        B.Q.lt_of_dec(B.Q.zero(), B.Q.of_pos(B.Pos.eight()), {==}), h_p2_pos)
      h_lhs_id = R.Ring.q_eq({Con{p2, Nil{}} : R.QEnv()},
        R.QMul{R.QC{B.Q.of_pos(B.Pos.eight())}, R.QV{0}},
        R.QSub{R.QC{B.Q.four()}, R.QMul{R.QC{B.Q.four()}, R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QV{0}}}}, {==})
      h_lt4 = B.Q.lt_of_pos_sub(q_dist_half(4n+m), B.Q.four(),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.of_pos(B.Pos.eight()), p2),
          B.Q.sub(B.Q.four(), q_dist_half(4n+m)), B.Q.eq_refl(B.Q.zero()), h_lhs_id, h_lhs_gap))
      # q_dist_quarter(4+m) - 4 == (16/3) * (1/4 - ((1/4)^(5+m) + (3/4)^(5+m))) > 0
      +p1 = CM.q_pow(q_quarter(), 5n+m)
      +p3 = CM.q_pow(q_three_fourths(), 5n+m)
      h_sum_lt = quarter_three_quarters_pow_lt(m)
      h_rhs_gap = B.Q.pos_mul_pos(q_sixteen_thirds(), B.Q.sub(q_quarter(), B.Q.add(p1, p3)),
        B.Q.lt_of_dec(B.Q.zero(), q_sixteen_thirds(), {==}),
        B.Q.pos_sub_of_lt(B.Q.add(p1, p3), q_quarter(), h_sum_lt))
      h_rhs_id = R.Ring.q_eq({Con{p1, Con{p3, Nil{}}} : R.QEnv()},
        R.QMul{R.QC{q_sixteen_thirds()}, R.QSub{R.QC{q_quarter()}, R.QAdd{R.QV{0}, R.QV{1}}}},
        R.QSub{R.QMul{R.QC{q_sixteen_thirds()}, R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}}, R.QC{B.Q.four()}}, {==})
      h_gt4 = B.Q.lt_of_pos_sub(B.Q.four(), q_dist_quarter(4n+m),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(q_sixteen_thirds(), B.Q.sub(q_quarter(), B.Q.add(p1, p3))),
          B.Q.sub(q_dist_quarter(4n+m), B.Q.four()), B.Q.eq_refl(B.Q.zero()), h_rhs_id, h_rhs_gap))
      q_lt_trans(q_dist_half(4n+m), B.Q.four(), q_dist_quarter(4n+m), h_lt4, h_gt4)

# THEOREM 1d (UNIQUENESS OF DEPTH d = 2):
#   - At d = 1: ternary splitting beats binary (`2^3 < 3^2`, i.e., `3*2^1 > 2*3^1`? Actually `2^3 = 8 < 9 = 3^2`:
#     3-way tree has cost `3*log_3(N) < 2*log_2(N)` since `2^3 < 3^2`!).
#   - At d = 2: binary beats ternary (`2*2^2 = 8 < 9 = 3^2`) AND `Q_2(p) == 3` is exact constant!
#   - At d >= 3: `Q_d(1/2) < Q_d(1/4)` strictly (exact Laplacian proportionality breaks)!
def depth_one_ternary_beats_binary() -> B.Q.lt(MP.q_pow2(3n), MP.q_pow3(2n)):
  B.Q.lt_of_dec(MP.q_pow2(3n), MP.q_pow3(2n), {==})

# ----------------------------------------------------------------------------
# 2. The Non-Associative Mitosis Tree Associator (Curvature of Splitting Order)
# ----------------------------------------------------------------------------

# Exact hierarchical cubic energy for 3 clusters (A, B, C) with volumes (a, b, c)
# and pairwise cut weights (wAB, wBC, wAC):
#   Tree L = ((AB)C): split C off first at scale (a+b+c), then split (A, B) at scale (a+b)
#   Tree R = (A(BC)): split A off first at scale (a+b+c), then split (B, C) at scale (b+c)
def tree_energy_L(+a: B.Q, +b: B.Q, +c: B.Q, +wAB: B.Q, +wBC: B.Q, +wAC: B.Q, +beta: B.Q) -> B.Q:
  +v = B.Q.add(B.Q.add(a, b), c)
  B.Q.add(
    B.Q.add(B.Q.add(MP.q_cube(a), MP.q_cube(b)), MP.q_cube(c)),
    B.Q.mul(beta,
      B.Q.add(B.Q.mul(B.Q.sq(v), B.Q.add(wAC, wBC)),
              B.Q.mul(B.Q.sq(B.Q.add(a, b)), wAB))))

def tree_energy_R(+a: B.Q, +b: B.Q, +c: B.Q, +wAB: B.Q, +wBC: B.Q, +wAC: B.Q, +beta: B.Q) -> B.Q:
  +v = B.Q.add(B.Q.add(a, b), c)
  B.Q.add(
    B.Q.add(B.Q.add(MP.q_cube(a), MP.q_cube(b)), MP.q_cube(c)),
    B.Q.mul(beta,
      B.Q.add(B.Q.mul(B.Q.sq(v), B.Q.add(wAB, wAC)),
              B.Q.mul(B.Q.sq(B.Q.add(b, c)), wBC))))

# THEOREM 2a (EXACT MITOSIS TREE ASSOCIATOR):
#   `E_beta((AB)C) - E_beta(A(BC)) == beta * (a*(2v - a)*wBC - c*(2v - c)*wAB)`!
def mitosis_tree_associator(+a: B.Q, +b: B.Q, +c: B.Q, +wAB: B.Q, +wBC: B.Q, +wAC: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(tree_energy_L(a, b, c, wAB, wBC, wAC, beta), tree_energy_R(a, b, c, wAB, wBC, wAC, beta)),
    B.Q.mul(beta,
      B.Q.sub(
        B.Q.mul(B.Q.mul(a, B.Q.sub(B.Q.mul(B.Q.two(), B.Q.add(B.Q.add(a, b), c)), a)), wBC),
        B.Q.mul(B.Q.mul(c, B.Q.sub(B.Q.mul(B.Q.two(), B.Q.add(B.Q.add(a, b), c)), c)), wAB)))):
  +ea = {R.QV{0} : R.QExpr}
  +eb = {R.QV{1} : R.QExpr}
  +ec = {R.QV{2} : R.QExpr}
  +ev = {R.QAdd{R.QAdd{ea, eb}, ec} : R.QExpr}
  +eL = {R.QAdd{R.QAdd{R.QAdd{R.QMul{ea, R.QMul{ea, ea}}, R.QMul{eb, R.QMul{eb, eb}}}, R.QMul{ec, R.QMul{ec, ec}}},
                R.QMul{R.QV{6}, R.QAdd{R.QMul{R.QExpr.sq(ev), R.QAdd{R.QV{5}, R.QV{4}}}, R.QMul{R.QExpr.sq(R.QAdd{ea, eb}), R.QV{3}}}}} : R.QExpr}
  +eR = {R.QAdd{R.QAdd{R.QAdd{R.QMul{ea, R.QMul{ea, ea}}, R.QMul{eb, R.QMul{eb, eb}}}, R.QMul{ec, R.QMul{ec, ec}}},
                R.QMul{R.QV{6}, R.QAdd{R.QMul{R.QExpr.sq(ev), R.QAdd{R.QV{3}, R.QV{5}}}, R.QMul{R.QExpr.sq(R.QAdd{eb, ec}), R.QV{4}}}}} : R.QExpr}
  +eRHS = {R.QMul{R.QV{6},
             R.QSub{R.QMul{R.QMul{ea, R.QSub{R.QMul{R.QC{B.Q.two()}, ev}, ea}}, R.QV{4}},
                    R.QMul{R.QMul{ec, R.QSub{R.QMul{R.QC{B.Q.two()}, ev}, ec}}, R.QV{3}}}} : R.QExpr}
  R.Ring.q_eq({Con{a, Con{b, Con{c, Con{wAB, Con{wBC, Con{wAC, Con{beta, Nil{}}}}}}}} : R.QEnv()},
    R.QSub{eL, eR}, eRHS, {==})

# THEOREM 2b (Optimal Mitosis Delays Cutting Stronger Interfaces):
# For `beta > 0`, `((AB)C)` strictly beats `(A(BC))` whenever `a*(2v-a)*wBC < c*(2v-c)*wAB`!
def mitosis_delays_stronger_cut(+a: B.Q, +b: B.Q, +c: B.Q, +wAB: B.Q, +wBC: B.Q, +wAC: B.Q, +beta: B.Q,
  +hBeta: B.Q.pos(beta),
  hStrong: B.Q.lt(
    B.Q.mul(B.Q.mul(a, B.Q.sub(B.Q.mul(B.Q.two(), B.Q.add(B.Q.add(a, b), c)), a)), wBC),
    B.Q.mul(B.Q.mul(c, B.Q.sub(B.Q.mul(B.Q.two(), B.Q.add(B.Q.add(a, b), c)), c)), wAB))) ->
  B.Q.lt(tree_energy_L(a, b, c, wAB, wBC, wAC, beta), tree_energy_R(a, b, c, wAB, wBC, wAC, beta)):
  +v = B.Q.add(B.Q.add(a, b), c)
  +t1 = B.Q.mul(B.Q.mul(a, B.Q.sub(B.Q.mul(B.Q.two(), v), a)), wBC)
  +t2 = B.Q.mul(B.Q.mul(c, B.Q.sub(B.Q.mul(B.Q.two(), v), c)), wAB)
  h_pos = B.Q.pos_mul_pos(beta, B.Q.sub(t2, t1), hBeta, B.Q.pos_sub_of_lt(t1, t2, hStrong))
  h_ass = mitosis_tree_associator(a, b, c, wAB, wBC, wAC, beta)
  +env = {Con{tree_energy_L(a, b, c, wAB, wBC, wAC, beta), Con{tree_energy_R(a, b, c, wAB, wBC, wAC, beta), Con{beta, Con{t1, Con{t2, Nil{}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QSub{R.QV{3}, R.QV{4}}}, h_ass}, Nil{}} : List<&2, R.EqHyp<env>>}
  h_id = R.Ring.q_eq_ideal(env, R.QMul{R.QV{2}, R.QSub{R.QV{4}, R.QV{3}}}, R.QSub{R.QV{1}, R.QV{0}}, hs, {==})
  B.Q.lt_of_pos_sub(tree_energy_L(a, b, c, wAB, wBC, wAC, beta), tree_energy_R(a, b, c, wAB, wBC, wAC, beta),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(beta, B.Q.sub(t2, t1)),
      B.Q.sub(tree_energy_R(a, b, c, wAB, wBC, wAC, beta), tree_energy_L(a, b, c, wAB, wBC, wAC, beta)),
      B.Q.eq_refl(B.Q.zero()), h_id, h_pos))

# ----------------------------------------------------------------------------
# 3. The Exact Cubic Un-Crossing Theorem on Arbitrary Finite Weighted Graphs!
# ----------------------------------------------------------------------------

# Four-quadrant partition of vertices relative to prime atom P and cut A:
#   QX  = P /\ A       (volume x)
#   QY  = P /\ Abar    (volume y)
#   QRA = Pbar /\ A    (volume ra)
#   QRB = Pbar /\ Abar (volume rb)
type Quad is Data:
  QX{}
  QY{}
  QRA{}
  QRB{}

def quad_eq(a: Quad, b: Quad) -> Bool:
  match a b:
    case QX{} QX{}: True{}
    case QY{} QY{}: True{}
    case QRA{} QRA{}: True{}
    case QRB{} QRB{}: True{}
    case _ _: False{}

def q_inA(x: Quad) -> Bool:
  match x:
    case QX{}: True{}
    case QRA{}: True{}
    case QY{}: False{}
    case QRB{}: False{}

# Un-crossed cut A_1 = A \ X = R_A (pushes X across into Abar so P subseteq A_1bar)
def q_inA1(x: Quad) -> Bool:
  match x:
    case QRA{}: True{}
    case _: False{}

# Un-crossed cut A_2 = A \/ Y = R_A \/ P (pulls Y across into A so P subseteq A_2)
def q_inA2(x: Quad) -> Bool:
  match x:
    case QRB{}: False{}
    case _: True{}

def quad_vol.step(hit: Bool, +deg: B.Q, +rest: B.Q) -> B.Q:
  match hit:
    case True{}: B.Q.add(deg, rest)
    case False{}: rest

def quad_vol(~q: Nat -> Quad, +target: Quad, vs: List<&2, Ch.WVertex>) -> B.Q:
  match vs:
    case Nil{}: B.Q.zero()
    case Con{Ch.WV{uid, deg}, rest}:
      quad_vol.step(quad_eq(q(uid), target), deg, quad_vol(~q, target, rest))

def pair_cross(+qu: Quad, +qv: Quad, +t1: Quad, +t2: Quad) -> Bool:
  Bool.or(Bool.and(quad_eq(qu, t1), quad_eq(qv, t2)),
          Bool.and(quad_eq(qu, t2), quad_eq(qv, t1)))

def pair_weight.step(hit: Bool, +w: B.Q, +rest: B.Q) -> B.Q:
  match hit:
    case True{}: B.Q.add(w, rest)
    case False{}: rest

def pair_weight(~q: Nat -> Quad, +t1: Quad, +t2: Quad, es: List<&2, Ch.WEdge>) -> B.Q:
  match es:
    case Nil{}: B.Q.zero()
    case Con{Ch.WE{u, v, w}, rest}:
      pair_weight.step(pair_cross(q(u), q(v), t1, t2), w, pair_weight(~q, t1, t2, rest))

# Exact quadrant volume decompositions for cuts A, A_1, A_2:
def vol_A_true.step(qu: Quad, +deg: B.Q, +va: B.Q, +vx: B.Q, +vra: B.Q,
  ih: B.Q.eq(va, B.Q.add(vx, vra))) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA(qu), True{})), deg, va),
         B.Q.add(quad_vol.step(quad_eq(qu, QX{}), deg, vx), quad_vol.step(quad_eq(qu, QRA{}), deg, vra))):
  match qu:
    case QX{}:
      B.Q.eq_trans(B.Q.add(deg, va), B.Q.add(deg, B.Q.add(vx, vra)), B.Q.add(B.Q.add(deg, vx), vra),
        B.Q.add_congr(deg, deg, va, B.Q.add(vx, vra), B.Q.eq_refl(deg), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(deg, vx), vra), B.Q.add(deg, B.Q.add(vx, vra)), B.Q.add_assoc(deg, vx, vra)))
    case QRA{}:
      h1 = B.Q.add_congr(deg, deg, va, B.Q.add(vx, vra), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vra, Nil{}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QAdd{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, {==})
      B.Q.eq_trans(B.Q.add(deg, va), B.Q.add(deg, B.Q.add(vx, vra)), B.Q.add(vx, B.Q.add(deg, vra)), h1, h2)
    case QY{}: ih
    case QRB{}: ih

def vol_A_true_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA(q(u))), True{}, vs),
         B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QRA{}, vs))):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A_true.step(q(uid), deg, Ch.vol_side(~(u => q_inA(q(u))), True{}, rest),
        quad_vol(~q, QX{}, rest), quad_vol(~q, QRA{}, rest), vol_A_true_eq(~q, rest))

def vol_A_false.step(qu: Quad, +deg: B.Q, +vb: B.Q, +vy: B.Q, +vrb: B.Q,
  ih: B.Q.eq(vb, B.Q.add(vy, vrb))) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA(qu), False{})), deg, vb),
         B.Q.add(quad_vol.step(quad_eq(qu, QY{}), deg, vy), quad_vol.step(quad_eq(qu, QRB{}), deg, vrb))):
  match qu:
    case QY{}:
      B.Q.eq_trans(B.Q.add(deg, vb), B.Q.add(deg, B.Q.add(vy, vrb)), B.Q.add(B.Q.add(deg, vy), vrb),
        B.Q.add_congr(deg, deg, vb, B.Q.add(vy, vrb), B.Q.eq_refl(deg), ih),
        B.Q.eq_sym(B.Q.add(B.Q.add(deg, vy), vrb), B.Q.add(deg, B.Q.add(vy, vrb)), B.Q.add_assoc(deg, vy, vrb)))
    case QRB{}:
      h1 = B.Q.add_congr(deg, deg, vb, B.Q.add(vy, vrb), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vy, Con{vrb, Nil{}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QAdd{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, {==})
      B.Q.eq_trans(B.Q.add(deg, vb), B.Q.add(deg, B.Q.add(vy, vrb)), B.Q.add(vy, B.Q.add(deg, vrb)), h1, h2)
    case QX{}: ih
    case QRA{}: ih

def vol_A_false_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA(q(u))), False{}, vs),
         B.Q.add(quad_vol(~q, QY{}, vs), quad_vol(~q, QRB{}, vs))):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A_false.step(q(uid), deg, Ch.vol_side(~(u => q_inA(q(u))), False{}, rest),
        quad_vol(~q, QY{}, rest), quad_vol(~q, QRB{}, rest), vol_A_false_eq(~q, rest))

def vol_A1_true.step(qu: Quad, +deg: B.Q, +v1: B.Q, +vra: B.Q, ih: B.Q.eq(v1, vra)) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA1(qu), True{})), deg, v1),
         quad_vol.step(quad_eq(qu, QRA{}), deg, vra)):
  match qu:
    case QRA{}: B.Q.add_congr(deg, deg, v1, vra, B.Q.eq_refl(deg), ih)
    case QX{}: ih
    case QY{}: ih
    case QRB{}: ih

def vol_A1_true_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA1(q(u))), True{}, vs), quad_vol(~q, QRA{}, vs)):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A1_true.step(q(uid), deg, Ch.vol_side(~(u => q_inA1(q(u))), True{}, rest),
        quad_vol(~q, QRA{}, rest), vol_A1_true_eq(~q, rest))

def vol_A1_false.step(qu: Quad, +deg: B.Q, +v1b: B.Q, +vx: B.Q, +vy: B.Q, +vrb: B.Q,
  ih: B.Q.eq(v1b, B.Q.add(B.Q.add(vx, vy), vrb))) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA1(qu), False{})), deg, v1b),
         B.Q.add(B.Q.add(quad_vol.step(quad_eq(qu, QX{}), deg, vx), quad_vol.step(quad_eq(qu, QY{}), deg, vy)),
                 quad_vol.step(quad_eq(qu, QRB{}), deg, vrb))):
  match qu:
    case QRA{}: ih
    case QX{}:
      h1 = B.Q.add_congr(deg, deg, v1b, B.Q.add(B.Q.add(vx, vy), vrb), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vrb, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v1b), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vrb)),
        B.Q.add(B.Q.add(B.Q.add(deg, vx), vy), vrb), h1, h2)
    case QY{}:
      h1 = B.Q.add_congr(deg, deg, v1b, B.Q.add(B.Q.add(vx, vy), vrb), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vrb, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v1b), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vrb)),
        B.Q.add(B.Q.add(vx, B.Q.add(deg, vy)), vrb), h1, h2)
    case QRB{}:
      h1 = B.Q.add_congr(deg, deg, v1b, B.Q.add(B.Q.add(vx, vy), vrb), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vrb, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QAdd{R.QV{0}, R.QV{3}}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v1b), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vrb)),
        B.Q.add(B.Q.add(vx, vy), B.Q.add(deg, vrb)), h1, h2)

def vol_A1_false_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA1(q(u))), False{}, vs),
         B.Q.add(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), quad_vol(~q, QRB{}, vs))):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A1_false.step(q(uid), deg, Ch.vol_side(~(u => q_inA1(q(u))), False{}, rest),
        quad_vol(~q, QX{}, rest), quad_vol(~q, QY{}, rest), quad_vol(~q, QRB{}, rest), vol_A1_false_eq(~q, rest))

def vol_A2_false.step(qu: Quad, +deg: B.Q, +v2b: B.Q, +vrb: B.Q, ih: B.Q.eq(v2b, vrb)) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA2(qu), False{})), deg, v2b),
         quad_vol.step(quad_eq(qu, QRB{}), deg, vrb)):
  match qu:
    case QRB{}: B.Q.add_congr(deg, deg, v2b, vrb, B.Q.eq_refl(deg), ih)
    case QX{}: ih
    case QY{}: ih
    case QRA{}: ih

def vol_A2_false_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA2(q(u))), False{}, vs), quad_vol(~q, QRB{}, vs)):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A2_false.step(q(uid), deg, Ch.vol_side(~(u => q_inA2(q(u))), False{}, rest),
        quad_vol(~q, QRB{}, rest), vol_A2_false_eq(~q, rest))

def vol_A2_true.step(qu: Quad, +deg: B.Q, +v2: B.Q, +vx: B.Q, +vy: B.Q, +vra: B.Q,
  ih: B.Q.eq(v2, B.Q.add(B.Q.add(vx, vy), vra))) ->
  B.Q.eq(Ch.vol_side.step(Bool.not(Bool.xor(q_inA2(qu), True{})), deg, v2),
         B.Q.add(B.Q.add(quad_vol.step(quad_eq(qu, QX{}), deg, vx), quad_vol.step(quad_eq(qu, QY{}), deg, vy)),
                 quad_vol.step(quad_eq(qu, QRA{}), deg, vra))):
  match qu:
    case QRB{}: ih
    case QX{}:
      h1 = B.Q.add_congr(deg, deg, v2, B.Q.add(B.Q.add(vx, vy), vra), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vra, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v2), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vra)),
        B.Q.add(B.Q.add(B.Q.add(deg, vx), vy), vra), h1, h2)
    case QY{}:
      h1 = B.Q.add_congr(deg, deg, v2, B.Q.add(B.Q.add(vx, vy), vra), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vra, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QV{3}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v2), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vra)),
        B.Q.add(B.Q.add(vx, B.Q.add(deg, vy)), vra), h1, h2)
    case QRA{}:
      h1 = B.Q.add_congr(deg, deg, v2, B.Q.add(B.Q.add(vx, vy), vra), B.Q.eq_refl(deg), ih)
      h2 = R.Ring.q_eq({Con{deg, Con{vx, Con{vy, Con{vra, Nil{}}}}} : R.QEnv()},
        R.QAdd{R.QV{0}, R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QV{3}}},
        R.QAdd{R.QAdd{R.QV{1}, R.QV{2}}, R.QAdd{R.QV{0}, R.QV{3}}}, {==})
      B.Q.eq_trans(B.Q.add(deg, v2), B.Q.add(deg, B.Q.add(B.Q.add(vx, vy), vra)),
        B.Q.add(B.Q.add(vx, vy), B.Q.add(deg, vra)), h1, h2)

def vol_A2_true_eq(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>) ->
  B.Q.eq(Ch.vol_side(~(u => q_inA2(q(u))), True{}, vs),
         B.Q.add(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), quad_vol(~q, QRA{}, vs))):
  match vs:
    case Nil{}: {==}
    case Con{Ch.WV{+uid, +deg}, +rest}:
      vol_A2_true.step(q(uid), deg, Ch.vol_side(~(u => q_inA2(q(u))), True{}, rest),
        quad_vol(~q, QX{}, rest), quad_vol(~q, QY{}, rest), quad_vol(~q, QRA{}, rest), vol_A2_true_eq(~q, rest))

# Exact 16-case edge cut-weight difference identities!
#   cw(A_1) - cw(A) == w(X, R_A) - w(X, Y) - w(X, R_B)
#   cw(A_2) - cw(A) == w(Y, R_B) - w(X, Y) - w(Y, R_A)
def cw_diff_same(+w: B.Q, +c1: B.Q, +c0: B.Q, +rhs: B.Q, ih: B.Q.eq(B.Q.sub(c1, c0), rhs)) ->
  B.Q.eq(B.Q.sub(B.Q.add(w, c1), B.Q.add(w, c0)), rhs):
  +env = {Con{w, Con{c1, Con{c0, Nil{}}}} : R.QEnv()}
  h1 = R.Ring.q_eq(env, R.QSub{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QSub{R.QV{1}, R.QV{2}}, {==})
  B.Q.eq_trans(B.Q.sub(B.Q.add(w, c1), B.Q.add(w, c0)), B.Q.sub(c1, c0), rhs, h1, ih)

def cw_diff_add_l(+w: B.Q, +c1: B.Q, +c0: B.Q, +a: B.Q, +b: B.Q, +c: B.Q,
  ih: B.Q.eq(B.Q.sub(c1, c0), B.Q.sub(B.Q.sub(a, b), c))) ->
  B.Q.eq(B.Q.sub(B.Q.add(w, c1), c0), B.Q.sub(B.Q.sub(B.Q.add(w, a), b), c)):
  +env = {Con{w, Con{c1, Con{c0, Con{a, Con{b, Con{c, Nil{}}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{1}, R.QV{2}}, R.QSub{R.QSub{R.QV{3}, R.QV{4}}, R.QV{5}}, ih}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, R.QSub{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QSub{R.QSub{R.QAdd{R.QV{0}, R.QV{3}}, R.QV{4}}, R.QV{5}}, hs, {==})

def cw_diff_sub_m(+w: B.Q, +c1: B.Q, +c0: B.Q, +a: B.Q, +b: B.Q, +c: B.Q,
  ih: B.Q.eq(B.Q.sub(c1, c0), B.Q.sub(B.Q.sub(a, b), c))) ->
  B.Q.eq(B.Q.sub(c1, B.Q.add(w, c0)), B.Q.sub(B.Q.sub(a, B.Q.add(w, b)), c)):
  +env = {Con{w, Con{c1, Con{c0, Con{a, Con{b, Con{c, Nil{}}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{1}, R.QV{2}}, R.QSub{R.QSub{R.QV{3}, R.QV{4}}, R.QV{5}}, ih}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, R.QSub{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QSub{R.QSub{R.QV{3}, R.QAdd{R.QV{0}, R.QV{4}}}, R.QV{5}}, hs, {==})

def cw_diff_sub_r(+w: B.Q, +c1: B.Q, +c0: B.Q, +a: B.Q, +b: B.Q, +c: B.Q,
  ih: B.Q.eq(B.Q.sub(c1, c0), B.Q.sub(B.Q.sub(a, b), c))) ->
  B.Q.eq(B.Q.sub(c1, B.Q.add(w, c0)), B.Q.sub(B.Q.sub(a, b), B.Q.add(w, c))):
  +env = {Con{w, Con{c1, Con{c0, Con{a, Con{b, Con{c, Nil{}}}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{1}, R.QV{2}}, R.QSub{R.QSub{R.QV{3}, R.QV{4}}, R.QV{5}}, ih}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, R.QSub{R.QV{1}, R.QAdd{R.QV{0}, R.QV{2}}}, R.QSub{R.QSub{R.QV{3}, R.QV{4}}, R.QAdd{R.QV{0}, R.QV{5}}}, hs, {==})

def cw_A1_diff.step(qu: Quad, qv: Quad, +w: B.Q, +c1: B.Q, +c0: B.Q, +wxra: B.Q, +wxy: B.Q, +wxrb: B.Q,
  ih: B.Q.eq(B.Q.sub(c1, c0), B.Q.sub(B.Q.sub(wxra, wxy), wxrb))) ->
  B.Q.eq(
    B.Q.sub(Ch.cut_weight.step(Bool.xor(q_inA1(qu), q_inA1(qv)), w, c1),
            Ch.cut_weight.step(Bool.xor(q_inA(qu), q_inA(qv)), w, c0)),
    B.Q.sub(B.Q.sub(pair_weight.step(pair_cross(qu, qv, QX{}, QRA{}), w, wxra),
                    pair_weight.step(pair_cross(qu, qv, QX{}, QY{}), w, wxy)),
            pair_weight.step(pair_cross(qu, qv, QX{}, QRB{}), w, wxrb))):
  match qu qv:
    case QX{} QX{}: ih
    case QY{} QY{}: ih
    case QRA{} QRA{}: ih
    case QRB{} QRB{}: ih
    case QY{} QRB{}: ih
    case QRB{} QY{}: ih
    case QY{} QRA{}: cw_diff_same(w, c1, c0, B.Q.sub(B.Q.sub(wxra, wxy), wxrb), ih)
    case QRA{} QY{}: cw_diff_same(w, c1, c0, B.Q.sub(B.Q.sub(wxra, wxy), wxrb), ih)
    case QRA{} QRB{}: cw_diff_same(w, c1, c0, B.Q.sub(B.Q.sub(wxra, wxy), wxrb), ih)
    case QRB{} QRA{}: cw_diff_same(w, c1, c0, B.Q.sub(B.Q.sub(wxra, wxy), wxrb), ih)
    case QX{} QRA{}: cw_diff_add_l(w, c1, c0, wxra, wxy, wxrb, ih)
    case QRA{} QX{}: cw_diff_add_l(w, c1, c0, wxra, wxy, wxrb, ih)
    case QX{} QY{}: cw_diff_sub_m(w, c1, c0, wxra, wxy, wxrb, ih)
    case QY{} QX{}: cw_diff_sub_m(w, c1, c0, wxra, wxy, wxrb, ih)
    case QX{} QRB{}: cw_diff_sub_r(w, c1, c0, wxra, wxy, wxrb, ih)
    case QRB{} QX{}: cw_diff_sub_r(w, c1, c0, wxra, wxy, wxrb, ih)

def cut_weight_A1_diff(~q: Nat -> Quad, +es: List<&2, Ch.WEdge>) ->
  B.Q.eq(
    B.Q.sub(Ch.cut_weight(~(u => q_inA1(q(u))), es), Ch.cut_weight(~(u => q_inA(q(u))), es)),
    B.Q.sub(B.Q.sub(pair_weight(~q, QX{}, QRA{}, es), pair_weight(~q, QX{}, QY{}, es)),
            pair_weight(~q, QX{}, QRB{}, es))):
  match es:
    case Nil{}: {==}
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      cw_A1_diff.step(q(u), q(v), w,
        Ch.cut_weight(~(t => q_inA1(q(t))), rest), Ch.cut_weight(~(t => q_inA(q(t))), rest),
        pair_weight(~q, QX{}, QRA{}, rest), pair_weight(~q, QX{}, QY{}, rest), pair_weight(~q, QX{}, QRB{}, rest),
        cut_weight_A1_diff(~q, rest))

def cw_A2_diff.step(qu: Quad, qv: Quad, +w: B.Q, +c2: B.Q, +c0: B.Q, +wyrb: B.Q, +wxy: B.Q, +wyra: B.Q,
  ih: B.Q.eq(B.Q.sub(c2, c0), B.Q.sub(B.Q.sub(wyrb, wxy), wyra))) ->
  B.Q.eq(
    B.Q.sub(Ch.cut_weight.step(Bool.xor(q_inA2(qu), q_inA2(qv)), w, c2),
            Ch.cut_weight.step(Bool.xor(q_inA(qu), q_inA(qv)), w, c0)),
    B.Q.sub(B.Q.sub(pair_weight.step(pair_cross(qu, qv, QY{}, QRB{}), w, wyrb),
                    pair_weight.step(pair_cross(qu, qv, QX{}, QY{}), w, wxy)),
            pair_weight.step(pair_cross(qu, qv, QY{}, QRA{}), w, wyra))):
  match qu qv:
    case QX{} QX{}: ih
    case QY{} QY{}: ih
    case QRA{} QRA{}: ih
    case QRB{} QRB{}: ih
    case QX{} QRA{}: ih
    case QRA{} QX{}: ih
    case QX{} QRB{}: cw_diff_same(w, c2, c0, B.Q.sub(B.Q.sub(wyrb, wxy), wyra), ih)
    case QRB{} QX{}: cw_diff_same(w, c2, c0, B.Q.sub(B.Q.sub(wyrb, wxy), wyra), ih)
    case QRA{} QRB{}: cw_diff_same(w, c2, c0, B.Q.sub(B.Q.sub(wyrb, wxy), wyra), ih)
    case QRB{} QRA{}: cw_diff_same(w, c2, c0, B.Q.sub(B.Q.sub(wyrb, wxy), wyra), ih)
    case QY{} QRB{}: cw_diff_add_l(w, c2, c0, wyrb, wxy, wyra, ih)
    case QRB{} QY{}: cw_diff_add_l(w, c2, c0, wyrb, wxy, wyra, ih)
    case QX{} QY{}: cw_diff_sub_m(w, c2, c0, wyrb, wxy, wyra, ih)
    case QY{} QX{}: cw_diff_sub_m(w, c2, c0, wyrb, wxy, wyra, ih)
    case QY{} QRA{}: cw_diff_sub_r(w, c2, c0, wyrb, wxy, wyra, ih)
    case QRA{} QY{}: cw_diff_sub_r(w, c2, c0, wyrb, wxy, wyra, ih)

def cut_weight_A2_diff(~q: Nat -> Quad, +es: List<&2, Ch.WEdge>) ->
  B.Q.eq(
    B.Q.sub(Ch.cut_weight(~(u => q_inA2(q(u))), es), Ch.cut_weight(~(u => q_inA(q(u))), es)),
    B.Q.sub(B.Q.sub(pair_weight(~q, QY{}, QRB{}, es), pair_weight(~q, QX{}, QY{}, es)),
            pair_weight(~q, QY{}, QRA{}, es))):
  match es:
    case Nil{}: {==}
    case Con{Ch.WE{+u, +v, +w}, +rest}:
      cw_A2_diff.step(q(u), q(v), w,
        Ch.cut_weight(~(t => q_inA2(q(t))), rest), Ch.cut_weight(~(t => q_inA(q(t))), rest),
        pair_weight(~q, QY{}, QRB{}, rest), pair_weight(~q, QX{}, QY{}, rest), pair_weight(~q, QY{}, QRA{}, rest),
        cut_weight_A2_diff(~q, rest))

# Helper: `cubic_energy` congruence in `(va, vb, cw)`
def cubic_energy_congr(+va: B.Q, +va2: B.Q, +vb: B.Q, +vb2: B.Q, +cw: B.Q, +cw2: B.Q, +beta: B.Q,
  +ha: B.Q.eq(va, va2), +hb: B.Q.eq(vb, vb2), hc: B.Q.eq(cw, cw2)) ->
  B.Q.eq(cubic_energy(va, vb, cw, beta), cubic_energy(va2, vb2, cw2, beta)):
  +h_ab = B.Q.add_congr(va, va2, vb, vb2, ha, hb)
  B.Q.add_congr(
    B.Q.add(MP.q_cube(va), MP.q_cube(vb)), B.Q.add(MP.q_cube(va2), MP.q_cube(vb2)),
    B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw)), B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(va2, vb2)), cw2)),
    B.Q.add_congr(MP.q_cube(va), MP.q_cube(va2), MP.q_cube(vb), MP.q_cube(vb2), q_cube_congr(va, va2, ha), q_cube_congr(vb, vb2, hb)),
    B.Q.mul_congr_r(beta, B.Q.mul(B.Q.sq(B.Q.add(va, vb)), cw), B.Q.mul(B.Q.sq(B.Q.add(va2, vb2)), cw2),
      B.Q.mul_congr(B.Q.sq(B.Q.add(va, vb)), B.Q.sq(B.Q.add(va2, vb2)), cw, cw2,
        B.Q.mul_congr(B.Q.add(va, vb), B.Q.add(va2, vb2), B.Q.add(va, vb), B.Q.add(va2, vb2), h_ab, h_ab), hc)))

# Pure polynomial core of the Exact Cubic Un-Crossing Identity (zero graph overhead!):
# Notice `ra` and `rb` COMPLETELY CANCEL from the linear volume combination!
def cubic_uncrossing_poly(+x: B.Q, +y: B.Q, +ra: B.Q, +rb: B.Q, +beta: B.Q,
  +c0: B.Q, +c1: B.Q, +c2: B.Q, +wxy: B.Q, +wxra: B.Q, +wxrb: B.Q, +wyrb: B.Q, +wyra: B.Q,
  hD1: B.Q.eq(B.Q.sub(c1, c0), B.Q.sub(B.Q.sub(wxra, wxy), wxrb)),
  hD2: B.Q.eq(B.Q.sub(c2, c0), B.Q.sub(B.Q.sub(wyrb, wxy), wyra))) ->
  B.Q.eq(
    B.Q.add(
      B.Q.mul(y, B.Q.sub(cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta),
                         cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta))),
      B.Q.mul(x, B.Q.sub(cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta),
                         cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta)))),
    B.Q.mul(B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb)),
      B.Q.add(
        B.Q.sub(
          B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(x, y), B.Q.add(x, y))),
          B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb))), B.Q.mul(B.Q.add(x, y), wxy))),
        B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb))),
          B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))))))):
  +v = B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb))
  # First prove volume parts alone via Ring, then cut parts alone via Ring!
  # Volume delta 1: ra^3 + (x+y+rb)^3 - (x+ra)^3 - (y+rb)^3 == 3*x*v*(rb + y - ra)
  # Volume delta 2: (x+y+ra)^3 + rb^3 - (x+ra)^3 - (y+rb)^3 == 3*y*v*(ra + x - rb)
  # Hence y*VolDelta1 + x*VolDelta2 == 3*x*y*v*(x + y)!
  +vol0 = B.Q.add(MP.q_cube(B.Q.add(x, ra)), MP.q_cube(B.Q.add(y, rb)))
  +vol1 = B.Q.add(MP.q_cube(ra), MP.q_cube(B.Q.add(B.Q.add(x, y), rb)))
  +vol2 = B.Q.add(MP.q_cube(B.Q.add(B.Q.add(x, y), ra)), MP.q_cube(rb))
  +ex = {R.QV{0} : R.QExpr}
  +ey = {R.QV{1} : R.QExpr}
  +era = {R.QV{2} : R.QExpr}
  +erb = {R.QV{3} : R.QExpr}
  +ebeta = {R.QV{4} : R.QExpr}
  +ec0 = {R.QV{5} : R.QExpr}
  +ec1 = {R.QV{6} : R.QExpr}
  +ec2 = {R.QV{7} : R.QExpr}
  +ev0 = {R.QAdd{R.QAdd{ex, era}, R.QAdd{ey, erb}} : R.QExpr}
  +ev1 = {R.QAdd{era, R.QAdd{R.QAdd{ex, ey}, erb}} : R.QExpr}
  +ev2 = {R.QAdd{R.QAdd{R.QAdd{ex, ey}, era}, erb} : R.QExpr}
  +ev = {R.QAdd{R.QAdd{ex, ey}, R.QAdd{era, erb}} : R.QExpr}
  # Split LHS into:
  #   y*(vol1 - vol0) + x*(vol2 - vol0) == 3*x*y*(x+y)*v
  # AND
  #   y*beta*v^2*(c1 - c0) + x*beta*v^2*(c2 - c0) == beta*v^2*(y*(wxra-wxy-wxrb) + x*(wyrb-wxy-wyra))
  +envV = {Con{x, Con{y, Con{ra, Con{rb, Nil{}}}}} : R.QEnv()}
  +exra = {R.QAdd{ex, era} : R.QExpr}
  +eyrb = {R.QAdd{ey, erb} : R.QExpr}
  +exyrb = {R.QAdd{R.QAdd{ex, ey}, erb} : R.QExpr}
  +exyra = {R.QAdd{R.QAdd{ex, ey}, era} : R.QExpr}
  h_vol = R.Ring.q_eq(envV,
    R.QAdd{
      R.QMul{ey, R.QSub{R.QAdd{R.QMul{era, R.QMul{era, era}}, R.QMul{exyrb, R.QMul{exyrb, exyrb}}},
                        R.QAdd{R.QMul{exra, R.QMul{exra, exra}}, R.QMul{eyrb, R.QMul{eyrb, eyrb}}}}},
      R.QMul{ex, R.QSub{R.QAdd{R.QMul{exyra, R.QMul{exyra, exyra}}, R.QMul{erb, R.QMul{erb, erb}}},
                        R.QAdd{R.QMul{exra, R.QMul{exra, exra}}, R.QMul{eyrb, R.QMul{eyrb, eyrb}}}}}},
    R.QMul{ev, R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{ex, ey}, R.QAdd{ex, ey}}}},
    {==})
  # Note all three sums of sides equal `v`!
  +h_v0 = R.Ring.q_eq(envV, ev0, ev, {==})
  +h_v1 = R.Ring.q_eq(envV, ev1, ev, {==})
  +h_v2 = R.Ring.q_eq(envV, ev2, ev, {==})
  # Combine everything with a small 10-var Ring ideal over `[x, y, v, beta, volDelta, c1-c0, c2-c0, wxy, wxra-wxrb, wyrb-wyra]`!
  +d1 = B.Q.sub(c1, c0)
  +d2 = B.Q.sub(c2, c0)
  +lhs_vol = B.Q.add(B.Q.mul(y, B.Q.sub(vol1, vol0)), B.Q.mul(x, B.Q.sub(vol2, vol0)))
  +lhs_cut = B.Q.add(
    B.Q.mul(y, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb))), c1)),
                       B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb))), c0)))),
    B.Q.mul(x, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb)), c2)),
                       B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb))), c0)))))
  # First show full LHS == lhs_vol + lhs_cut!
  +t_c0 = B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb))), c0))
  +t_c1 = B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb))), c1))
  +t_c2 = B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb)), c2))
  h_split = R.Ring.q_eq({Con{x, Con{y, Con{vol0, Con{vol1, Con{vol2, Con{t_c0, Con{t_c1, Con{t_c2, Nil{}}}}}}}}} : R.QEnv()},
    R.QAdd{R.QMul{R.QV{1}, R.QSub{R.QAdd{R.QV{3}, R.QV{6}}, R.QAdd{R.QV{2}, R.QV{5}}}},
           R.QMul{R.QV{0}, R.QSub{R.QAdd{R.QV{4}, R.QV{7}}, R.QAdd{R.QV{2}, R.QV{5}}}}},
    R.QAdd{R.QAdd{R.QMul{R.QV{1}, R.QSub{R.QV{3}, R.QV{2}}}, R.QMul{R.QV{0}, R.QSub{R.QV{4}, R.QV{2}}}},
           R.QAdd{R.QMul{R.QV{1}, R.QSub{R.QV{6}, R.QV{5}}}, R.QMul{R.QV{0}, R.QSub{R.QV{7}, R.QV{5}}}}},
    {==})
  # Simplify t_c0 == beta*v^2*c0, t_c1 == beta*v^2*c1, t_c2 == beta*v^2*c2
  +h_tc0 = B.Q.mul_congr_r(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb))), c0), B.Q.mul(B.Q.sq(v), c0),
    B.Q.mul_congr(B.Q.sq(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb))), B.Q.sq(v), c0, c0,
      B.Q.mul_congr(B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb)), v, B.Q.add(B.Q.add(x, ra), B.Q.add(y, rb)), v, h_v0, h_v0), B.Q.eq_refl(c0)))
  +h_tc1 = B.Q.mul_congr_r(beta, B.Q.mul(B.Q.sq(B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb))), c1), B.Q.mul(B.Q.sq(v), c1),
    B.Q.mul_congr(B.Q.sq(B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb))), B.Q.sq(v), c1, c1,
      B.Q.mul_congr(B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb)), v, B.Q.add(ra, B.Q.add(B.Q.add(x, y), rb)), v, h_v1, h_v1), B.Q.eq_refl(c1)))
  +h_tc2 = B.Q.mul_congr_r(beta, B.Q.mul(B.Q.sq(B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb)), c2), B.Q.mul(B.Q.sq(v), c2),
    B.Q.mul_congr(B.Q.sq(B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb)), B.Q.sq(v), c2, c2,
      B.Q.mul_congr(B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb), v, B.Q.add(B.Q.add(B.Q.add(x, y), ra), rb), v, h_v2, h_v2), B.Q.eq_refl(c2)))
  # Now lhs_cut == beta*v^2*(y*(wxra-wxrb) + x*(wyrb-wyra) - (x+y)*wxy)!
  +lhs_cut_v = B.Q.add(B.Q.mul(y, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c1)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)))),
                       B.Q.mul(x, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c2)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)))))
  h_cut_v = B.Q.add_congr(
    B.Q.mul(y, B.Q.sub(t_c1, t_c0)), B.Q.mul(y, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c1)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)))),
    B.Q.mul(x, B.Q.sub(t_c2, t_c0)), B.Q.mul(x, B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c2)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)))),
    B.Q.mul_congr_r(y, B.Q.sub(t_c1, t_c0), B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c1)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0))),
      B.Q.sub_congr(t_c1, B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c1)), t_c0, B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)), h_tc1, h_tc0)),
    B.Q.mul_congr_r(x, B.Q.sub(t_c2, t_c0), B.Q.sub(B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c2)), B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0))),
      B.Q.sub_congr(t_c2, B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c2)), t_c0, B.Q.mul(beta, B.Q.mul(B.Q.sq(v), c0)), h_tc2, h_tc0)))
  +envC = {Con{x, Con{y, Con{v, Con{beta, Con{c0, Con{c1, Con{c2, Con{wxy, Con{wxra, Con{wxrb, Con{wyrb, Con{wyra, Nil{}}}}}}}}}}}}} : R.QEnv()}
  +ebv2 = {R.QMul{R.QV{3}, R.QExpr.sq(R.QV{2})} : R.QExpr}
  +hsC = {Con{R.EqHyp{R.QMul{R.QV{1}, ebv2}, R.QSub{R.QV{5}, R.QV{4}}, R.QSub{R.QSub{R.QV{8}, R.QV{7}}, R.QV{9}}, hD1},
          Con{R.EqHyp{R.QMul{R.QV{0}, ebv2}, R.QSub{R.QV{6}, R.QV{4}}, R.QSub{R.QSub{R.QV{10}, R.QV{7}}, R.QV{11}}, hD2}, Nil{}}} : List<&2, R.EqHyp<envC>>}
  h_cut_fin = R.Ring.q_eq_ideal(envC,
    R.QAdd{R.QMul{R.QV{1}, R.QSub{R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{5}}}, R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{4}}}}},
           R.QMul{R.QV{0}, R.QSub{R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{6}}}, R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QV{2}), R.QV{4}}}}}},
    R.QMul{R.QV{2},
      R.QAdd{R.QNeg{R.QMul{R.QMul{R.QV{3}, R.QV{2}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{7}}}},
             R.QMul{R.QMul{R.QV{3}, R.QV{2}}, R.QAdd{R.QMul{R.QV{1}, R.QSub{R.QV{8}, R.QV{9}}}, R.QMul{R.QV{0}, R.QSub{R.QV{10}, R.QV{11}}}}}}},
    hsC, {==})
  h_cut = B.Q.eq_trans(lhs_cut, lhs_cut_v,
    B.Q.mul(v, B.Q.add(B.Q.neg(B.Q.mul(B.Q.mul(beta, v), B.Q.mul(B.Q.add(x, y), wxy))),
                       B.Q.mul(B.Q.mul(beta, v), B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra)))))),
    h_cut_v, h_cut_fin)
  +t_vol_rhs = B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(x, y), B.Q.add(x, y)))
  +t_wxy_rhs = B.Q.mul(B.Q.mul(beta, v), B.Q.mul(B.Q.add(x, y), wxy))
  +t_ext_rhs = B.Q.mul(B.Q.mul(beta, v), B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))))
  h_comb = B.Q.add_congr(lhs_vol, B.Q.mul(v, t_vol_rhs), lhs_cut,
    B.Q.mul(v, B.Q.add(B.Q.neg(t_wxy_rhs), t_ext_rhs)), h_vol, h_cut)
  h_factor = R.Ring.q_eq({Con{v, Con{t_vol_rhs, Con{t_wxy_rhs, Con{t_ext_rhs, Nil{}}}}} : R.QEnv()},
    R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QAdd{R.QNeg{R.QV{2}}, R.QV{3}}}},
    R.QMul{R.QV{0}, R.QAdd{R.QSub{R.QV{1}, R.QV{2}}, R.QV{3}}}, {==})
  B.Q.eq_trans(
    B.Q.add(
      B.Q.mul(y, B.Q.sub(cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta),
                         cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta))),
      B.Q.mul(x, B.Q.sub(cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta),
                         cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta)))),
    B.Q.add(lhs_vol, lhs_cut),
    B.Q.mul(v, B.Q.add(B.Q.sub(t_vol_rhs, t_wxy_rhs), t_ext_rhs)),
    h_split,
    B.Q.eq_trans(B.Q.add(lhs_vol, lhs_cut),
      B.Q.add(B.Q.mul(v, t_vol_rhs), B.Q.mul(v, B.Q.add(B.Q.neg(t_wxy_rhs), t_ext_rhs))),
      B.Q.mul(v, B.Q.add(B.Q.sub(t_vol_rhs, t_wxy_rhs), t_ext_rhs)),
      h_comb, h_factor))

# THEOREM 3a (EXACT CUBIC UN-CROSSING IDENTITY ON ANY FINITE WEIGHTED GRAPH!):
def cubic_uncrossing_exact_identity(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>, +beta: B.Q) ->
  B.Q.eq(
    B.Q.add(
      B.Q.mul(quad_vol(~q, QY{}, vs),
        B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta),
                cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
      B.Q.mul(quad_vol(~q, QX{}, vs),
        B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta),
                cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)))),
    B.Q.mul(B.Q.add(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), B.Q.add(quad_vol(~q, QRA{}, vs), quad_vol(~q, QRB{}, vs))),
      B.Q.add(
        B.Q.sub(
          B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)))),
          B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), B.Q.add(quad_vol(~q, QRA{}, vs), quad_vol(~q, QRB{}, vs)))),
                  B.Q.mul(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), pair_weight(~q, QX{}, QY{}, es)))),
        B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(quad_vol(~q, QX{}, vs), quad_vol(~q, QY{}, vs)), B.Q.add(quad_vol(~q, QRA{}, vs), quad_vol(~q, QRB{}, vs)))),
          B.Q.add(B.Q.mul(quad_vol(~q, QY{}, vs), B.Q.sub(pair_weight(~q, QX{}, QRA{}, es), pair_weight(~q, QX{}, QRB{}, es))),
                  B.Q.mul(quad_vol(~q, QX{}, vs), B.Q.sub(pair_weight(~q, QY{}, QRB{}, es), pair_weight(~q, QY{}, QRA{}, es)))))))):
  +x = quad_vol(~q, QX{}, vs)
  +y = quad_vol(~q, QY{}, vs)
  +ra = quad_vol(~q, QRA{}, vs)
  +rb = quad_vol(~q, QRB{}, vs)
  +c0 = Ch.cut_weight(~(u => q_inA(q(u))), es)
  +c1 = Ch.cut_weight(~(u => q_inA1(q(u))), es)
  +c2 = Ch.cut_weight(~(u => q_inA2(q(u))), es)
  +h_e0 = cubic_energy_congr(Ch.vol_side(~(u => q_inA(q(u))), True{}, vs), B.Q.add(x, ra),
    Ch.vol_side(~(u => q_inA(q(u))), False{}, vs), B.Q.add(y, rb), c0, c0, beta,
    vol_A_true_eq(~q, vs), vol_A_false_eq(~q, vs), B.Q.eq_refl(c0))
  h_e1 = cubic_energy_congr(Ch.vol_side(~(u => q_inA1(q(u))), True{}, vs), ra,
    Ch.vol_side(~(u => q_inA1(q(u))), False{}, vs), B.Q.add(B.Q.add(x, y), rb), c1, c1, beta,
    vol_A1_true_eq(~q, vs), vol_A1_false_eq(~q, vs), B.Q.eq_refl(c1))
  h_e2 = cubic_energy_congr(Ch.vol_side(~(u => q_inA2(q(u))), True{}, vs), B.Q.add(B.Q.add(x, y), ra),
    Ch.vol_side(~(u => q_inA2(q(u))), False{}, vs), rb, c2, c2, beta,
    vol_A2_true_eq(~q, vs), vol_A2_false_eq(~q, vs), B.Q.eq_refl(c2))
  h_lhs_rw = B.Q.add_congr(
    B.Q.mul(y, B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
    B.Q.mul(y, B.Q.sub(cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta))),
    B.Q.mul(x, B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
    B.Q.mul(x, B.Q.sub(cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta))),
    B.Q.mul_congr_r(y,
      B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)),
      B.Q.sub(cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta)),
      B.Q.sub_congr(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta),
        cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta), h_e1, h_e0)),
    B.Q.mul_congr_r(x,
      B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)),
      B.Q.sub(cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta)),
      B.Q.sub_congr(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta),
        cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta), h_e2, h_e0)))
  B.Q.eq_trans(
    B.Q.add(
      B.Q.mul(y, B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
      B.Q.mul(x, B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)))),
    B.Q.add(
      B.Q.mul(y, B.Q.sub(cubic_energy(ra, B.Q.add(B.Q.add(x, y), rb), c1, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta))),
      B.Q.mul(x, B.Q.sub(cubic_energy(B.Q.add(B.Q.add(x, y), ra), rb, c2, beta), cubic_energy(B.Q.add(x, ra), B.Q.add(y, rb), c0, beta)))),
    B.Q.mul(B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb)),
      B.Q.add(
        B.Q.sub(
          B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(x, y), B.Q.add(x, y))),
          B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb))), B.Q.mul(B.Q.add(x, y), pair_weight(~q, QX{}, QY{}, es)))),
        B.Q.mul(B.Q.mul(beta, B.Q.add(B.Q.add(x, y), B.Q.add(ra, rb))),
          B.Q.add(B.Q.mul(y, B.Q.sub(pair_weight(~q, QX{}, QRA{}, es), pair_weight(~q, QX{}, QRB{}, es))),
                  B.Q.mul(x, B.Q.sub(pair_weight(~q, QY{}, QRB{}, es), pair_weight(~q, QY{}, QRA{}, es))))))),
    h_lhs_rw,
    cubic_uncrossing_poly(x, y, ra, rb, beta, c0, c1, c2,
      pair_weight(~q, QX{}, QY{}, es), pair_weight(~q, QX{}, QRA{}, es), pair_weight(~q, QX{}, QRB{}, es),
      pair_weight(~q, QY{}, QRB{}, es), pair_weight(~q, QY{}, QRA{}, es),
      cut_weight_A1_diff(~q, es), cut_weight_A2_diff(~q, es)))

# Constructive disjunction helper: if `y*d1 + x*d2 < 0` with `x > 0, y > 0`, then `d1 < 0 \/ d2 < 0`!
def q_nonneg_of_tri_r(+d: B.Q, t: B.POr<&2, &2, B.Q.eq(d, B.Q.zero()), B.Q.lt(B.Q.zero(), d)>) -> B.Q.nonneg(d):
  match t:
    case B.OrL{he}: B.Q.le_of_eq(B.Q.zero(), d, B.Q.eq_sym(d, B.Q.zero(), he))
    case B.OrR{hp}: B.Q.le_of_lt(B.Q.zero(), d, hp)

def neg_combo_witness.go(+x: B.Q, +y: B.Q, +d1: B.Q, +d2: B.Q, +hx: B.Q.pos(x), +hy: B.Q.pos(y),
  hNeg: B.Q.lt(B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2)), B.Q.zero()),
  t1: B.POr<&2, &2, B.Q.lt(d1, B.Q.zero()), B.POr<&2, &2, B.Q.eq(d1, B.Q.zero()), B.Q.lt(B.Q.zero(), d1)>>,
  t2: B.POr<&2, &2, B.Q.lt(d2, B.Q.zero()), B.POr<&2, &2, B.Q.eq(d2, B.Q.zero()), B.Q.lt(B.Q.zero(), d2)>>) ->
  B.POr<&2, &2, B.Q.lt(d1, B.Q.zero()), B.Q.lt(d2, B.Q.zero())>:
  match t1:
    case B.OrL{h1}:
      B.OrL{h1}
    case B.OrR{t1b}:
      match t2:
        case B.OrL{h2}:
          B.OrR{h2}
        case B.OrR{t2b}:
          h_d1_nn = q_nonneg_of_tri_r(d1, t1b)
          h_d2_nn = q_nonneg_of_tri_r(d2, t2b)
          h_sum_nn = B.Q.le_rw(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(),
            B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2)), B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2)),
            {==}, B.Q.eq_refl(B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2))),
            B.Q.le_add_le(B.Q.zero(), B.Q.mul(y, d1), B.Q.zero(), B.Q.mul(x, d2),
              B.Q.mul_nonneg(y, d1, B.Q.le_of_lt(B.Q.zero(), y, hy), h_d1_nn),
              B.Q.mul_nonneg(x, d2, B.Q.le_of_lt(B.Q.zero(), x, hx), h_d2_nn)))
          B.Empty.elim(B.POr<&2, &2, B.Q.lt(d1, B.Q.zero()), B.Q.lt(d2, B.Q.zero())>,
            B.Q.lt_not_le(B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2)), B.Q.zero(), hNeg, h_sum_nn))

def neg_combo_witness(+x: B.Q, +y: B.Q, +d1: B.Q, +d2: B.Q, +hx: B.Q.pos(x), +hy: B.Q.pos(y),
  hNeg: B.Q.lt(B.Q.add(B.Q.mul(y, d1), B.Q.mul(x, d2)), B.Q.zero())) ->
  B.POr<&2, &2, B.Q.lt(d1, B.Q.zero()), B.Q.lt(d2, B.Q.zero())>:
  neg_combo_witness.go(x, y, d1, d2, hx, hy, hNeg, B.Q.tri(d1, B.Q.zero()), B.Q.tri(d2, B.Q.zero()))

def q_lt_of_sub_neg(+a: B.Q, +b: B.Q, h: B.Q.lt(B.Q.sub(a, b), B.Q.zero())) -> B.Q.lt(a, b):
  h_pos = B.Q.pos_of_neg_lt(B.Q.sub(a, b), h)
  h_id = R.Ring.q_eq({Con{a, Con{b, Nil{}}} : R.QEnv()}, R.QNeg{R.QSub{R.QV{0}, R.QV{1}}}, R.QSub{R.QV{1}, R.QV{0}}, {==})
  B.Q.lt_of_pos_sub(a, b, B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.neg(B.Q.sub(a, b)), B.Q.sub(b, a), B.Q.eq_refl(B.Q.zero()), h_id, h_pos))

def neg_combo_to_lt(+a1: B.Q, +a2: B.Q, +a0: B.Q,
  w: B.POr<&2, &2, B.Q.lt(B.Q.sub(a1, a0), B.Q.zero()), B.Q.lt(B.Q.sub(a2, a0), B.Q.zero())>) ->
  B.POr<&2, &2, B.Q.lt(a1, a0), B.Q.lt(a2, a0)>:
  match w:
    case B.OrL{h1}: B.OrL{q_lt_of_sub_neg(a1, a0, h1)}
    case B.OrR{h2}: B.OrR{q_lt_of_sub_neg(a2, a0, h2)}

# THEOREM 3b (THE CONSTRUCTIVE EXPANDER ATOM UN-CROSSING THEOREM!):
# For ANY weighted graph `(vs, es)` and ANY cut `A` that slices an internal expander block `P`
# into nonempty pieces `X = P /\ A` (`x0 > 0`) and `Y = P /\ Abar` (`y0 > 0`):
#   Whenever `beta * (mu - 2*gamma*(1+gamma)) > 3*(1+gamma)^2`,
#   CONSTRUCTIVELY witnesses EITHER `Phi_2(A \ X) < Phi_2(A)` OR `Phi_2(A \/ Y) < Phi_2(A)`!
# Hence NO optimal binary mitosis cut can EVER split ANY prime expander atom `P`!
def expander_atom_uncrossing(~q: Nat -> Quad, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>,
  +beta: B.Q, +mu: B.Q, +gamma: B.Q, +x0: B.Q, +y0: B.Q,
  +hBeta: B.Q.pos(beta), +hGammaNN: B.Q.nonneg(gamma),
  +hX0: B.Q.pos(x0), +hY0: B.Q.pos(y0),
  +hXLo: B.Q.le(x0, quad_vol(~q, QX{}, vs)),
  +hYLo: B.Q.le(y0, quad_vol(~q, QY{}, vs)),
  +hXHi: B.Q.le(quad_vol(~q, QX{}, vs), B.Q.mul(B.Q.add(B.Q.one(), gamma), x0)),
  +hYHi: B.Q.le(quad_vol(~q, QY{}, vs), B.Q.mul(B.Q.add(B.Q.one(), gamma), y0)),
  +hRaNN: B.Q.nonneg(quad_vol(~q, QRA{}, vs)),
  +hRbNN: B.Q.nonneg(quad_vol(~q, QRB{}, vs)),
  +hExp: B.Q.le(B.Q.mul(mu, B.Q.mul(x0, y0)), B.Q.mul(B.Q.add(x0, y0), pair_weight(~q, QX{}, QY{}, es))),
  +hWxyNN: B.Q.nonneg(pair_weight(~q, QX{}, QY{}, es)),
  +hExtX: B.Q.le(pair_weight(~q, QX{}, QRA{}, es), B.Q.mul(gamma, x0)),
  +hExtY: B.Q.le(pair_weight(~q, QY{}, QRB{}, es), B.Q.mul(gamma, y0)),
  +hWxrbNN: B.Q.nonneg(pair_weight(~q, QX{}, QRB{}, es)),
  +hWyraNN: B.Q.nonneg(pair_weight(~q, QY{}, QRA{}, es)),
  +hPhase: B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
                  B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma)))))) ->
  B.POr<&2, &2,
    B.Q.lt(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)),
    B.Q.lt(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))>:
  +x = quad_vol(~q, QX{}, vs)
  +y = quad_vol(~q, QY{}, vs)
  +ra = quad_vol(~q, QRA{}, vs)
  +rb = quad_vol(~q, QRB{}, vs)
  +p = B.Q.add(x, y)
  +v = B.Q.add(p, B.Q.add(ra, rb))
  +wxy = pair_weight(~q, QX{}, QY{}, es)
  +wxra = pair_weight(~q, QX{}, QRA{}, es)
  +wxrb = pair_weight(~q, QX{}, QRB{}, es)
  +wyrb = pair_weight(~q, QY{}, QRB{}, es)
  +wyra = pair_weight(~q, QY{}, QRA{}, es)
  +g1 = B.Q.add(B.Q.one(), gamma)
  +hXPos = B.Q.lt_le_trans(B.Q.zero(), x0, x, hX0, hXLo)
  +hYPos = B.Q.lt_le_trans(B.Q.zero(), y0, y, hY0, hYLo)
  +hPPos = B.Q.pos_add_pos(x, y, hXPos, hYPos)
  +hRnn = B.Q.le_rw(B.Q.add(B.Q.zero(), B.Q.zero()), B.Q.zero(), B.Q.add(ra, rb), B.Q.add(ra, rb), {==}, B.Q.eq_refl(B.Q.add(ra, rb)),
    B.Q.le_add_le(B.Q.zero(), ra, B.Q.zero(), rb, hRaNN, hRbNN))
  +hPleV = B.Q.le_rw(B.Q.add(p, B.Q.zero()), p, B.Q.add(p, B.Q.add(ra, rb)), v, B.Q.add_zero_r(p), B.Q.eq_refl(v),
    B.Q.le_add_le(p, p, B.Q.zero(), B.Q.add(ra, rb), B.Q.le_refl(p), hRnn))
  +hVPos = B.Q.lt_le_trans(B.Q.zero(), p, v, hPPos, hPleV)
  +hG1Pos = B.Q.pos_add_nonneg(B.Q.one(), gamma, B.Q.pos_one(), hGammaNN)
  +hX0Y0Pos = B.Q.pos_mul_pos(x0, y0, hX0, hY0)
  +hBVPos = B.Q.pos_mul_pos(beta, v, hBeta, hVPos)
  # Bound 1: `3 * x * y * p <= 3 * (1+gamma)^2 * x0 * y0 * v`
  h_xy_le = B.Q.le_trans(B.Q.mul(x, y), B.Q.mul(B.Q.mul(g1, x0), y), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)),
    B.Q.le_mul_nonneg(x, B.Q.mul(g1, x0), y, hXHi, B.Q.le_of_lt(B.Q.zero(), y, hYPos)),
    B.Q.le_rw(B.Q.mul(y, B.Q.mul(g1, x0)), B.Q.mul(B.Q.mul(g1, x0), y),
      B.Q.mul(B.Q.mul(g1, y0), B.Q.mul(g1, x0)), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)),
      B.Q.mul_comm(y, B.Q.mul(g1, x0)), B.Q.mul_comm(B.Q.mul(g1, y0), B.Q.mul(g1, x0)),
      B.Q.le_mul_nonneg(y, B.Q.mul(g1, y0), B.Q.mul(g1, x0), hYHi, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(g1, x0), B.Q.pos_mul_pos(g1, x0, hG1Pos, hX0)))))
  h_xyp_le = B.Q.le_trans(B.Q.mul(B.Q.mul(x, y), p), B.Q.mul(B.Q.mul(x, y), v), B.Q.mul(B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)), v),
    B.Q.le_rw(B.Q.mul(p, B.Q.mul(x, y)), B.Q.mul(B.Q.mul(x, y), p), B.Q.mul(v, B.Q.mul(x, y)), B.Q.mul(B.Q.mul(x, y), v),
      B.Q.mul_comm(p, B.Q.mul(x, y)), B.Q.mul_comm(v, B.Q.mul(x, y)),
      B.Q.le_mul_nonneg(p, v, B.Q.mul(x, y), hPleV, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(x, y), B.Q.pos_mul_pos(x, y, hXPos, hYPos)))),
    B.Q.le_mul_nonneg(B.Q.mul(x, y), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)), v, h_xy_le, B.Q.le_of_lt(B.Q.zero(), v, hVPos)))
  h_b1 = B.Q.le_rw(
    B.Q.mul(B.Q.mul(B.Q.mul(x, y), p), B.Q.three()), B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(x, y), p)),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)), v), B.Q.three()), B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(B.Q.mul(x0, y0), v)),
    B.Q.mul_comm(B.Q.mul(B.Q.mul(x, y), p), B.Q.three()),
    R.Ring.q_eq({Con{g1, Con{x0, Con{y0, Con{v, Nil{}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{2}}}, R.QV{3}}, R.QC{B.Q.three()}},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{3}}}, {==}),
    B.Q.le_mul_nonneg(B.Q.mul(B.Q.mul(x, y), p), B.Q.mul(B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(g1, y0)), v), B.Q.three(),
      h_xyp_le, B.Q.le_of_dec(B.Q.zero(), B.Q.three(), {==})))
  # Bound 2: `mu * x0 * y0 <= (x0 + y0)*wxy <= p * wxy`  =>  `(beta*v)*(mu*x0*y0) <= (beta*v)*(p*wxy)`
  h_p0_le_p = B.Q.le_add_le(x0, x, y0, y, hXLo, hYLo)
  h_pwxy_ge = B.Q.le_trans(B.Q.mul(mu, B.Q.mul(x0, y0)), B.Q.mul(B.Q.add(x0, y0), wxy), B.Q.mul(p, wxy),
    hExp, B.Q.le_mul_nonneg(B.Q.add(x0, y0), p, wxy, h_p0_le_p, hWxyNN))
  h_b2 = B.Q.le_rw(
    B.Q.mul(B.Q.mul(mu, B.Q.mul(x0, y0)), B.Q.mul(beta, v)), B.Q.mul(B.Q.mul(beta, mu), B.Q.mul(B.Q.mul(x0, y0), v)),
    B.Q.mul(B.Q.mul(p, wxy), B.Q.mul(beta, v)), B.Q.mul(B.Q.mul(beta, v), B.Q.mul(p, wxy)),
    R.Ring.q_eq({Con{beta, Con{mu, Con{x0, Con{y0, Con{v, Nil{}}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}, R.QMul{R.QV{0}, R.QV{4}}},
      R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QMul{R.QV{2}, R.QV{3}}, R.QV{4}}}, {==}),
    B.Q.mul_comm(B.Q.mul(p, wxy), B.Q.mul(beta, v)),
    B.Q.le_mul_nonneg(B.Q.mul(mu, B.Q.mul(x0, y0)), B.Q.mul(p, wxy), B.Q.mul(beta, v), h_pwxy_ge, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(beta, v), hBVPos)))
  # Bound 3: `y*(wxra - wxrb) + x*(wyrb - wyra) <= y*wxra + x*wyrb <= 2*gamma*(1+gamma)*x0*y0`
  h_d1_le = B.Q.le_of_nonneg_sub(B.Q.sub(wxra, wxrb), wxra,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), wxrb, B.Q.sub(wxra, B.Q.sub(wxra, wxrb)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{wxra, Con{wxrb, Nil{}}} : R.QEnv()}, R.QV{1}, R.QSub{R.QV{0}, R.QSub{R.QV{0}, R.QV{1}}}, {==}), hWxrbNN))
  h_d2_le = B.Q.le_of_nonneg_sub(B.Q.sub(wyrb, wyra), wyrb,
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), wyra, B.Q.sub(wyrb, B.Q.sub(wyrb, wyra)), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{wyrb, Con{wyra, Nil{}}} : R.QEnv()}, R.QV{1}, R.QSub{R.QV{0}, R.QSub{R.QV{0}, R.QV{1}}}, {==}), hWyraNN))
  h_y_ext = B.Q.le_trans(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(y, B.Q.mul(gamma, x0)), B.Q.mul(B.Q.mul(g1, y0), B.Q.mul(gamma, x0)),
    B.Q.le_rw(B.Q.mul(B.Q.sub(wxra, wxrb), y), B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(B.Q.mul(gamma, x0), y), B.Q.mul(y, B.Q.mul(gamma, x0)),
      B.Q.mul_comm(B.Q.sub(wxra, wxrb), y), B.Q.mul_comm(B.Q.mul(gamma, x0), y),
      B.Q.le_mul_nonneg(B.Q.sub(wxra, wxrb), B.Q.mul(gamma, x0), y, B.Q.le_trans(B.Q.sub(wxra, wxrb), wxra, B.Q.mul(gamma, x0), h_d1_le, hExtX),
        B.Q.le_of_lt(B.Q.zero(), y, hYPos))),
    B.Q.le_mul_nonneg(y, B.Q.mul(g1, y0), B.Q.mul(gamma, x0), hYHi, B.Q.mul_nonneg(gamma, x0, hGammaNN, B.Q.le_of_lt(B.Q.zero(), x0, hX0))))
  h_x_ext = B.Q.le_trans(B.Q.mul(x, B.Q.sub(wyrb, wyra)), B.Q.mul(x, B.Q.mul(gamma, y0)), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(gamma, y0)),
    B.Q.le_rw(B.Q.mul(B.Q.sub(wyrb, wyra), x), B.Q.mul(x, B.Q.sub(wyrb, wyra)), B.Q.mul(B.Q.mul(gamma, y0), x), B.Q.mul(x, B.Q.mul(gamma, y0)),
      B.Q.mul_comm(B.Q.sub(wyrb, wyra), x), B.Q.mul_comm(B.Q.mul(gamma, y0), x),
      B.Q.le_mul_nonneg(B.Q.sub(wyrb, wyra), B.Q.mul(gamma, y0), x, B.Q.le_trans(B.Q.sub(wyrb, wyra), wyrb, B.Q.mul(gamma, y0), h_d2_le, hExtY),
        B.Q.le_of_lt(B.Q.zero(), x, hXPos))),
    B.Q.le_mul_nonneg(x, B.Q.mul(g1, x0), B.Q.mul(gamma, y0), hXHi, B.Q.mul_nonneg(gamma, y0, hGammaNN, B.Q.le_of_lt(B.Q.zero(), y0, hY0))))
  h_ext_sum = B.Q.le_rw(
    B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))),
    B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))),
    B.Q.add(B.Q.mul(B.Q.mul(g1, y0), B.Q.mul(gamma, x0)), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(gamma, y0))),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1), B.Q.mul(x0, y0)),
    B.Q.eq_refl(B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra)))),
    R.Ring.q_eq({Con{gamma, Con{g1, Con{x0, Con{y0, Nil{}}}}} : R.QEnv()},
      R.QAdd{R.QMul{R.QMul{R.QV{1}, R.QV{3}}, R.QMul{R.QV{0}, R.QV{2}}}, R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QMul{R.QV{0}, R.QV{3}}}},
      R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{3}}}, {==}),
    B.Q.le_add_le(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(B.Q.mul(g1, y0), B.Q.mul(gamma, x0)),
      B.Q.mul(x, B.Q.sub(wyrb, wyra)), B.Q.mul(B.Q.mul(g1, x0), B.Q.mul(gamma, y0)), h_y_ext, h_x_ext))
  h_b3 = B.Q.le_rw(
    B.Q.mul(B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))), B.Q.mul(beta, v)),
    B.Q.mul(B.Q.mul(beta, v), B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra)))),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1), B.Q.mul(x0, y0)), B.Q.mul(beta, v)),
    B.Q.mul(B.Q.mul(beta, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1)), B.Q.mul(B.Q.mul(x0, y0), v)),
    B.Q.mul_comm(B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))), B.Q.mul(beta, v)),
    R.Ring.q_eq({Con{beta, Con{gamma, Con{g1, Con{x0, Con{y0, Con{v, Nil{}}}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}, R.QMul{R.QV{3}, R.QV{4}}}, R.QMul{R.QV{0}, R.QV{5}}},
      R.QMul{R.QMul{R.QV{0}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QV{2}}}, R.QMul{R.QMul{R.QV{3}, R.QV{4}}, R.QV{5}}}, {==}),
    B.Q.le_mul_nonneg(B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))),
      B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1), B.Q.mul(x0, y0)), B.Q.mul(beta, v), h_ext_sum, B.Q.le_of_lt(B.Q.zero(), B.Q.mul(beta, v), hBVPos)))
  # Combine Bounds 1, 2, 3: bracket <= (3*g1^2 - beta*(mu - 2*gamma*g1)) * (x0*y0*v) < 0!
  +t1 = B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(x, y), p))
  +t2 = B.Q.mul(B.Q.mul(beta, v), B.Q.mul(p, wxy))
  +t3 = B.Q.mul(B.Q.mul(beta, v), B.Q.add(B.Q.mul(y, B.Q.sub(wxra, wxrb)), B.Q.mul(x, B.Q.sub(wyrb, wyra))))
  +xyv = B.Q.mul(B.Q.mul(x0, y0), v)
  +u1 = B.Q.mul(B.Q.mul(B.Q.three(), B.Q.sq(g1)), xyv)
  +u2 = B.Q.mul(B.Q.mul(beta, mu), xyv)
  +u3 = B.Q.mul(B.Q.mul(beta, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1)), xyv)
  # Note: t1 + t3 + u2 <= u1 + u3 + t2  =>  (t1 - t2) + t3 <= (u1 - u2) + u3!
  h_sum_all = B.Q.le_add_le(B.Q.add(t1, t3), B.Q.add(u1, u3), u2, t2,
    B.Q.le_add_le(t1, u1, t3, u3, h_b1, h_b3), h_b2)
  h_br_le = B.Q.le_of_nonneg_sub(B.Q.add(B.Q.sub(t1, t2), t3), B.Q.add(B.Q.sub(u1, u2), u3),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.add(B.Q.add(u1, u3), t2), B.Q.add(B.Q.add(t1, t3), u2)),
      B.Q.sub(B.Q.add(B.Q.sub(u1, u2), u3), B.Q.add(B.Q.sub(t1, t2), t3)),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{t1, Con{t2, Con{t3, Con{u1, Con{u2, Con{u3, Nil{}}}}}}} : R.QEnv()},
        R.QSub{R.QAdd{R.QAdd{R.QV{3}, R.QV{5}}, R.QV{1}}, R.QAdd{R.QAdd{R.QV{0}, R.QV{2}}, R.QV{4}}},
        R.QSub{R.QAdd{R.QSub{R.QV{3}, R.QV{4}}, R.QV{5}}, R.QAdd{R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}}}, {==}),
      B.Q.nonneg_sub_of_le(B.Q.add(B.Q.add(t1, t3), u2), B.Q.add(B.Q.add(u1, u3), t2), h_sum_all)))
  # Now (u1 - u2) + u3 == -(beta*(mu - 2*gamma*g1) - 3*g1^2) * xyv < 0!
  +gap_pos = B.Q.pos_sub_of_lt(B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))), hPhase)
  h_u_neg = B.Q.lt_neg_of_pos(B.Q.mul(B.Q.sub(B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))), B.Q.mul(B.Q.three(), B.Q.sq(g1))), xyv),
    B.Q.pos_mul_pos(B.Q.sub(B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))), B.Q.mul(B.Q.three(), B.Q.sq(g1))), xyv,
      gap_pos, B.Q.pos_mul_pos(B.Q.mul(x0, y0), v, hX0Y0Pos, hVPos)))
  h_u_eq = R.Ring.q_eq({Con{beta, Con{mu, Con{gamma, Con{g1, Con{xyv, Nil{}}}}}} : R.QEnv()},
    R.QNeg{R.QMul{R.QSub{R.QMul{R.QV{0}, R.QSub{R.QV{1}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}}}}, R.QMul{R.QC{B.Q.three()}, R.QExpr.sq(R.QV{3})}}, R.QV{4}}},
    R.QAdd{R.QSub{R.QMul{R.QMul{R.QC{B.Q.three()}, R.QExpr.sq(R.QV{3})}, R.QV{4}}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{4}}},
           R.QMul{R.QMul{R.QV{0}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{2}}, R.QV{3}}}, R.QV{4}}}, {==})
  h_br_neg = B.Q.le_lt_trans(B.Q.add(B.Q.sub(t1, t2), t3), B.Q.add(B.Q.sub(u1, u2), u3), B.Q.zero(),
    h_br_le, B.Q.lt_rw(
      B.Q.neg(B.Q.mul(B.Q.sub(B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))), B.Q.mul(B.Q.three(), B.Q.sq(g1))), xyv)),
      B.Q.add(B.Q.sub(u1, u2), u3), B.Q.zero(), B.Q.zero(), h_u_eq, B.Q.eq_refl(B.Q.zero()), h_u_neg))
  # Multiply by v > 0 -> v * bracket < 0, rewrite via cubic_uncrossing_exact_identity!
  h_vbr_neg = B.Q.lt_rw(
    B.Q.mul(v, B.Q.add(B.Q.sub(t1, t2), t3)),
    B.Q.add(
      B.Q.mul(y, B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
      B.Q.mul(x, B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)))),
    B.Q.mul(v, B.Q.zero()), B.Q.zero(),
    B.Q.eq_sym(
      B.Q.add(
        B.Q.mul(y, B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta))),
        B.Q.mul(x, B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)))),
      B.Q.mul(v, B.Q.add(B.Q.sub(t1, t2), t3)),
      cubic_uncrossing_exact_identity(~q, vs, es, beta)),
    B.Q.mul_zero_r(v),
    CM.q_lt_mul_pos_l(v, B.Q.add(B.Q.sub(t1, t2), t3), B.Q.zero(), hVPos, h_br_neg))
  # Extract constructive POr witness!
  neg_combo_to_lt(
    cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta),
    cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta),
    cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta),
    neg_combo_witness(x, y,
      B.Q.sub(cubic_mitosis_cost(~(u => q_inA1(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)),
      B.Q.sub(cubic_mitosis_cost(~(u => q_inA2(q(u))), vs, es, beta), cubic_mitosis_cost(~(u => q_inA(q(u))), vs, es, beta)),
      hXPos, hYPos, h_vbr_neg))

# COROLLARY 3c (Strict Expander Atom Irreducibility — Zero Balance Assumption!):
# For ANY weighted graph `(vs, es)` with `beta > 0`, `3 < mu * beta`, and ANY nontrivial cut `A`
# (`vol(A) > 0`, `vol(Abar) > 0`) satisfying the spectral gap `mu * (f_A^T D f_A) <= f_A^T L f_A`:
#   `Phi_2(V) < Phi_2(A, Abar)` STRICTLY!
def cubic_expander_strictly_prime(~inA: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>,
  +mu: B.Q, +beta: B.Q,
  +hBeta: B.Q.pos(beta),
  +hVaPos: B.Q.pos(Ch.vol_side(~inA, True{}, vs)),
  +hVbPos: B.Q.pos(Ch.vol_side(~inA, False{}, vs)),
  +hGapStrict: B.Q.lt(B.Q.three(), B.Q.mul(mu, beta)),
  hRayleigh: B.Q.le(
    B.Q.mul(mu, Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), vs)),
    Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, Ch.vol_side(~inA, True{}, vs), Ch.vol_side(~inA, False{}, vs), u)), es))) ->
  B.Q.lt(cubic_unified_cost(vs), cubic_mitosis_cost(~inA, vs, es, beta)):
  +va = Ch.vol_side(~inA, True{}, vs)
  +vb = Ch.vol_side(~inA, False{}, vs)
  +fnorm = Ch.weighted_norm_sq(~(u => Ch.cut_vec(~inA, va, vb, u)), vs)
  +flap = Ch.laplacian_quad(~(u => Ch.cut_vec(~inA, va, vb, u)), es)
  h_norm_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), fnorm,
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(fnorm, B.Q.mul(B.Q.mul(va, vb), B.Q.add(va, vb)), Ch.cut_vec_norm_eq(~inA, vs)),
    B.Q.pos_mul_pos(B.Q.mul(va, vb), B.Q.add(va, vb), B.Q.pos_mul_pos(va, vb, hVaPos, hVbPos), B.Q.pos_add_pos(va, vb, hVaPos, hVbPos)))
  h1 = CM.q_lt_mul_pos_r(fnorm, B.Q.three(), B.Q.mul(mu, beta), h_norm_pos, hGapStrict)
  h2 = B.Q.le_rw(B.Q.mul(B.Q.mul(mu, fnorm), beta), B.Q.mul(B.Q.mul(mu, beta), fnorm),
    B.Q.mul(flap, beta), B.Q.mul(beta, flap),
    R.Ring.q_eq({Con{mu, Con{fnorm, Con{beta, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QV{1}}, {==}),
    B.Q.mul_comm(flap, beta),
    B.Q.le_mul_nonneg(B.Q.mul(mu, fnorm), flap, beta, hRayleigh, B.Q.le_of_lt(B.Q.zero(), beta, hBeta)))
  h3 = B.Q.lt_le_trans(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(B.Q.mul(mu, beta), fnorm), B.Q.mul(beta, flap), h1, h2)
  h_pos = B.Q.pos_sub_of_lt(B.Q.mul(B.Q.three(), fnorm), B.Q.mul(beta, flap), h3)
  h_id = cubic_mitosis_exact_laplacian(~inA, vs, es, beta)
  +env = {Con{cubic_unified_cost(vs), Con{cubic_mitosis_cost(~inA, vs, es, beta), Con{B.Q.mul(B.Q.three(), fnorm), Con{B.Q.mul(beta, flap), Nil{}}}}} : R.QEnv()}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QV{2}, R.QV{3}}, h_id}, Nil{}} : List<&2, R.EqHyp<env>>}
  h_flip = R.Ring.q_eq_ideal(env, R.QSub{R.QV{3}, R.QV{2}}, R.QSub{R.QV{1}, R.QV{0}}, hs, {==})
  B.Q.lt_of_pos_sub(cubic_unified_cost(vs), cubic_mitosis_cost(~inA, vs, es, beta),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(beta, flap), B.Q.mul(B.Q.three(), fnorm)),
      B.Q.sub(cubic_mitosis_cost(~inA, vs, es, beta), cubic_unified_cost(vs)),
      B.Q.eq_refl(B.Q.zero()), h_flip, h_pos))

# ----------------------------------------------------------------------------
# 4. Cubic Phase Boundary (`mu > 2*gamma*(1+gamma)*(2+gamma)`),
#    Composite Reducibility, Hurwitz Networks & Jordan-Holder Tree Confluence!
# ----------------------------------------------------------------------------

# THEOREM 4a (Composite Union Reducibility — Weakly Coupled Unions MUST Split!):
# If a cluster `(vs, es)` contains a block `inP` with `0 < vol(P) <= vol(Pbar)`,
# `cut_weight(P) <= gamma * vol(P)`, `beta > 0`, and `2 * beta * gamma < 3`:
# then splitting off `P` STRICTLY lowers cubic mitosis energy:
#   `Phi_2(P, Pbar) < Phi_2(V)`!
def union_of_primes_is_reducible(~inP: Nat -> Bool, +vs: List<&2, Ch.WVertex>, +es: List<&2, Ch.WEdge>,
  +beta: B.Q, +gamma: B.Q,
  +hBeta: B.Q.pos(beta), +hGammaNN: B.Q.nonneg(gamma),
  +hPiPos: B.Q.pos(Ch.vol_side(~inP, True{}, vs)),
  +hBal: B.Q.le(Ch.vol_side(~inP, True{}, vs), Ch.vol_side(~inP, False{}, vs)),
  +hCutLe: B.Q.le(Ch.cut_weight(~inP, es), B.Q.mul(gamma, Ch.vol_side(~inP, True{}, vs))),
  +hRed: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.three())) ->
  B.Q.lt(cubic_mitosis_cost(~inP, vs, es, beta), cubic_unified_cost(vs)):
  +pi = Ch.vol_side(~inP, True{}, vs)
  +r = Ch.vol_side(~inP, False{}, vs)
  +u = B.Q.add(pi, r)
  +cw = Ch.cut_weight(~inP, es)
  +hRPos = B.Q.lt_le_trans(B.Q.zero(), pi, r, hPiPos, hBal)
  +hUPos = B.Q.pos_add_pos(pi, r, hPiPos, hRPos)
  +hPiRPos = B.Q.pos_mul_pos(pi, r, hPiPos, hRPos)
  # u = pi + r <= r + r == 2*r
  h_u_le_2r = B.Q.le_rw(B.Q.add(pi, r), u, B.Q.add(r, r), B.Q.mul(B.Q.two(), r),
    B.Q.eq_refl(u), R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==}),
    B.Q.le_add_le(pi, r, r, r, hBal, B.Q.le_refl(r)))
  # u * cw <= u * (gamma * pi) <= (2*r) * (gamma * pi) == (2*gamma)*(pi*r)
  h_ucw_le = B.Q.le_trans(B.Q.mul(u, cw), B.Q.mul(u, B.Q.mul(gamma, pi)), B.Q.mul(B.Q.mul(B.Q.two(), r), B.Q.mul(gamma, pi)),
    B.Q.le_rw(B.Q.mul(cw, u), B.Q.mul(u, cw), B.Q.mul(B.Q.mul(gamma, pi), u), B.Q.mul(u, B.Q.mul(gamma, pi)),
      B.Q.mul_comm(cw, u), B.Q.mul_comm(B.Q.mul(gamma, pi), u),
      B.Q.le_mul_nonneg(cw, B.Q.mul(gamma, pi), u, hCutLe, B.Q.le_of_lt(B.Q.zero(), u, hUPos))),
    B.Q.le_mul_nonneg(u, B.Q.mul(B.Q.two(), r), B.Q.mul(gamma, pi), h_u_le_2r,
      B.Q.mul_nonneg(gamma, pi, hGammaNN, B.Q.le_of_lt(B.Q.zero(), pi, hPiPos))))
  # beta * (u * cw) <= (2*beta*gamma) * (pi*r) < 3 * (pi*r)
  h_bucw_le = B.Q.le_rw(
    B.Q.mul(B.Q.mul(u, cw), beta), B.Q.mul(beta, B.Q.mul(u, cw)),
    B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), r), B.Q.mul(gamma, pi)), beta), B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.mul(pi, r)),
    B.Q.mul_comm(B.Q.mul(u, cw), beta),
    R.Ring.q_eq({Con{beta, Con{gamma, Con{pi, Con{r, Nil{}}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}}, R.QV{0}},
      R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{3}}}, {==}),
    B.Q.le_mul_nonneg(B.Q.mul(u, cw), B.Q.mul(B.Q.mul(B.Q.two(), r), B.Q.mul(gamma, pi)), beta, h_ucw_le, B.Q.le_of_lt(B.Q.zero(), beta, hBeta)))
  h_bucw_lt = B.Q.le_lt_trans(B.Q.mul(beta, B.Q.mul(u, cw)), B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.mul(pi, r)),
    B.Q.mul(B.Q.three(), B.Q.mul(pi, r)), h_bucw_le,
    CM.q_lt_mul_pos_r(B.Q.mul(pi, r), B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.three(), hPiRPos, hRed))
  # Multiply by u > 0: beta * (u^2 * cw) < 3 * (pi * r * u)
  h_mul_u = B.Q.lt_rw(
    B.Q.mul(B.Q.mul(beta, B.Q.mul(u, cw)), u), B.Q.mul(beta, B.Q.mul(B.Q.sq(u), cw)),
    B.Q.mul(B.Q.mul(B.Q.three(), B.Q.mul(pi, r)), u), B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(pi, r), u)),
    R.Ring.q_eq({Con{beta, Con{u, Con{cw, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{0}, R.QMul{R.QV{1}, R.QV{2}}}, R.QV{1}}, R.QMul{R.QV{0}, R.QMul{R.QExpr.sq(R.QV{1}), R.QV{2}}}, {==}),
    R.Ring.q_eq({Con{pi, Con{r, Con{u, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{0}, R.QV{1}}}, R.QV{2}}, R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}}, {==}),
    CM.q_lt_mul_pos_r(u, B.Q.mul(beta, B.Q.mul(u, cw)), B.Q.mul(B.Q.three(), B.Q.mul(pi, r)), hUPos, h_bucw_lt))
  # Bridge to Phi_2(V) - Phi_2(P, Pbar) == 3*(pi*r*u) - beta*(u^2*cw) > 0!
  h_vpart = Ch.vol_partition_eq(~inP, vs)
  h_vt3 = q_cube_congr(Ch.vol_total(vs), u, B.Q.eq_sym(u, Ch.vol_total(vs), h_vpart))
  +env = {Con{pi, Con{r, Con{cw, Con{beta, Con{cubic_unified_cost(vs), Nil{}}}}}} : R.QEnv()}
  +eu = {R.QAdd{R.QV{0}, R.QV{1}} : R.QExpr}
  +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QV{4}, R.QMul{eu, R.QMul{eu, eu}}, h_vt3}, Nil{}} : List<&2, R.EqHyp<env>>}
  h_gap_eq = R.Ring.q_eq_ideal(env,
    R.QSub{R.QV{4}, R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{0}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QV{1}}}},
                           R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(eu), R.QV{2}}}}},
    R.QSub{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, eu}}, R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(eu), R.QV{2}}}},
    hs, {==})
  B.Q.lt_of_pos_sub(cubic_mitosis_cost(~inP, vs, es, beta), cubic_unified_cost(vs),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(pi, r), u)), B.Q.mul(beta, B.Q.mul(B.Q.sq(u), cw))),
      B.Q.sub(cubic_unified_cost(vs), cubic_mitosis_cost(~inP, vs, es, beta)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(cubic_unified_cost(vs), cubic_mitosis_cost(~inP, vs, es, beta)),
        B.Q.sub(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(pi, r), u)), B.Q.mul(beta, B.Q.mul(B.Q.sq(u), cw))), h_gap_eq),
      B.Q.pos_sub_of_lt(B.Q.mul(beta, B.Q.mul(B.Q.sq(u), cw)), B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(pi, r), u)), h_mul_u)))

# Helper for Theorem 4b: given `pD` (witnessing `D = mu - 2*gamma*(1+gamma) > 0`) and
# `p2g` (witnessing `2*gamma > 0`), construct the exact midpoint `beta* = (beta_min + beta_max)/2`!
def phase_boundary.build(+mu: B.Q, +gamma: B.Q, +hGamma: B.Q.pos(gamma),
  +hBound: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma)), B.Q.add(B.Q.two(), gamma)), mu),
  wD: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))>,
  w2g: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), B.Q.mul(B.Q.two(), gamma))>) ->
  B.PEx<&2, &2, B.Q, beta =>
    B.PAnd<&2, &2, B.Q.pos(beta),
      B.PAnd<&2, &2,
        B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
               B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
        B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.three())>>>:
  match wD w2g:
    case B.ExIntro{+pD, +hD_eq} B.ExIntro{+p2g, +h2g_eq}:
      +g1 = B.Q.add(B.Q.one(), gamma)
      +d = B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1))
      +g2 = B.Q.mul(B.Q.two(), gamma)
      +bmin = B.Q.div_posq(B.Q.mul(B.Q.three(), B.Q.sq(g1)), pD)
      +bmax = B.Q.div_posq(B.Q.three(), p2g)
      +bstar = B.Q.mul(B.Q.half(), B.Q.add(bmin, bmax))
      # Exact cancellations: `d * bmin == 3*g1^2` and `g2 * bmax == 3`!
      +h_d_bmin = B.Q.eq_trans(B.Q.mul(d, bmin), B.Q.mul(B.Q.of_posq(pD), bmin), B.Q.mul(B.Q.three(), B.Q.sq(g1)),
        B.Q.mul_congr(d, B.Q.of_posq(pD), bmin, bmin, B.Q.eq_sym(B.Q.of_posq(pD), d, hD_eq), B.Q.eq_refl(bmin)),
        B.Q.div_posq_cancel_left(pD, B.Q.mul(B.Q.three(), B.Q.sq(g1))))
      +h_g2_bmax = B.Q.eq_trans(B.Q.mul(g2, bmax), B.Q.mul(B.Q.of_posq(p2g), bmax), B.Q.three(),
        B.Q.mul_congr(g2, B.Q.of_posq(p2g), bmax, bmax, B.Q.eq_sym(B.Q.of_posq(p2g), g2, h2g_eq), B.Q.eq_refl(bmax)),
        B.Q.div_posq_cancel_left(p2g, B.Q.three()))
      # Prove `2*gamma*g1^2 < d` from `hBound`:
      +h_g1_pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
      +h_g2_pos = B.Q.pos_mul_pos(B.Q.two(), gamma, B.Q.pos_two(), hGamma)
      +h_gap_d = B.Q.lt_of_pos_sub(B.Q.mul(g2, B.Q.sq(g1)), d,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
          B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1), B.Q.add(B.Q.two(), gamma))),
          B.Q.sub(d, B.Q.mul(g2, B.Q.sq(g1))),
          B.Q.eq_refl(B.Q.zero()),
          R.Ring.q_eq({Con{mu, Con{gamma, Nil{}}} : R.QEnv()},
            R.QSub{R.QV{0}, R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}, R.QAdd{R.QC{B.Q.two()}, R.QV{1}}}},
            R.QSub{R.QSub{R.QV{0}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}},
                   R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QExpr.sq(R.QAdd{R.QC{B.Q.one()}, R.QV{1}})}}, {==}),
          B.Q.pos_sub_of_lt(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), g1), B.Q.add(B.Q.two(), gamma)), mu, hBound)))
      +h_d_pos = q_lt_trans(B.Q.zero(), B.Q.mul(g2, B.Q.sq(g1)), d,
        B.Q.pos_mul_pos(g2, B.Q.sq(g1), h_g2_pos, B.Q.pos_sq(g1, h_g1_pos)), h_gap_d)
      # Multiply `2*gamma*g1^2 < d` by `3 > 0`: `bmin * (d*g2) < bmax * (d*g2)` -> `bmin < bmax`!
      h_scaled = CM.q_lt_mul_pos_l(B.Q.three(), B.Q.mul(g2, B.Q.sq(g1)), d, B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), h_gap_d)
      +env_s = {Con{bmin, Con{bmax, Con{d, Con{g2, Con{g1, Nil{}}}}}} : R.QEnv()}
      +hs_L = {Con{R.EqHyp{R.QV{3}, R.QMul{R.QV{2}, R.QV{0}}, R.QMul{R.QC{B.Q.three()}, R.QExpr.sq(R.QV{4})}, h_d_bmin}, Nil{}} : List<&2, R.EqHyp<env_s>>}
      +hs_R = {Con{R.EqHyp{R.QV{2}, R.QMul{R.QV{3}, R.QV{1}}, R.QC{B.Q.three()}, h_g2_bmax}, Nil{}} : List<&2, R.EqHyp<env_s>>}
      h_lhs_eq = R.Ring.q_eq_ideal(env_s, R.QMul{R.QV{0}, R.QMul{R.QV{2}, R.QV{3}}}, R.QMul{R.QC{B.Q.three()}, R.QMul{R.QV{3}, R.QExpr.sq(R.QV{4})}}, hs_L, {==})
      h_rhs_eq = R.Ring.q_eq_ideal(env_s, R.QMul{R.QV{1}, R.QMul{R.QV{2}, R.QV{3}}}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}, hs_R, {==})
      +h_bmin_lt_bmax = Ch.q_lt_cancel_pos(bmin, bmax, B.Q.mul(d, g2), B.Q.pos_mul_pos(d, g2, h_d_pos, h_g2_pos),
        B.Q.lt_rw(B.Q.mul(B.Q.three(), B.Q.mul(g2, B.Q.sq(g1))), B.Q.mul(bmin, B.Q.mul(d, g2)),
          B.Q.mul(B.Q.three(), d), B.Q.mul(bmax, B.Q.mul(d, g2)),
          B.Q.eq_sym(B.Q.mul(bmin, B.Q.mul(d, g2)), B.Q.mul(B.Q.three(), B.Q.mul(g2, B.Q.sq(g1))), h_lhs_eq),
          B.Q.eq_sym(B.Q.mul(bmax, B.Q.mul(d, g2)), B.Q.mul(B.Q.three(), d), h_rhs_eq), h_scaled))
      # Midpoint strictly lies inside `(bmin, bmax)`:
      +h_diff_pos = B.Q.pos_sub_of_lt(bmin, bmax, h_bmin_lt_bmax)
      +h_half_diff = B.Q.pos_mul_pos(B.Q.half(), B.Q.sub(bmax, bmin), B.Q.pos_half(), h_diff_pos)
      +h_bmin_lt_star = B.Q.lt_of_pos_sub(bmin, bstar,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.half(), B.Q.sub(bmax, bmin)), B.Q.sub(bstar, bmin),
          B.Q.eq_refl(B.Q.zero()),
          R.Ring.q_eq({Con{bmin, Con{bmax, Nil{}}} : R.QEnv()},
            R.QMul{R.QC{B.Q.half()}, R.QSub{R.QV{1}, R.QV{0}}},
            R.QSub{R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{0}}, {==}), h_half_diff))
      +h_star_lt_bmax = B.Q.lt_of_pos_sub(bstar, bmax,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.half(), B.Q.sub(bmax, bmin)), B.Q.sub(bmax, bstar),
          B.Q.eq_refl(B.Q.zero()),
          R.Ring.q_eq({Con{bmin, Con{bmax, Nil{}}} : R.QEnv()},
            R.QMul{R.QC{B.Q.half()}, R.QSub{R.QV{1}, R.QV{0}}},
            R.QSub{R.QV{1}, R.QMul{R.QC{B.Q.half()}, R.QAdd{R.QV{0}, R.QV{1}}}}, {==}), h_half_diff))
      # 1. `0 < bstar` (since `0 < 3*g1^2 == d*bmin`, cancelling `d > 0` gives `0 < bmin < bstar`):
      h_bmin_pos = Ch.q_lt_cancel_pos(B.Q.zero(), bmin, d, h_d_pos,
        B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), d), B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(bmin, d),
          B.Q.eq_sym(B.Q.mul(B.Q.zero(), d), B.Q.zero(), B.Q.mul_zero_l(d)),
          B.Q.eq_trans(B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(d, bmin), B.Q.mul(bmin, d),
            B.Q.eq_sym(B.Q.mul(d, bmin), B.Q.mul(B.Q.three(), B.Q.sq(g1)), h_d_bmin), B.Q.mul_comm(d, bmin)),
          B.Q.pos_mul_pos(B.Q.three(), B.Q.sq(g1), B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}), B.Q.pos_sq(g1, h_g1_pos))))
      h_bstar_pos = q_lt_trans(B.Q.zero(), bmin, bstar, h_bmin_pos, h_bmin_lt_star)
      # 2. `3*g1^2 < bstar * d`:
      h_cond1 = B.Q.lt_rw(B.Q.mul(bmin, d), B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul(bstar, d), B.Q.mul(bstar, d),
        B.Q.eq_trans(B.Q.mul(bmin, d), B.Q.mul(d, bmin), B.Q.mul(B.Q.three(), B.Q.sq(g1)), B.Q.mul_comm(bmin, d), h_d_bmin),
        B.Q.eq_refl(B.Q.mul(bstar, d)), CM.q_lt_mul_pos_r(d, bmin, bstar, h_d_pos, h_bmin_lt_star))
      # 3. `2 * bstar * gamma < 3`:
      h_cond2 = B.Q.lt_rw(B.Q.mul(bstar, g2), B.Q.mul(B.Q.mul(B.Q.two(), bstar), gamma), B.Q.mul(bmax, g2), B.Q.three(),
        R.Ring.q_eq({Con{bstar, Con{gamma, Nil{}}} : R.QEnv()},
          R.QMul{R.QV{0}, R.QMul{R.QC{B.Q.two()}, R.QV{1}}}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QV{1}}, {==}),
        B.Q.eq_trans(B.Q.mul(bmax, g2), B.Q.mul(g2, bmax), B.Q.three(), B.Q.mul_comm(bmax, g2), h_g2_bmax),
        CM.q_lt_mul_pos_r(g2, bstar, bmax, h_g2_pos, h_star_lt_bmax))
      B.ExIntro{bstar, B.AndIntro{h_bstar_pos, B.AndIntro{h_cond1, h_cond2}}}

# THEOREM 4b (THE EXACT CUBIC PHASE BOUNDARY FOR UNIQUE SPECTRAL PRIME FACTORIZATION!):
# Whenever `mu > 2 * gamma * (1 + gamma) * (2 + gamma)` (with `gamma > 0`),
# CONSTRUCTIVELY produces an explicit mitosis penalty `beta > 0` satisfying BOTH:
#   (1) Atom Un-Crossing & Expander Irreducibility: `beta * (mu - 2*gamma*(1+gamma)) > 3*(1+gamma)^2`
#   (2) Composite Union Reducibility:               `2 * beta * gamma < 3`!
def spectral_factorization_phase_boundary(+mu: B.Q, +gamma: B.Q, +hGamma: B.Q.pos(gamma),
  +hBound: B.Q.lt(B.Q.mul(B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma)), B.Q.add(B.Q.two(), gamma)), mu)) ->
  B.PEx<&2, &2, B.Q, beta =>
    B.PAnd<&2, &2, B.Q.pos(beta),
      B.PAnd<&2, &2,
        B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), gamma))),
               B.Q.mul(beta, B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), gamma), B.Q.add(B.Q.one(), gamma))))),
        B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), beta), gamma), B.Q.three())>>>:
  +g1 = B.Q.add(B.Q.one(), gamma)
  +g2 = B.Q.mul(B.Q.two(), gamma)
  +h_g1_pos = B.Q.pos_add_pos(B.Q.one(), gamma, B.Q.pos_one(), hGamma)
  +h_g2_pos = B.Q.pos_mul_pos(B.Q.two(), gamma, B.Q.pos_two(), hGamma)
  h_d_pos = q_lt_trans(B.Q.zero(), B.Q.mul(g2, B.Q.sq(g1)), B.Q.sub(mu, B.Q.mul(g2, g1)),
    B.Q.pos_mul_pos(g2, B.Q.sq(g1), h_g2_pos, B.Q.pos_sq(g1, h_g1_pos)),
    B.Q.lt_of_pos_sub(B.Q.mul(g2, B.Q.sq(g1)), B.Q.sub(mu, B.Q.mul(g2, g1)),
      B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
        B.Q.sub(mu, B.Q.mul(B.Q.mul(g2, g1), B.Q.add(B.Q.two(), gamma))),
        B.Q.sub(B.Q.sub(mu, B.Q.mul(g2, g1)), B.Q.mul(g2, B.Q.sq(g1))),
        B.Q.eq_refl(B.Q.zero()),
        R.Ring.q_eq({Con{mu, Con{gamma, Nil{}}} : R.QEnv()},
          R.QSub{R.QV{0}, R.QMul{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}, R.QAdd{R.QC{B.Q.two()}, R.QV{1}}}},
          R.QSub{R.QSub{R.QV{0}, R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}}},
                 R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{1}}, R.QExpr.sq(R.QAdd{R.QC{B.Q.one()}, R.QV{1}})}}, {==}),
        B.Q.pos_sub_of_lt(B.Q.mul(B.Q.mul(g2, g1), B.Q.add(B.Q.two(), gamma)), mu, hBound))))
  phase_boundary.build(mu, gamma, hGamma, hBound, B.Q.pos_of_qpos(B.Q.sub(mu, B.Q.mul(g2, g1)), h_d_pos), B.Q.pos_of_qpos(g2, h_g2_pos))

# THEOREM 4c (HURWITZ PRIME-SHELL NETWORKS LIE STRICTLY INSIDE THE UNIQUE FACTORIZATION WINDOW!):
# For EVERY odd Hurwitz prime shell (`mu >= 4/7`) coupled with up to `gamma = 1/10` (10% cross-prime leak),
# `beta = 12` simultaneously enforces Atom Un-Crossing AND Composite Reducibility!
def q_tenth() -> B.Q: B.Q{B.Z.one(), B.Pos.mul(B.Pos.two(), B.Pos.five())}
def q_twelve() -> B.Q: B.Q.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.four()))

def hurwitz_network_unique_factorization(+mu: B.Q, +hHurwitz: B.Q.le(Ch.qFourSevenths(), mu)) ->
  B.PAnd<&2, &2,
    B.Q.lt(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), q_tenth()))),
           B.Q.mul(q_twelve(), B.Q.sub(mu, B.Q.mul(B.Q.mul(B.Q.two(), q_tenth()), B.Q.add(B.Q.one(), q_tenth()))))),
    B.Q.lt(B.Q.mul(B.Q.mul(B.Q.two(), q_twelve()), q_tenth()), B.Q.three())>:
  +g = q_tenth()
  +b = q_twelve()
  +leak = B.Q.mul(B.Q.mul(B.Q.two(), g), B.Q.add(B.Q.one(), g))
  # Check at mu = 4/7: 3*(1.1)^2 = 3.63 < 12 * (4/7 - 0.22) = 12 * (246/700) = 2952/700 = 4.217!
  h_base = B.Q.lt_of_dec(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), g))),
    B.Q.mul(b, B.Q.sub(Ch.qFourSevenths(), leak)), {==})
  h_sub_le = B.Q.le_of_nonneg_sub(B.Q.sub(Ch.qFourSevenths(), leak), B.Q.sub(mu, leak),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(mu, Ch.qFourSevenths()), B.Q.sub(B.Q.sub(mu, leak), B.Q.sub(Ch.qFourSevenths(), leak)),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{mu, Con{Ch.qFourSevenths(), Con{leak, Nil{}}}} : R.QEnv()},
        R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QSub{R.QV{0}, R.QV{2}}, R.QSub{R.QV{1}, R.QV{2}}}, {==}),
      B.Q.nonneg_sub_of_le(Ch.qFourSevenths(), mu, hHurwitz)))
  h_mul_le = B.Q.le_rw(B.Q.mul(B.Q.sub(Ch.qFourSevenths(), leak), b), B.Q.mul(b, B.Q.sub(Ch.qFourSevenths(), leak)),
    B.Q.mul(B.Q.sub(mu, leak), b), B.Q.mul(b, B.Q.sub(mu, leak)),
    B.Q.mul_comm(B.Q.sub(Ch.qFourSevenths(), leak), b), B.Q.mul_comm(B.Q.sub(mu, leak), b),
    B.Q.le_mul_nonneg(B.Q.sub(Ch.qFourSevenths(), leak), B.Q.sub(mu, leak), b, h_sub_le, B.Q.le_of_dec(B.Q.zero(), b, {==})))
  B.AndIntro{B.Q.lt_le_trans(B.Q.mul(B.Q.three(), B.Q.sq(B.Q.add(B.Q.one(), g))),
          B.Q.mul(b, B.Q.sub(Ch.qFourSevenths(), leak)), B.Q.mul(b, B.Q.sub(mu, leak)), h_base, h_mul_le),
        B.Q.lt_of_dec(B.Q.mul(B.Q.mul(B.Q.two(), b), g), B.Q.three(), {==})}

# THEOREM 4d (INDUCTIVE JORDAN-HOLDER / CONFLUENCE THEOREM FOR OPTIMAL MITOSIS TREES!):
# Any binary mitosis tree over a finite bitmask `m : List<&2, Bool>` of planted prime atoms
# whose internal splits respect every atom (enforced by Theorem 3b `expander_atom_uncrossing`)
# and whose leaves are irreducible singletons (enforced by Theorem 4a + Corollary 3c)
# terminates with the EXACT UNIQUE multiset of prime leaves — every atom in `m` appears as a
# leaf EXACTLY ONCE, regardless of tree shape, split order, or tie-breaking!

type MitosisTree is Data:
  MitLeaf{mask: List<&2, Bool>}
  MitSplit{mask: List<&2, Bool>, left: MitosisTree, right: MitosisTree}

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def mask_count(m: List<&2, Bool>) -> Nat:
  match m:
    case Nil{}: 0n
    case Con{b, rest}: Nat.add(bool_to_nat(b), mask_count(rest))

def mask_get(m: List<&2, Bool>, idx: Nat) -> Bool:
  match m idx:
    case Nil{} _: False{}
    case Con{b, _} 0n: b
    case Con{_, rest} 1n+k: mask_get(rest, k)

def mask_eq(a: List<&2, Bool>, b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{x, xs} Con{y, ys}: Bool.and(Bool.not(Bool.xor(x, y)), mask_eq(xs, ys))
    case _ _: False{}

def disjoint_union(m: List<&2, Bool>, l: List<&2, Bool>, r: List<&2, Bool>) -> Bool:
  match m l r:
    case Nil{} Nil{} Nil{}: True{}
    case Con{bm, ms} Con{+bl, ls} Con{+br, rs}:
      Bool.and(
        Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))),
        disjoint_union(ms, ls, rs))
    case _ _ _: False{}

def mtree_root(t: MitosisTree) -> List<&2, Bool>:
  match t:
    case MitLeaf{m}: m
    case MitSplit{m, _, _}: m

# Does a mask `m` contain atom `idx`? (Count how many leaves of `t` contain atom `idx`!)
def leaf_hits(t: MitosisTree, +idx: Nat) -> Nat:
  match t:
    case MitLeaf{m}: bool_to_nat(mask_get(m, idx))
    case MitSplit{_, l, r}: Nat.add(leaf_hits(l, idx), leaf_hits(r, idx))

# Total number of leaves in `t`
def mtree_leaf_count(t: MitosisTree) -> Nat:
  match t:
    case MitLeaf{_}: 1n
    case MitSplit{_, l, r}: Nat.add(mtree_leaf_count(l), mtree_leaf_count(r))

# Inductive proof witness that `t` is a valid optimal atom-preserving mitosis tree over `m`!
def ValidMitosisTree(m: List<&2, Bool>, t: MitosisTree) -> Data:
  match t:
    case MitLeaf{ml}:
      B.PAnd<&2, &2, {ml == m : List<&2, Bool>}, {mask_count(m) == 1n : Nat}>
    case MitSplit{ms, tl, tr}:
      B.PAnd<&2, &2,
        {ms == m : List<&2, Bool>},
        B.PAnd<&2, &2,
          {disjoint_union(m, mtree_root(tl), mtree_root(tr)) == True{} : Bool},
          B.PAnd<&2, &2,
            ValidMitosisTree(mtree_root(tl), tl),
            ValidMitosisTree(mtree_root(tr), tr)>>>

def bool_and_l(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a b h:
    case True{} _ h: {==}
    case False{} _ h: h

def bool_and_r(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a b h:
    case True{} True{} h: {==}
    case True{} False{} h: h
    case False{} b h: B.Empty.elim({b == True{} : Bool}, B.Bool.false_ne_true(h))

def bit_disjoint_add(bm: Bool, bl: Bool, br: Bool,
  h: {Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))) == True{} : Bool}) ->
  {Nat.add(bool_to_nat(bl), bool_to_nat(br)) == bool_to_nat(bm) : Nat}:
  match bm bl br h:
    case False{} False{} False{} h: {==}
    case True{} True{} False{} h: {==}
    case True{} False{} True{} h: {==}
    case False{} True{} False{} h: B.Empty.elim({1n == 0n : Nat}, B.Bool.false_ne_true(h))
    case False{} False{} True{} h: B.Empty.elim({1n == 0n : Nat}, B.Bool.false_ne_true(h))
    case False{} True{} True{} h: B.Empty.elim({2n == 0n : Nat}, B.Bool.false_ne_true(h))
    case True{} False{} False{} h: B.Empty.elim({0n == 1n : Nat}, B.Bool.false_ne_true(h))
    case True{} True{} True{} h: B.Empty.elim({2n == 1n : Nat}, B.Bool.false_ne_true(h))

def disjoint_union_get(m: List<&2, Bool>, l: List<&2, Bool>, r: List<&2, Bool>, idx: Nat,
  h: {disjoint_union(m, l, r) == True{} : Bool}) ->
  {Nat.add(bool_to_nat(mask_get(l, idx)), bool_to_nat(mask_get(r, idx))) == bool_to_nat(mask_get(m, idx)) : Nat}:
  match m l r idx h:
    case Nil{} Nil{} Nil{} _ h: {==}
    case Con{+bm, +ms} Con{+bl, +ls} Con{+br, +rs} 0n h:
      bit_disjoint_add(bm, bl, br, bool_and_l(Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))), disjoint_union(ms, ls, rs), h))
    case Con{+bm, +ms} Con{+bl, +ls} Con{+br, +rs} 1n+k h:
      disjoint_union_get(ms, ls, rs, k, bool_and_r(Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))), disjoint_union(ms, ls, rs), h))
    case Nil{} Con{bl, ls} r idx h: B.Empty.elim({Nat.add(bool_to_nat(mask_get(Con{bl, ls}, idx)), bool_to_nat(mask_get(r, idx))) == bool_to_nat(mask_get(Nil{}, idx)) : Nat}, B.Bool.false_ne_true(h))
    case Nil{} Nil{} Con{br, rs} idx h: B.Empty.elim({Nat.add(bool_to_nat(mask_get(Nil{}, idx)), bool_to_nat(mask_get(Con{br, rs}, idx))) == bool_to_nat(mask_get(Nil{}, idx)) : Nat}, B.Bool.false_ne_true(h))
    case Con{bm, ms} Nil{} r idx h: B.Empty.elim({Nat.add(bool_to_nat(mask_get(Nil{}, idx)), bool_to_nat(mask_get(r, idx))) == bool_to_nat(mask_get(Con{bm, ms}, idx)) : Nat}, B.Bool.false_ne_true(h))
    case Con{bm, ms} Con{bl, ls} Nil{} idx h: B.Empty.elim({Nat.add(bool_to_nat(mask_get(Con{bl, ls}, idx)), bool_to_nat(mask_get(Nil{}, idx))) == bool_to_nat(mask_get(Con{bm, ms}, idx)) : Nat}, B.Bool.false_ne_true(h))

def nat_add_succ_r(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat, Nat, t => 1n+t, Nat.add(k, 1n+b), 1n+Nat.add(k, b), nat_add_succ_r(k, b))

def nat_add_left_comm(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+k:
      Equal.trans(Nat, 1n+Nat.add(k, Nat.add(b, c)), 1n+Nat.add(b, Nat.add(k, c)), Nat.add(b, 1n+Nat.add(k, c)),
        Equal.cong(Nat, Nat, t => 1n+t, Nat.add(k, Nat.add(b, c)), Nat.add(b, Nat.add(k, c)), nat_add_left_comm(k, b, c)),
        Equal.sym(Nat, Nat.add(b, 1n+Nat.add(k, c)), 1n+Nat.add(b, Nat.add(k, c)), nat_add_succ_r(b, Nat.add(k, c))))

def nat_add_interchange(+a: Nat, +b: Nat, +c: Nat, +d: Nat) ->
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  match a:
    case 0n:
      nat_add_left_comm(b, c, d)
    case 1n+k:
      Equal.cong(Nat, Nat, t => 1n+t, Nat.add(Nat.add(k, b), Nat.add(c, d)), Nat.add(Nat.add(k, c), Nat.add(b, d)),
        nat_add_interchange(k, b, c, d))

def disjoint_union_count(m: List<&2, Bool>, l: List<&2, Bool>, r: List<&2, Bool>,
  +h: {disjoint_union(m, l, r) == True{} : Bool}) ->
  {Nat.add(mask_count(l), mask_count(r)) == mask_count(m) : Nat}:
  match m l r h:
    case Nil{} Nil{} Nil{} h: {==}
    case Con{+bm, +ms} Con{+bl, +ls} Con{+br, +rs} +h:
      hb = bit_disjoint_add(bm, bl, br, bool_and_l(Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))), disjoint_union(ms, ls, rs), h))
      hr = disjoint_union_count(ms, ls, rs, bool_and_r(Bool.and(Bool.not(Bool.xor(bm, Bool.or(bl, br))), Bool.not(Bool.and(bl, br))), disjoint_union(ms, ls, rs), h))
      Equal.trans(Nat,
        Nat.add(Nat.add(bool_to_nat(bl), mask_count(ls)), Nat.add(bool_to_nat(br), mask_count(rs))),
        Nat.add(Nat.add(bool_to_nat(bl), bool_to_nat(br)), Nat.add(mask_count(ls), mask_count(rs))),
        Nat.add(bool_to_nat(bm), mask_count(ms)),
        nat_add_interchange(bool_to_nat(bl), mask_count(ls), bool_to_nat(br), mask_count(rs)),
        Equal.trans(Nat,
          Nat.add(Nat.add(bool_to_nat(bl), bool_to_nat(br)), Nat.add(mask_count(ls), mask_count(rs))),
          Nat.add(bool_to_nat(bm), Nat.add(mask_count(ls), mask_count(rs))),
          Nat.add(bool_to_nat(bm), mask_count(ms)),
          Equal.cong(Nat, Nat, t => Nat.add(t, Nat.add(mask_count(ls), mask_count(rs))), Nat.add(bool_to_nat(bl), bool_to_nat(br)), bool_to_nat(bm), hb),
          Equal.cong(Nat, Nat, t => Nat.add(bool_to_nat(bm), t), Nat.add(mask_count(ls), mask_count(rs)), mask_count(ms), hr)))
    case Nil{} Con{bl, ls} r h: B.Empty.elim({Nat.add(mask_count(Con{bl, ls}), mask_count(r)) == mask_count(Nil{}) : Nat}, B.Bool.false_ne_true(h))
    case Nil{} Nil{} Con{br, rs} h: B.Empty.elim({Nat.add(mask_count(Nil{}), mask_count(Con{br, rs})) == mask_count(Nil{}) : Nat}, B.Bool.false_ne_true(h))
    case Con{bm, ms} Nil{} r h: B.Empty.elim({Nat.add(mask_count(Nil{}), mask_count(r)) == mask_count(Con{bm, ms}) : Nat}, B.Bool.false_ne_true(h))
    case Con{bm, ms} Con{bl, ls} Nil{} h: B.Empty.elim({Nat.add(mask_count(Con{bl, ls}), mask_count(Nil{})) == mask_count(Con{bm, ms}) : Nat}, B.Bool.false_ne_true(h))

# JORDAN-HOLDER UNIQUENESS PART 1: Every prime atom `idx` in `m` lands in EXACTLY ONE singleton leaf!
def optimal_mitosis_tree_unique_primes(t: MitosisTree, +m: List<&2, Bool>, v: ValidMitosisTree(m, t), +idx: Nat) ->
  {leaf_hits(t, idx) == bool_to_nat(mask_get(m, idx)) : Nat}:
  match t v:
    case MitLeaf{ml} B.AndIntro{hEq, _}:
      Equal.cong(List<&2, Bool>, Nat, xs => bool_to_nat(mask_get(xs, idx)), ml, m, hEq)
    case MitSplit{ms, +tl, +tr} B.AndIntro{_, B.AndIntro{hPart, B.AndIntro{hL, hR}}}:
      eL = optimal_mitosis_tree_unique_primes(tl, mtree_root(tl), hL, idx)
      eR = optimal_mitosis_tree_unique_primes(tr, mtree_root(tr), hR, idx)
      Equal.trans(Nat, Nat.add(leaf_hits(tl, idx), leaf_hits(tr, idx)),
        Nat.add(bool_to_nat(mask_get(mtree_root(tl), idx)), bool_to_nat(mask_get(mtree_root(tr), idx))),
        bool_to_nat(mask_get(m, idx)),
        Equal.trans(Nat, Nat.add(leaf_hits(tl, idx), leaf_hits(tr, idx)),
          Nat.add(bool_to_nat(mask_get(mtree_root(tl), idx)), leaf_hits(tr, idx)),
          Nat.add(bool_to_nat(mask_get(mtree_root(tl), idx)), bool_to_nat(mask_get(mtree_root(tr), idx))),
          Equal.cong(Nat, Nat, k => Nat.add(k, leaf_hits(tr, idx)), leaf_hits(tl, idx), bool_to_nat(mask_get(mtree_root(tl), idx)), eL),
          Equal.cong(Nat, Nat, k => Nat.add(bool_to_nat(mask_get(mtree_root(tl), idx)), k), leaf_hits(tr, idx), bool_to_nat(mask_get(mtree_root(tr), idx)), eR)),
        disjoint_union_get(m, mtree_root(tl), mtree_root(tr), idx, hPart))

# JORDAN-HOLDER UNIQUENESS PART 2: Total leaf count ALWAYS equals exact number of prime atoms!
def optimal_mitosis_tree_leaf_count(t: MitosisTree, +m: List<&2, Bool>, v: ValidMitosisTree(m, t)) ->
  {mtree_leaf_count(t) == mask_count(m) : Nat}:
  match t v:
    case MitLeaf{ml} B.AndIntro{_, hCount}:
      Equal.sym(Nat, mask_count(m), 1n, hCount)
    case MitSplit{ms, +tl, +tr} B.AndIntro{_, B.AndIntro{hPart, B.AndIntro{hL, hR}}}:
      eL = optimal_mitosis_tree_leaf_count(tl, mtree_root(tl), hL)
      eR = optimal_mitosis_tree_leaf_count(tr, mtree_root(tr), hR)
      Equal.trans(Nat, Nat.add(mtree_leaf_count(tl), mtree_leaf_count(tr)),
        Nat.add(mask_count(mtree_root(tl)), mask_count(mtree_root(tr))), mask_count(m),
        Equal.trans(Nat, Nat.add(mtree_leaf_count(tl), mtree_leaf_count(tr)),
          Nat.add(mask_count(mtree_root(tl)), mtree_leaf_count(tr)), Nat.add(mask_count(mtree_root(tl)), mask_count(mtree_root(tr))),
          Equal.cong(Nat, Nat, k => Nat.add(k, mtree_leaf_count(tr)), mtree_leaf_count(tl), mask_count(mtree_root(tl)), eL),
          Equal.cong(Nat, Nat, k => Nat.add(mask_count(mtree_root(tl)), k), mtree_leaf_count(tr), mask_count(mtree_root(tr)), eR)),
        disjoint_union_count(m, mtree_root(tl), mtree_root(tr), hPart))

# CONFLUENCE COROLLARY: ANY two valid optimal mitosis trees `t1, t2` over `m` produce the
# EXACT SAME multiset of prime expander leaves!
def mitosis_tree_confluence(+m: List<&2, Bool>, +t1: MitosisTree, +t2: MitosisTree,
  v1: ValidMitosisTree(m, t1), v2: ValidMitosisTree(m, t2), +idx: Nat) ->
  {leaf_hits(t1, idx) == leaf_hits(t2, idx) : Nat}:
  Equal.trans(Nat, leaf_hits(t1, idx), bool_to_nat(mask_get(m, idx)), leaf_hits(t2, idx),
    optimal_mitosis_tree_unique_primes(t1, m, v1, idx),
    Equal.sym(Nat, leaf_hits(t2, idx), bool_to_nat(mask_get(m, idx)), optimal_mitosis_tree_unique_primes(t2, m, v2, idx)))

# ----------------------------------------------------------------------------
# 5. Sharp Counterexample: Non-Unique Prime Factorization of C_4 at beta = 2!
#    Exhaustively verified over ALL 2^4 = 16 cuts of C_4 and ALL 4 cuts of K_2!
# ----------------------------------------------------------------------------

def c4_vs() -> List<&2, Ch.WVertex>:
  Con{Ch.WV{0n, B.Q.two()}, Con{Ch.WV{1n, B.Q.two()}, Con{Ch.WV{2n, B.Q.two()}, Con{Ch.WV{3n, B.Q.two()}, Nil{}}}}}

def c4_es() -> List<&2, Ch.WEdge>:
  Con{Ch.WE{0n, 1n, B.Q.one()}, Con{Ch.WE{1n, 2n, B.Q.one()}, Con{Ch.WE{2n, 3n, B.Q.one()}, Con{Ch.WE{3n, 0n, B.Q.one()}, Nil{}}}}}

def k2_vs() -> List<&2, Ch.WVertex>:
  Con{Ch.WV{0n, B.Q.one()}, Con{Ch.WV{1n, B.Q.one()}, Nil{}}}

def k2_es() -> List<&2, Ch.WEdge>:
  Con{Ch.WE{0n, 1n, B.Q.one()}, Nil{}}

# Two crossing globally optimal cuts of C_4:
#   H = {0, 1} vs {2, 3}   (Energy = 4^3 + 4^3 + 2 * 8^2 * 2 = 384 < 512)
#   V = {0, 3} vs {1, 2}   (Energy = 4^3 + 4^3 + 2 * 8^2 * 2 = 384 < 512)
def c4_cut_H(u: Nat) -> Bool:
  match u:
    case 0n: True{}
    case 1n: True{}
    case _: False{}

def c4_cut_V(u: Nat) -> Bool:
  match u:
    case 0n: True{}
    case 3n: True{}
    case _: False{}

def c4_cost_of_bits(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool) -> B.Q:
  va = Ch.vol_side.step(Bool.not(Bool.xor(b0, True{})), B.Q.two(),
         Ch.vol_side.step(Bool.not(Bool.xor(b1, True{})), B.Q.two(),
           Ch.vol_side.step(Bool.not(Bool.xor(b2, True{})), B.Q.two(),
             Ch.vol_side.step(Bool.not(Bool.xor(b3, True{})), B.Q.two(), B.Q.zero()))))
  vb = Ch.vol_side.step(Bool.not(Bool.xor(b0, False{})), B.Q.two(),
         Ch.vol_side.step(Bool.not(Bool.xor(b1, False{})), B.Q.two(),
           Ch.vol_side.step(Bool.not(Bool.xor(b2, False{})), B.Q.two(),
             Ch.vol_side.step(Bool.not(Bool.xor(b3, False{})), B.Q.two(), B.Q.zero()))))
  cw = Ch.cut_weight.step(Bool.xor(b0, b1), B.Q.one(),
         Ch.cut_weight.step(Bool.xor(b1, b2), B.Q.one(),
           Ch.cut_weight.step(Bool.xor(b2, b3), B.Q.one(),
             Ch.cut_weight.step(Bool.xor(b3, b0), B.Q.one(), B.Q.zero()))))
  cubic_energy(va, vb, cw, B.Q.two())

def c4_min_all_16(b0: Bool, b1: Bool, b2: Bool, b3: Bool) ->
  B.Q.le(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(b0, b1, b2, b3)):
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}: B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, False{}, False{}, False{}), {==})
    case False{} False{} False{} True{}:  B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, False{}, False{}, True{}), {==})
    case False{} False{} True{} False{}:  B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, False{}, True{}, False{}), {==})
    case False{} False{} True{} True{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, False{}, True{}, True{}), {==})
    case False{} True{} False{} False{}:  B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, True{}, False{}, False{}), {==})
    case False{} True{} False{} True{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, True{}, False{}, True{}), {==})
    case False{} True{} True{} False{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, True{}, True{}, False{}), {==})
    case False{} True{} True{} True{}:    B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(False{}, True{}, True{}, True{}), {==})
    case True{} False{} False{} False{}:  B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, False{}, False{}, False{}), {==})
    case True{} False{} False{} True{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, False{}, False{}, True{}), {==})
    case True{} False{} True{} False{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, False{}, True{}, False{}), {==})
    case True{} False{} True{} True{}:    B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, False{}, True{}, True{}), {==})
    case True{} True{} False{} False{}:   B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, True{}, False{}, False{}), {==})
    case True{} True{} False{} True{}:    B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, True{}, False{}, True{}), {==})
    case True{} True{} True{} False{}:    B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, True{}, True{}, False{}), {==})
    case True{} True{} True{} True{}:     B.Q.le_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cost_of_bits(True{}, True{}, True{}, True{}), {==})

# GLOBAL OPTIMALITY OF CUT H OVER EVERY PREDICATE `f : Nat -> Bool`!
def c4_cut_H_globally_optimal(~f: Nat -> Bool) ->
  B.Q.le(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()),
         cubic_mitosis_cost(~f, c4_vs(), c4_es(), B.Q.two())):
  c4_min_all_16(f(0n), f(1n), f(2n), f(3n))

def c4_cut_V_eq_H() ->
  B.Q.eq(cubic_mitosis_cost(~c4_cut_V, c4_vs(), c4_es(), B.Q.two()),
         cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two())):
  {==}

def c4_cut_V_globally_optimal(~f: Nat -> Bool) ->
  B.Q.le(cubic_mitosis_cost(~c4_cut_V, c4_vs(), c4_es(), B.Q.two()),
         cubic_mitosis_cost(~f, c4_vs(), c4_es(), B.Q.two())):
  B.Q.le_rw(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()),
    cubic_mitosis_cost(~c4_cut_V, c4_vs(), c4_es(), B.Q.two()),
    cubic_mitosis_cost(~f, c4_vs(), c4_es(), B.Q.two()),
    cubic_mitosis_cost(~f, c4_vs(), c4_es(), B.Q.two()),
    B.Q.eq_sym(cubic_mitosis_cost(~c4_cut_V, c4_vs(), c4_es(), B.Q.two()), cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), c4_cut_V_eq_H()),
    B.Q.eq_refl(cubic_mitosis_cost(~f, c4_vs(), c4_es(), B.Q.two())),
    c4_cut_H_globally_optimal(~f))

def c4_strictly_reducible() ->
  B.Q.lt(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), cubic_unified_cost(c4_vs())):
  B.Q.lt_of_dec(cubic_mitosis_cost(~c4_cut_H, c4_vs(), c4_es(), B.Q.two()), cubic_unified_cost(c4_vs()), {==})

# EXHAUSTIVE IRREDUCIBILITY OF EVERY K_2 LEAF AT beta = 2 (8 <= 8, 8 < 10)!
def k2_cost_of_bits(+b0: Bool, +b1: Bool) -> B.Q:
  va = Ch.vol_side.step(Bool.not(Bool.xor(b0, True{})), B.Q.one(),
         Ch.vol_side.step(Bool.not(Bool.xor(b1, True{})), B.Q.one(), B.Q.zero()))
  vb = Ch.vol_side.step(Bool.not(Bool.xor(b0, False{})), B.Q.one(),
         Ch.vol_side.step(Bool.not(Bool.xor(b1, False{})), B.Q.one(), B.Q.zero()))
  cw = Ch.cut_weight.step(Bool.xor(b0, b1), B.Q.one(), B.Q.zero())
  cubic_energy(va, vb, cw, B.Q.two())

def k2_irred_all_4(b0: Bool, b1: Bool) ->
  B.Q.le(cubic_unified_cost(k2_vs()), k2_cost_of_bits(b0, b1)):
  match b0 b1:
    case False{} False{}: B.Q.le_of_dec(cubic_unified_cost(k2_vs()), k2_cost_of_bits(False{}, False{}), {==})
    case False{} True{}:  B.Q.le_of_dec(cubic_unified_cost(k2_vs()), k2_cost_of_bits(False{}, True{}), {==})
    case True{} False{}:  B.Q.le_of_dec(cubic_unified_cost(k2_vs()), k2_cost_of_bits(True{}, False{}), {==})
    case True{} True{}:   B.Q.le_of_dec(cubic_unified_cost(k2_vs()), k2_cost_of_bits(True{}, True{}), {==})

def k2_atom_globally_irreducible(~f: Nat -> Bool) ->
  B.Q.le(cubic_unified_cost(k2_vs()), cubic_mitosis_cost(~f, k2_vs(), k2_es(), B.Q.two())):
  k2_irred_all_4(f(0n), f(1n))

# THE TWO OPTIMAL FACTORIZATIONS ARE GENUINELY CROSSING / DISTINCT:
# Vertex 0 is grouped with 1 in H, and separated from 1 in V!
def c4_factorizations_are_distinct() ->
  B.PAnd<&2, &1, {c4_cut_H(0n) == c4_cut_V(0n) : Bool}, B.Not({c4_cut_H(1n) == c4_cut_V(1n) : Bool})>:
  B.AndIntro{{==}, h => B.Bool.true_ne_false(h)}

# ----------------------------------------------------------------------------
# 6. Coupled Proper-Time Localization Phase Transition
#    Governed by the EXACT SAME boundary-to-interior ratio `gamma >= 0`!
#      `1 - k * gamma <= r^k <= 1 / (1 + k * gamma)`  where `(1 + gamma)*r == 1`!
# ----------------------------------------------------------------------------

# Bernoulli Lower Bound for `(1 - eta)^k >= 1 - k * eta` for ALL `0 <= eta <= 1` and `k : Nat`!
def bernoulli_sub_ge(+eta: B.Q, +h0: B.Q.nonneg(eta), +h1: B.Q.le(eta, B.Q.one()), +k: Nat) ->
  B.Q.le(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)), CM.q_pow(B.Q.sub(B.Q.one(), eta), k)):
  match k:
    case 0n:
      B.Q.le_of_eq(B.Q.sub(B.Q.one(), B.Q.mul(B.Q.zero(), eta)), B.Q.one(),
        R.Ring.q_eq({Con{eta, Nil{}} : R.QEnv()}, R.QSub{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.zero()}, R.QV{0}}}, R.QC{B.Q.one()}, {==}))
    case 1n+m:
      +r = B.Q.sub(B.Q.one(), eta)
      +qm = CM.q_of_nat(m)
      +h_r_nn = B.Q.nonneg_sub_of_le(eta, B.Q.one(), h1)
      h_ih = bernoulli_sub_ge(eta, h0, h1, m)
      # (1 - eta)*(1 - m*eta) <= (1 - eta)*r^m
      h_step = B.Q.le_rw(B.Q.mul(B.Q.sub(B.Q.one(), B.Q.mul(qm, eta)), r), B.Q.mul(r, B.Q.sub(B.Q.one(), B.Q.mul(qm, eta))),
        B.Q.mul(CM.q_pow(r, m), r), B.Q.mul(r, CM.q_pow(r, m)),
        B.Q.mul_comm(B.Q.sub(B.Q.one(), B.Q.mul(qm, eta)), r), B.Q.mul_comm(CM.q_pow(r, m), r),
        B.Q.le_mul_nonneg(B.Q.sub(B.Q.one(), B.Q.mul(qm, eta)), CM.q_pow(r, m), r, h_ih, h_r_nn))
      # 1 - (1 + m)*eta <= (1 - eta)*(1 - m*eta) because RHS - LHS == m * eta^2 >= 0!
      h_extra = B.Q.mul_nonneg(qm, B.Q.sq(eta), MP.q_of_nat_nonneg(m), B.Q.mul_nonneg(eta, eta, h0, h0))
      +h_succ = MP.q_of_nat_succ_eq(m)
      +env = {Con{eta, Con{qm, Con{CM.q_of_nat(1n+m), Nil{}}}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QV{0}, R.QV{2}, R.QAdd{R.QC{B.Q.one()}, R.QV{1}}, h_succ}, Nil{}} : List<&2, R.EqHyp<env>>}
      h_diff_eq = R.Ring.q_eq_ideal(env,
        R.QSub{R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QSub{R.QC{B.Q.one()}, R.QMul{R.QV{1}, R.QV{0}}}},
               R.QSub{R.QC{B.Q.one()}, R.QMul{R.QV{2}, R.QV{0}}}},
        R.QMul{R.QV{1}, R.QExpr.sq(R.QV{0})}, hs, {==})
      h_low = B.Q.le_of_nonneg_sub(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+m), eta)),
        B.Q.mul(r, B.Q.sub(B.Q.one(), B.Q.mul(qm, eta))),
        B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(qm, B.Q.sq(eta)),
          B.Q.sub(B.Q.mul(r, B.Q.sub(B.Q.one(), B.Q.mul(qm, eta))), B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+m), eta))),
          B.Q.eq_refl(B.Q.zero()),
          B.Q.eq_sym(B.Q.sub(B.Q.mul(r, B.Q.sub(B.Q.one(), B.Q.mul(qm, eta))), B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+m), eta))),
            B.Q.mul(qm, B.Q.sq(eta)), h_diff_eq), h_extra))
      B.Q.le_trans(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(1n+m), eta)),
        B.Q.mul(r, B.Q.sub(B.Q.one(), B.Q.mul(qm, eta))), B.Q.mul(r, CM.q_pow(r, m)), h_low, h_step)

# THEOREM 6a (EXACT COUPLED PROPER-TIME SANDWICH!):
# For ANY boundary-to-interior coupling `gamma >= 0` and per-step coupled retention `r = 1/(1 + gamma)`:
#   `1 - k * gamma <= r^k`   AND   `(1 + k * gamma) * r^k <= 1`!
def coupled_proper_time_sandwich(+gamma: B.Q, +r: B.Q, +hG: B.Q.nonneg(gamma),
  +hInv: B.Q.eq(B.Q.mul(B.Q.add(B.Q.one(), gamma), r), B.Q.one()), +k: Nat) ->
  B.PAnd<&2, &2,
    B.Q.le(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)),
    B.Q.le(B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)), B.Q.one())>:
  +g1 = B.Q.add(B.Q.one(), gamma)
  +hG1Pos = B.Q.pos_add_nonneg(B.Q.one(), gamma, B.Q.pos_one(), hG)
  # First prove `0 < r` and `r <= 1`:
  +hRPos = Ch.q_lt_cancel_pos(B.Q.zero(), r, g1, hG1Pos,
    B.Q.lt_rw(B.Q.zero(), B.Q.mul(B.Q.zero(), g1), B.Q.one(), B.Q.mul(r, g1),
      B.Q.eq_sym(B.Q.mul(B.Q.zero(), g1), B.Q.zero(), B.Q.mul_zero_l(g1)),
      B.Q.eq_trans(B.Q.one(), B.Q.mul(g1, r), B.Q.mul(r, g1), B.Q.eq_sym(B.Q.mul(g1, r), B.Q.one(), hInv), B.Q.mul_comm(g1, r)),
      B.Q.pos_one()))
  +hG1Ge1 = B.Q.le_rw(B.Q.add(B.Q.one(), B.Q.zero()), B.Q.one(), g1, g1, B.Q.add_zero_r(B.Q.one()), B.Q.eq_refl(g1),
    B.Q.le_add_le(B.Q.one(), B.Q.one(), B.Q.zero(), gamma, B.Q.le_refl(B.Q.one()), hG))
  +hRLe1 = Ch.q_le_cancel_pos(r, B.Q.one(), g1, hG1Pos,
    B.Q.le_rw(B.Q.one(), B.Q.mul(r, g1), g1, B.Q.mul(B.Q.one(), g1),
      B.Q.eq_trans(B.Q.one(), B.Q.mul(g1, r), B.Q.mul(r, g1), B.Q.eq_sym(B.Q.mul(g1, r), B.Q.one(), hInv), B.Q.mul_comm(g1, r)),
      B.Q.eq_sym(B.Q.mul(B.Q.one(), g1), g1, B.Q.mul_one_l(g1)), hG1Ge1))
  # LOWER BOUND: let `eta = 1 - r`. Then `0 <= eta <= 1` and `eta == gamma * r <= gamma`!
  +eta = B.Q.sub(B.Q.one(), r)
  h_eta_nn = B.Q.nonneg_sub_of_le(r, B.Q.one(), hRLe1)
  h_eta_le1 = B.Q.le_of_nonneg_sub(eta, B.Q.one(),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), r, B.Q.sub(B.Q.one(), eta), B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()}, R.QV{0}, R.QSub{R.QC{B.Q.one()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}, {==}),
      B.Q.le_of_lt(B.Q.zero(), r, hRPos)))
  +env_e = {Con{gamma, Con{r, Nil{}}} : R.QEnv()}
  +hs_e = {Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QAdd{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}}, R.QC{B.Q.one()}, hInv}, Nil{}} : List<&2, R.EqHyp<env_e>>}
  h_eta_eq_gr = R.Ring.q_eq_ideal(env_e, R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QMul{R.QV{0}, R.QV{1}}, hs_e, {==})
  h_eta_le_g = B.Q.le_rw(B.Q.mul(r, gamma), eta, B.Q.mul(B.Q.one(), gamma), gamma,
    B.Q.eq_trans(B.Q.mul(r, gamma), B.Q.mul(gamma, r), eta, B.Q.mul_comm(r, gamma), B.Q.eq_sym(eta, B.Q.mul(gamma, r), h_eta_eq_gr)),
    B.Q.mul_one_l(gamma), B.Q.le_mul_nonneg(r, B.Q.one(), gamma, hRLe1, hG))
  h_keta_le_kg = B.Q.le_rw(B.Q.mul(eta, CM.q_of_nat(k)), B.Q.mul(CM.q_of_nat(k), eta),
    B.Q.mul(gamma, CM.q_of_nat(k)), B.Q.mul(CM.q_of_nat(k), gamma),
    B.Q.mul_comm(eta, CM.q_of_nat(k)), B.Q.mul_comm(gamma, CM.q_of_nat(k)),
    B.Q.le_mul_nonneg(eta, gamma, CM.q_of_nat(k), h_eta_le_g, MP.q_of_nat_nonneg(k)))
  h_1mkg_le_1mke = B.Q.le_of_nonneg_sub(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)),
    B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.mul(CM.q_of_nat(k), gamma), B.Q.mul(CM.q_of_nat(k), eta)),
      B.Q.sub(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)), B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma))),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{B.Q.mul(CM.q_of_nat(k), gamma), Con{B.Q.mul(CM.q_of_nat(k), eta), Nil{}}} : R.QEnv()},
        R.QSub{R.QV{0}, R.QV{1}}, R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}, {==}),
      B.Q.nonneg_sub_of_le(B.Q.mul(CM.q_of_nat(k), eta), B.Q.mul(CM.q_of_nat(k), gamma), h_keta_le_kg)))
  h_r_eq_1me = R.Ring.q_eq({Con{r, Nil{}} : R.QEnv()}, R.QSub{R.QC{B.Q.one()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}}, R.QV{0}, {==})
  h_bern_lo = B.Q.le_rw(
    B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)), B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)),
    CM.q_pow(B.Q.sub(B.Q.one(), eta), k), CM.q_pow(r, k),
    B.Q.eq_refl(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta))),
    MP.q_pow_congr_base(B.Q.sub(B.Q.one(), eta), r, h_r_eq_1me, k),
    bernoulli_sub_ge(eta, h_eta_nn, h_eta_le1, k))
  h_lower = B.Q.le_trans(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)),
    B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), eta)), CM.q_pow(r, k), h_1mkg_le_1mke, h_bern_lo)
  # UPPER BOUND: `(1 + k*gamma) * r^k <= (1 + gamma)^k * r^k == ((1+gamma)*r)^k == 1^k == 1`!
  h_rk_nn = B.Q.le_of_lt(B.Q.zero(), CM.q_pow(r, k), CM.q_pow_pos(r, hRPos, k))
  h_prod_1 = B.Q.eq_trans(B.Q.mul(CM.q_pow(g1, k), CM.q_pow(r, k)), CM.q_pow(B.Q.mul(g1, r), k), B.Q.one(),
    B.Q.eq_sym(CM.q_pow(B.Q.mul(g1, r), k), B.Q.mul(CM.q_pow(g1, k), CM.q_pow(r, k)), CM.q_pow_mul(g1, r, k)),
    B.Q.eq_trans(CM.q_pow(B.Q.mul(g1, r), k), CM.q_pow(B.Q.one(), k), B.Q.one(),
      MP.q_pow_congr_base(B.Q.mul(g1, r), B.Q.one(), hInv, k), MP.q_pow_one(k)))
  h_upper = B.Q.le_rw(
    B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)),
    B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)),
    B.Q.mul(CM.q_pow(g1, k), CM.q_pow(r, k)), B.Q.one(),
    B.Q.eq_refl(B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k))),
    h_prod_1,
    B.Q.le_mul_nonneg(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(g1, k), CM.q_pow(r, k),
      MP.bernoulli_ge(gamma, hG, k), h_rk_nn))
  B.AndIntro{h_lower, h_upper}

# THEOREM 6b (SUB-EXTENSIVE LOCALIZATION PHASE):
# Whenever `k * gamma < 1 - tau`, coupled proper-time retention stays STRICTLY ABOVE `tau`!
def coupled_proper_time_localized(+gamma: B.Q, +r: B.Q, +tau: B.Q, +k: Nat,
  +hG: B.Q.nonneg(gamma), +hInv: B.Q.eq(B.Q.mul(B.Q.add(B.Q.one(), gamma), r), B.Q.one()),
  hSubExt: B.Q.lt(B.Q.mul(CM.q_of_nat(k), gamma), B.Q.sub(B.Q.one(), tau))) ->
  B.Q.lt(tau, CM.q_pow(r, k)):
  h_tau_lt = B.Q.lt_of_pos_sub(tau, B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.sub(B.Q.one(), tau), B.Q.mul(CM.q_of_nat(k), gamma)),
      B.Q.sub(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), tau),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{tau, Con{B.Q.mul(CM.q_of_nat(k), gamma), Nil{}}} : R.QEnv()},
        R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QV{1}},
        R.QSub{R.QSub{R.QC{B.Q.one()}, R.QV{1}}, R.QV{0}}, {==}),
      B.Q.pos_sub_of_lt(B.Q.mul(CM.q_of_nat(k), gamma), B.Q.sub(B.Q.one(), tau), hSubExt)))
  B.Q.lt_le_trans(tau, B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k),
    h_tau_lt, B.PAnd.fst(&2, &2, B.Q.le(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)),
      B.Q.le(B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)), B.Q.one()),
      coupled_proper_time_sandwich(gamma, r, hG, hInv, k)))

# THEOREM 6c (EXTENSIVE THERMALIZATION PHASE):
# Whenever `(1 + k * gamma) * tau > 1`, coupled proper-time retention collapses STRICTLY BELOW `tau`!
def coupled_proper_time_thermalizes(+gamma: B.Q, +r: B.Q, +tau: B.Q, +k: Nat,
  +hG: B.Q.nonneg(gamma), +hInv: B.Q.eq(B.Q.mul(B.Q.add(B.Q.one(), gamma), r), B.Q.one()),
  hExt: B.Q.lt(B.Q.one(), B.Q.mul(B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), tau))) ->
  B.Q.lt(CM.q_pow(r, k), tau):
  +c = B.Q.add(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma))
  +hc = B.Q.pos_add_nonneg(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma), B.Q.pos_one(),
    B.Q.mul_nonneg(CM.q_of_nat(k), gamma, MP.q_of_nat_nonneg(k), hG))
  h_up = B.PAnd.snd(&2, &2, B.Q.le(B.Q.sub(B.Q.one(), B.Q.mul(CM.q_of_nat(k), gamma)), CM.q_pow(r, k)),
    B.Q.le(B.Q.mul(c, CM.q_pow(r, k)), B.Q.one()),
    coupled_proper_time_sandwich(gamma, r, hG, hInv, k))
  h_lt = B.Q.le_lt_trans(B.Q.mul(c, CM.q_pow(r, k)), B.Q.one(), B.Q.mul(c, tau), h_up, hExt)
  Ch.q_lt_cancel_pos(CM.q_pow(r, k), tau, c, hc,
    B.Q.lt_rw(B.Q.mul(c, CM.q_pow(r, k)), B.Q.mul(CM.q_pow(r, k), c), B.Q.mul(c, tau), B.Q.mul(tau, c),
      B.Q.mul_comm(c, CM.q_pow(r, k)), B.Q.mul_comm(c, tau), h_lt))
