import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./shells.bend as S

# ============================================================================
# Theory of N (`ToN`) - Category Island: Compass Spectral Gap <-> Spatial
# Cubic Mitosis Bridge (`categories/mitosis.bend`)
#
# Built directly on `n/base.bend`, `n/ring.bend`, and `categories/shells.bend`
# in 100% pure constructive Bend 2 with mandatory termination.
#
# Proves the Compass Spectral Gap <-> Spatial Cubic Mitosis Bridge:
#   - `spatial_mitosis_exact_laplacian`: exact cubic mitosis <-> Laplacian identity
#   - `uncoupled_tensor_always_composite`: uncoupled parallel tensors always split
#   - `spectral_gap_forces_prime`: uniform spectral gap `mu` forces `beta`-primality
#     whenever `beta * mu >= 3`
#   - `compass_T3_gap_eq_four_thirds` & `compass_T3_birth_equals_K4_tetrahedron`:
#     exact identification `mu(T3) == 4/3` and `(9/4) * mu(T3) == 3` (`birth(K_4)`)
# ============================================================================

# ----------------------------------------------------------------------------
# Compass Spectral Gap <-> Spatial Cubic Mitosis Bridge
# ----------------------------------------------------------------------------

def q_cube(+x: B.Q) -> B.Q: B.Q.mul(x, B.Q.sq(x))

# Spatial cubic mitosis cost for splitting total volume V = vA + vB across cut weight wCut at coupling beta:
def spatial_unified_cost(+vA: B.Q, +vB: B.Q) -> B.Q:
  q_cube(B.Q.add(vA, vB))

def spatial_mitosis_cost(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) -> B.Q:
  B.Q.add(B.Q.add(q_cube(vA), q_cube(vB)), B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)))

# Exact Cubic Mitosis <-> Laplacian Bridge:
#   `(vA + vB)^3 - (vA^3 + vB^3 + beta*(vA+vB)^2*wCut) == 3*(vA*vB*(vA+vB)) - beta*((vA+vB)^2*wCut)`!
# Note `f_A^T D f_A == vA*vB*(vA+vB)` and `f_A^T L f_A == (vA+vB)^2*wCut`!
def spatial_mitosis_exact_laplacian(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta)),
    B.Q.sub(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
            B.Q.mul(beta, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)))):
  R.Ring.q_eq({Con{vA, Con{vB, Con{wCut, Con{beta, Nil{}}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}})},
           R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QV{1}, R.QExpr.sq(R.QV{1})}},
                  R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}}},
    R.QSub{R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}},
           R.QMul{R.QV{3}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QV{2}}}}, {==})

# THEOREM 4.1 (UNCOUPLED PARALLEL TENSOR IS ALWAYS COMPOSITE AT EVERY BETA):
# Whenever two subsystems of positive volumes vA, vB > 0 run uncoupled (`wCut = 0`),
# mitosis strictly beats staying unified for EVERY rational coupling `beta`!
def uncoupled_tensor_always_composite(+vA: B.Q, +vB: B.Q, +beta: B.Q,
  +hvA: B.Q.pos(vA), +hvB: B.Q.pos(vB)) ->
  B.Q.lt(spatial_mitosis_cost(vA, vB, B.Q.zero(), beta), spatial_unified_cost(vA, vB)):
  +hpos = B.Q.pos_mul_pos(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB)),
    B.Q.lt_of_dec(B.Q.zero(), B.Q.three(), {==}),
    B.Q.pos_mul_pos(B.Q.mul(vA, vB), B.Q.add(vA, vB), B.Q.pos_mul_pos(vA, vB, hvA, hvB), B.Q.pos_add_pos(vA, vB, hvA, hvB)))
  +heq = R.Ring.q_eq({Con{vA, Con{vB, Con{beta, Nil{}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}})},
           R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QV{1}, R.QExpr.sq(R.QV{1})}},
                  R.QMul{R.QV{2}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{1}}), R.QC{B.Q.zero()}}}}},
    R.QMul{R.QC{B.Q.three()}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{0}, R.QV{1}}}}, {==})
  B.Q.lt_of_pos_sub(spatial_mitosis_cost(vA, vB, B.Q.zero(), beta), spatial_unified_cost(vA, vB),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
      B.Q.sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, B.Q.zero(), beta)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, B.Q.zero(), beta)),
        B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), heq), hpos))

# THEOREM 4.2 (SPECTRAL GAP FORCES BETA-PRIMALITY FOR `beta * mu >= 3`):
# If `f^T L f >= mu * (f^T D f)` (`lq >= mu * ns`) with `ns >= 0`, `beta >= 0`, and `beta * mu >= 3`,
# then staying unified beats mitosis (`unified <= mitosis`)!
def spectral_gap_forces_prime(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +beta: B.Q, +mu: B.Q,
  hns_nn: B.Q.nonneg(B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
  hbeta_nn: B.Q.nonneg(beta),
  hgap: B.Q.le(B.Q.mul(mu, B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))), B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hthresh: B.Q.le(B.Q.three(), B.Q.mul(beta, mu))) ->
  B.Q.le(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta)):
  +ns = B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))
  +lq = B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)
  +h1 = B.Q.le_mul_nonneg(B.Q.three(), B.Q.mul(beta, mu), ns, hthresh, hns_nn)
  +h2 = B.Q.le_rw(B.Q.mul(B.Q.mul(mu, ns), beta), B.Q.mul(B.Q.mul(beta, mu), ns),
    B.Q.mul(lq, beta), B.Q.mul(beta, lq),
    R.Ring.q_eq({Con{beta, Con{mu, Con{ns, Nil{}}}} : R.QEnv()},
      R.QMul{R.QMul{R.QV{1}, R.QV{2}}, R.QV{0}}, R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}}, {==}),
    B.Q.mul_comm(lq, beta),
    B.Q.le_mul_nonneg(B.Q.mul(mu, ns), lq, beta, hgap, hbeta_nn))
  +h3 = B.Q.le_trans(B.Q.mul(B.Q.three(), ns), B.Q.mul(B.Q.mul(beta, mu), ns), B.Q.mul(beta, lq), h1, h2)
  +hsub = R.Ring.q_eq_ideal(
    {Con{spatial_unified_cost(vA, vB), Con{spatial_mitosis_cost(vA, vB, wCut, beta), Con{ns, Con{lq, Con{beta, Nil{}}}}}} : R.QEnv()},
    R.QSub{R.QV{1}, R.QV{0}}, R.QSub{R.QMul{R.QV{4}, R.QV{3}}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{3}}},
      spatial_mitosis_exact_laplacian(vA, vB, wCut, beta)}, Nil{}}, {==})
  B.Q.le_of_nonneg_sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.sub(B.Q.mul(beta, lq), B.Q.mul(B.Q.three(), ns)),
      B.Q.sub(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB)),
        B.Q.sub(B.Q.mul(beta, lq), B.Q.mul(B.Q.three(), ns)), hsub),
      B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), ns), B.Q.mul(beta, lq), h3)))

# THEOREM 4.3 (EXACT TETRAHEDRON-T3 COMPASS-MITOSIS IDENTIFICATION):
# The first Hurwitz prime shell `T3` has exact Compass spectral gap `mu(T3) == 4/3`,
# whose exact mitosis birth threshold `(9/4) * mu(T3) == 3` equals `birth(K_4) == 9/4`!
def compass_T3_gap_eq_four_thirds() -> B.Q.eq(S.compass_gap(S.q_prime3(), S.p_three()), S.qFourThirds()):
  {==}

def compass_T3_birth_equals_K4_tetrahedron() ->
  B.Q.eq(B.Q.mul(S.qNineFourths(), S.compass_gap(S.q_prime3(), S.p_three())), B.Q.three()):
  {==}

# ----------------------------------------------------------------------------
# THEOREM 4.4 (UNIVERSAL TWO-PRIME FUSION BOUNDARY `A ⊗_g B`):
# When two equal-volume prime subsystems (volume `V > 0` each) are coupled
# across bridge weight `g > 0` at inverse temperature `beta`:
#   `(2V)^3 - (V^3 + V^3 + beta * (2V)^2 * g) == 2 * V^2 * (3*V - 2*beta*g)`!
# Therefore UNIVERSALLY over ALL `V > 0`, `g > 0`, `beta`:
#   1. If `2 * beta * g >= 3 * V` (i.e. `beta >= 3V / (2g)`), the bridge holds (`unified <= mitosis`, FUSED!).
#   2. If `2 * beta * g <  3 * V` (i.e. `beta <  3V / (2g)`), the bridge breaks (`mitosis < unified`, SPLITS!).
# ----------------------------------------------------------------------------

def two_prime_fusion_exact(+V: B.Q, +g: B.Q, +beta: B.Q) ->
  B.Q.eq(
    B.Q.sub(spatial_unified_cost(V, V), spatial_mitosis_cost(V, V, g, beta)),
    B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))))):
  R.Ring.q_eq({Con{V, Con{g, Con{beta, Nil{}}}} : R.QEnv()},
    R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{0}}, R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{0}})},
           R.QAdd{R.QAdd{R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}, R.QMul{R.QV{0}, R.QExpr.sq(R.QV{0})}},
                  R.QMul{R.QV{2}, R.QMul{R.QExpr.sq(R.QAdd{R.QV{0}, R.QV{0}}), R.QV{1}}}}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{0})},
           R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{2}, R.QV{1}}}}}, {==})

def two_prime_fuses_above_boundary(+V: B.Q, +g: B.Q, +beta: B.Q,
  hfuse: B.Q.le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))) ->
  B.Q.le(spatial_unified_cost(V, V), spatial_mitosis_cost(V, V, g, beta)):
  +hnn = B.Q.mul_nonneg(B.Q.mul(B.Q.two(), B.Q.sq(V)),
    B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V)),
    B.Q.mul_nonneg(B.Q.two(), B.Q.sq(V), B.Q.le_of_dec(B.Q.zero(), B.Q.two(), {==}), B.Q.sq_nonneg(V)),
    B.Q.nonneg_sub_of_le(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), hfuse))
  +hsub = R.Ring.q_eq_ideal(
    {Con{spatial_unified_cost(V, V), Con{spatial_mitosis_cost(V, V, g, beta), Con{V, Con{g, Con{beta, Nil{}}}}}} : R.QEnv()},
    R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{2})},
           R.QSub{R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{4}, R.QV{3}}}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}},
      R.QMul{R.QMul{R.QC{B.Q.two()}, R.QExpr.sq(R.QV{2})},
             R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{4}, R.QV{3}}}}},
      two_prime_fusion_exact(V, g, beta)}, Nil{}}, {==})
  B.Q.le_of_nonneg_sub(spatial_unified_cost(V, V), spatial_mitosis_cost(V, V, g, beta),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))),
      B.Q.sub(spatial_mitosis_cost(V, V, g, beta), spatial_unified_cost(V, V)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_mitosis_cost(V, V, g, beta), spatial_unified_cost(V, V)),
        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))), hsub), hnn))

def two_prime_splits_below_boundary(+V: B.Q, +g: B.Q, +beta: B.Q,
  hV: B.Q.pos(V),
  hsplit: B.Q.lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V))) ->
  B.Q.lt(spatial_mitosis_cost(V, V, g, beta), spatial_unified_cost(V, V)):
  +hpos = B.Q.pos_mul_pos(B.Q.mul(B.Q.two(), B.Q.sq(V)),
    B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g))),
    B.Q.pos_mul_pos(B.Q.two(), B.Q.sq(V), B.Q.lt_of_dec(B.Q.zero(), B.Q.two(), {==}), B.Q.pos_sq(V, hV)),
    B.Q.pos_sub_of_lt(B.Q.mul(B.Q.two(), B.Q.mul(beta, g)), B.Q.mul(B.Q.three(), V), hsplit))
  B.Q.lt_of_pos_sub(spatial_mitosis_cost(V, V, g, beta), spatial_unified_cost(V, V),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))),
      B.Q.sub(spatial_unified_cost(V, V), spatial_mitosis_cost(V, V, g, beta)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_unified_cost(V, V), spatial_mitosis_cost(V, V, g, beta)),
        B.Q.mul(B.Q.mul(B.Q.two(), B.Q.sq(V)), B.Q.sub(B.Q.mul(B.Q.three(), V), B.Q.mul(B.Q.two(), B.Q.mul(beta, g)))),
        two_prime_fusion_exact(V, g, beta)), hpos))

# ----------------------------------------------------------------------------
# Universal ∀β Cut-Stability Helpers
# ----------------------------------------------------------------------------

# Universal helper: if `wCut > 0` and `beta * (vA+vB) * wCut >= 3 * vA * vB` (given via `beta >= bc`
# where `bc * (vA+vB) * wCut == 3 * vA * vB`), then `unified <= mitosis` for EVERY `beta >= bc`!
def unified_le_mitosis_of_ge_crit(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +bc: B.Q, +beta: B.Q,
  hcoeff_nn: B.Q.nonneg(B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hcrit: B.Q.eq(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
                B.Q.mul(bc, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))),
  hge: B.Q.le(bc, beta)) ->
  B.Q.le(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta)):
  +c = B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)
  +ns = B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))
  +hnn = B.Q.mul_nonneg(B.Q.sub(beta, bc), c, B.Q.nonneg_sub_of_le(bc, beta, hge), hcoeff_nn)
  +hsub = R.Ring.q_eq_ideal(
    {Con{spatial_unified_cost(vA, vB), Con{spatial_mitosis_cost(vA, vB, wCut, beta), Con{ns, Con{c, Con{beta, Con{bc, Nil{}}}}}}} : R.QEnv()},
    R.QSub{R.QV{1}, R.QV{0}},
    R.QMul{R.QSub{R.QV{4}, R.QV{5}}, R.QV{3}},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QSub{R.QV{0}, R.QV{1}},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{3}}},
      spatial_mitosis_exact_laplacian(vA, vB, wCut, beta)},
    Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{5}, R.QV{3}}, hcrit}, Nil{}}}, {==})
  B.Q.le_of_nonneg_sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(beta, bc), c),
      B.Q.sub(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB)),
        B.Q.mul(B.Q.sub(beta, bc), c), hsub), hnn))

# Universal helper: for EVERY `beta < bc`, `mitosis < unified` strictly!
def mitosis_lt_unified_of_lt_crit(+vA: B.Q, +vB: B.Q, +wCut: B.Q, +bc: B.Q, +beta: B.Q,
  hcoeff_pos: B.Q.pos(B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)),
  hcrit: B.Q.eq(B.Q.mul(B.Q.three(), B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))),
                B.Q.mul(bc, B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut))),
  hlt: B.Q.lt(beta, bc)) ->
  B.Q.lt(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB)):
  +c = B.Q.mul(B.Q.sq(B.Q.add(vA, vB)), wCut)
  +ns = B.Q.mul(B.Q.mul(vA, vB), B.Q.add(vA, vB))
  +hpos = B.Q.pos_mul_pos(B.Q.sub(bc, beta), c, B.Q.pos_sub_of_lt(beta, bc, hlt), hcoeff_pos)
  +hsub = R.Ring.q_eq_ideal(
    {Con{spatial_unified_cost(vA, vB), Con{spatial_mitosis_cost(vA, vB, wCut, beta), Con{ns, Con{c, Con{beta, Con{bc, Nil{}}}}}}} : R.QEnv()},
    R.QSub{R.QV{0}, R.QV{1}},
    R.QMul{R.QSub{R.QV{5}, R.QV{4}}, R.QV{3}},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QSub{R.QV{0}, R.QV{1}},
      R.QSub{R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{4}, R.QV{3}}},
      spatial_mitosis_exact_laplacian(vA, vB, wCut, beta)},
    Con{R.EqHyp{R.QC{B.Q.one()}, R.QMul{R.QC{B.Q.three()}, R.QV{2}}, R.QMul{R.QV{5}, R.QV{3}}, hcrit}, Nil{}}}, {==})
  B.Q.lt_of_pos_sub(spatial_mitosis_cost(vA, vB, wCut, beta), spatial_unified_cost(vA, vB),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.sub(bc, beta), c),
      B.Q.sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta)),
      B.Q.eq_refl(B.Q.zero()),
      B.Q.eq_sym(B.Q.sub(spatial_unified_cost(vA, vB), spatial_mitosis_cost(vA, vB, wCut, beta)),
        B.Q.mul(B.Q.sub(bc, beta), c), hsub), hpos))
