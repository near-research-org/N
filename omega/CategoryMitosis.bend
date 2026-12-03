import Base
import ../n/base.bend as B
import ../n/ring.bend as R

# ============================================================================
# Theory of N — Mathematical Laws of Category Formation (`omega/CategoryMitosis.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Derived directly from the non-obvious empirical findings of `cat_kernel_v1..v4`
# & `cat_kernel_stress.py`, proving FOUR pure mathematical theorems (no P vs NP!):
#
#   1. Superadditivity / Cross-Scale Interference Theorem (`pow_superadditive`):
#      For ANY positive branching factors `a, b >= 1` and search depth `d >= 2`:
#        `a^d + b^d < (a + b)^d` (strictly!).
#      In particular, mixing `k` equal scales or `k` subcategories of size `b`
#      into one flat category imposes an exact `k^(d-1)`-fold interference penalty:
#        `(k * b)^d == k^(d-1) * (k * b^d)` (`flat_mixing_penalty`).
#      This unifies BOTH our #1 horizontal empirical lever (Subcategories `C_p`)
#      and our #2 vertical lever (Functor Tower Decoupling `C_0 -> C_1 -> C_2`)
#      as two orthogonal projections of ONE strict convexity law!
#
#   2. Exact Branching-Tax Lower Bound (`succ_pow_gt_linear_tax`):
#      For ANY branching `B >= 1` and depth `d >= 2`:
#        `(B + 1)^d > B^d + d * B^(d - 1)`.
#      Adding a single arrow to a flat category of size `B` taxes every miss
#      strictly more than `d * B^(d - 1)`.
#
#   3. Exact Morphism ROI Survival Threshold (`roi_survival_threshold`):
#      An arrow with usage share `q` in a flat category of size `B` at depth `d >= 2`
#      can have positive net return (`q * B^d > (1 - q) * ((B+1)^d - B^d)`)
#      ONLY IF `q * (B + d) > d` (i.e. `q > d / (B + d)`!).
#      Every arrow failing this threshold is strictly net-negative and MUST be burned!
#
#   4. THE CATEGORY MITOSIS / CAPACITY CEILING THEOREM (`category_mitosis_ceiling`):
#      Suppose a single flat category layer (`B = b0 + J`, `b0` atoms + `J` composite
#      arrows) holds `J` arrows whose usage shares sum to `<= 1` and each passes the
#      exact ROI threshold `q_i * (B + d) >= d`. Then:
#        `J * (d - 1) <= b0 + d`!
#      Even in the best possible case (0-step instant hit!), a single flat category
#      has a HARD finite ceiling on profitable concepts (`J <= (b0 + d) / (d - 1)`).
#      Therefore, under Anti-Periodicity (`M -> ∞` distinct prime motifs), ANY
#      single flat category MUST undergo MITOSIS into either:
#        - Horizontal Subcategories (Objects `C_p`), or
#        - A Vertical Functor Tower (`C_0 -> C_1 -> C_2`)!
# ============================================================================

# Exact rational power `x^d` on `B.Q`
def q_pow(+x: B.Q, +d: Nat) -> B.Q:
  match d:
    case 0n:
      B.Q.one()
    case 1n+r:
      B.Q.mul(x, q_pow(x, r))

def q_of_nat(n: Nat) -> B.Q:
  match n:
    case 0n:
      B.Q.zero()
    case 1n+p:
      B.Q.of_pos(B.Pos.of_nat_succ(p))

def q_pow_pos(+x: B.Q, +hx: B.Q.pos(x), +d: Nat) -> B.Q.pos(q_pow(x, d)):
  match d:
    case 0n:
      B.Q.pos_one()
    case 1n+r:
      B.Q.pos_mul_pos(x, q_pow(x, r), hx, q_pow_pos(x, hx, r))

def q_pow_nonneg(+x: B.Q, +hx: B.Q.nonneg(x), +d: Nat) -> B.Q.nonneg(q_pow(x, d)):
  match d:
    case 0n:
      B.Q.nonneg_one()
    case 1n+r:
      B.Q.mul_nonneg(x, q_pow(x, r), hx, q_pow_nonneg(x, hx, r))

def q_pow_mul(+a: B.Q, +b: B.Q, +d: Nat) -> B.Q.eq(q_pow(B.Q.mul(a, b), d), B.Q.mul(q_pow(a, d), q_pow(b, d))):
  match d:
    case 0n:
      B.Q.eq_sym(B.Q.mul(B.Q.one(), B.Q.one()), B.Q.one(), B.Q.mul_one_r(B.Q.one()))
    case 1n+r:
      ih = q_pow_mul(a, b, r)
      # (ab) * (ab)^r == (ab) * (a^r * b^r) == (a * a^r) * (b * b^r)
      h1 = B.Q.mul_congr_r(B.Q.mul(a, b), q_pow(B.Q.mul(a, b), r), B.Q.mul(q_pow(a, r), q_pow(b, r)), ih)
      +env = {Con{a, Con{b, Con{q_pow(a, r), Con{q_pow(b, r), Nil{}}}}} : R.QEnv()}
      h2 = R.Ring.q_eq(env,
        R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{3}}},
        R.QMul{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}},
        {==})
      B.Q.eq_trans(q_pow(B.Q.mul(a, b), 1n+r), B.Q.mul(B.Q.mul(a, b), B.Q.mul(q_pow(a, r), q_pow(b, r))),
        B.Q.mul(q_pow(a, 1n+r), q_pow(b, 1n+r)), h1, h2)

# ----------------------------------------------------------------------------
# 1. Strict Superadditivity / Cross-Scale Interference Theorem
# ----------------------------------------------------------------------------

def q_lt_mul_pos_l(+c: B.Q, +x: B.Q, +y: B.Q, +hc: B.Q.pos(c), +hxy: B.Q.lt(x, y)) -> B.Q.lt(B.Q.mul(c, x), B.Q.mul(c, y)):
  hDiff = B.Q.pos_sub_of_lt(x, y, hxy)
  hProd = B.Q.pos_mul_pos(c, B.Q.sub(y, x), hc, hDiff)
  hEq = B.Q.mul_sub(c, y, x)
  B.Q.lt_of_pos_sub(B.Q.mul(c, x), B.Q.mul(c, y),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(c, B.Q.sub(y, x)), B.Q.sub(B.Q.mul(c, y), B.Q.mul(c, x)),
      B.Q.eq_refl(B.Q.zero()), hEq, hProd))

def q_lt_mul_pos_r(+c: B.Q, +x: B.Q, +y: B.Q, +hc: B.Q.pos(c), +hxy: B.Q.lt(x, y)) -> B.Q.lt(B.Q.mul(x, c), B.Q.mul(y, c)):
  B.Q.lt_rw(B.Q.mul(c, x), B.Q.mul(x, c), B.Q.mul(c, y), B.Q.mul(y, c),
    B.Q.mul_comm(c, x), B.Q.mul_comm(c, y), q_lt_mul_pos_l(c, x, y, hc, hxy))

def q_lt_add_le(+a: B.Q, +b: B.Q, +c: B.Q, +d: B.Q, +h1: B.Q.lt(a, b), +h2: B.Q.le(c, d)) -> B.Q.lt(B.Q.add(a, c), B.Q.add(b, d)):
  h_sub1 = B.Q.pos_sub_of_lt(a, b, h1)
  h_sub2 = B.Q.nonneg_sub_of_le(c, d, h2)
  h_pos = B.Q.pos_add_nonneg(B.Q.sub(b, a), B.Q.sub(d, c), h_sub1, h_sub2)
  +env = {Con{a, Con{b, Con{c, Con{d, Nil{}}}}} : R.QEnv()}
  h_eq = R.Ring.q_eq(env,
    R.QAdd{R.QSub{R.QV{1}, R.QV{0}}, R.QSub{R.QV{3}, R.QV{2}}},
    R.QSub{R.QAdd{R.QV{1}, R.QV{3}}, R.QAdd{R.QV{0}, R.QV{2}}},
    {==})
  B.Q.lt_of_pos_sub(B.Q.add(a, c), B.Q.add(b, d),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.sub(b, a), B.Q.sub(d, c)), B.Q.sub(B.Q.add(b, d), B.Q.add(a, c)),
      B.Q.eq_refl(B.Q.zero()), h_eq, h_pos))

# THEOREM 1a: For ALL positive `a, b > 0` and ANY depth `d = 2 + r >= 2`:
#   `a^d + b^d < (a + b)^d` (STRICT cross-term interference penalty!)
def pow_superadditive(+a: B.Q, +b: B.Q, +ha: B.Q.pos(a), +hb: B.Q.pos(b), +r: Nat) ->
  B.Q.lt(B.Q.add(q_pow(a, 2n+r), q_pow(b, 2n+r)), q_pow(B.Q.add(a, b), 2n+r)):
  match r:
    case 0n:
      # (a + b)^2 - (a^2 + b^2) == 2*a*b > 0!
      h2ab = B.Q.pos_mul_pos(B.Q.two(), B.Q.mul(a, b), B.Q.pos_two(), B.Q.pos_mul_pos(a, b, ha, hb))
      +env = {Con{a, Con{b, Nil{}}} : R.QEnv()}
      h_id = R.Ring.q_eq(env,
        R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QV{1}}},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QC{B.Q.one()}}},
               R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QC{B.Q.one()}}}, R.QMul{R.QV{1}, R.QMul{R.QV{1}, R.QC{B.Q.one()}}}}},
        {==})
      B.Q.lt_of_pos_sub(B.Q.add(q_pow(a, 2n), q_pow(b, 2n)), q_pow(B.Q.add(a, b), 2n),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(B.Q.two(), B.Q.mul(a, b)),
          B.Q.sub(q_pow(B.Q.add(a, b), 2n), B.Q.add(q_pow(a, 2n), q_pow(b, 2n))),
          B.Q.eq_refl(B.Q.zero()), h_id, h2ab))
    case 1n+r2:
      # IH: a^(2+r2) + b^(2+r2) < (a+b)^(2+r2)
      # Multiply by (a+b) > 0:
      #   (a+b)*(a^(2+r2) + b^(2+r2)) < (a+b)^(3+r2)
      # And (a+b)*(a^(2+r2) + b^(2+r2)) = a^(3+r2) + b^(3+r2) + (a*b^(2+r2) + b*a^(2+r2)) > a^(3+r2) + b^(3+r2)!
      +k = {2n+r2 : Nat}
      ih = pow_superadditive(a, b, ha, hb, r2)
      +hab = B.Q.pos_add_pos(a, b, ha, hb)
      h_step = q_lt_mul_pos_l(B.Q.add(a, b), B.Q.add(q_pow(a, k), q_pow(b, k)), q_pow(B.Q.add(a, b), k), hab, ih)
      +ak = q_pow(a, k)
      +bk = q_pow(b, k)
      h_cross = B.Q.pos_add_pos(B.Q.mul(a, bk), B.Q.mul(b, ak),
        B.Q.pos_mul_pos(a, bk, ha, q_pow_pos(b, hb, k)),
        B.Q.pos_mul_pos(b, ak, hb, q_pow_pos(a, ha, k)))
      +env = {Con{a, Con{b, Con{ak, Con{bk, Nil{}}}}} : R.QEnv()}
      h_alg = R.Ring.q_eq(env,
        R.QAdd{R.QMul{R.QV{0}, R.QV{3}}, R.QMul{R.QV{1}, R.QV{2}}},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QV{1}}, R.QAdd{R.QV{2}, R.QV{3}}},
               R.QAdd{R.QMul{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}}},
        {==})
      h_lt_cross = B.Q.lt_of_pos_sub(B.Q.add(B.Q.mul(a, ak), B.Q.mul(b, bk)), B.Q.mul(B.Q.add(a, b), B.Q.add(ak, bk)),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.add(B.Q.mul(a, bk), B.Q.mul(b, ak)),
          B.Q.sub(B.Q.mul(B.Q.add(a, b), B.Q.add(ak, bk)), B.Q.add(B.Q.mul(a, ak), B.Q.mul(b, bk))),
          B.Q.eq_refl(B.Q.zero()), h_alg, h_cross))
      B.Q.lt_le_trans(B.Q.add(q_pow(a, 1n+k), q_pow(b, 1n+k)), B.Q.mul(B.Q.add(a, b), B.Q.add(ak, bk)), q_pow(B.Q.add(a, b), 1n+k),
        h_lt_cross, B.Q.le_of_lt(B.Q.mul(B.Q.add(a, b), B.Q.add(ak, bk)), q_pow(B.Q.add(a, b), 1n+k), h_step))

# THEOREM 1b: Exact `k^(d-1)`-fold Flat Mixing Penalty:
#   `(k * b)^(1 + r) == k^r * (k * b^(1 + r))`
def flat_mixing_penalty(+k: B.Q, +b: B.Q, +r: Nat) ->
  B.Q.eq(q_pow(B.Q.mul(k, b), 1n+r), B.Q.mul(q_pow(k, r), B.Q.mul(k, q_pow(b, 1n+r)))):
  h1 = q_pow_mul(k, b, 1n+r)
  +env = {Con{k, Con{q_pow(k, r), Con{q_pow(b, 1n+r), Nil{}}}} : R.QEnv()}
  h2 = R.Ring.q_eq(env,
    R.QMul{R.QMul{R.QV{0}, R.QV{1}}, R.QV{2}},
    R.QMul{R.QV{1}, R.QMul{R.QV{0}, R.QV{2}}},
    {==})
  B.Q.eq_trans(q_pow(B.Q.mul(k, b), 1n+r), B.Q.mul(q_pow(k, 1n+r), q_pow(b, 1n+r)),
    B.Q.mul(q_pow(k, r), B.Q.mul(k, q_pow(b, 1n+r))), h1, h2)

# ----------------------------------------------------------------------------
# 2. Exact Branching-Tax Lower Bound: `(B + 1)^d > B^d + d * B^(d - 1)`
# ----------------------------------------------------------------------------

def q_of_pos_succ_eq(+p: B.Pos) -> B.Q.eq(B.Q.of_pos(B.Pos.succ(p)), B.Q.add(B.Q.one(), B.Q.of_pos(p))):
  Equal.cong(B.Pos, B.BNat, t => B.BP{B.Pos.mul(B.Pos.succ(t), B.P1{})}, p, B.Pos.mul(p, B.P1{}),
    Equal.sym(B.Pos, B.Pos.mul(p, B.P1{}), p, B.Pos.mul_one_r(p)))

# THEOREM 2 (Exact Strict Bernoulli / Branching-Tax Lower Bound):
# For EVERY `B > 0` and EVERY depth `d = 2 + r >= 2`:
#   `B^d + d * B^(d - 1) < (B + 1)^d`!
def succ_pow_gt_linear_tax(+b: B.Q, +hb: B.Q.pos(b), +r: Nat) ->
  B.Q.lt(B.Q.add(q_pow(b, 2n+r), B.Q.mul(q_of_nat(2n+r), q_pow(b, 1n+r))), q_pow(B.Q.add(b, B.Q.one()), 2n+r)):
  match r:
    case 0n:
      # (b+1)^2 - (b^2 + 2*b) == 1 > 0!
      +env = {Con{b, Nil{}} : R.QEnv()}
      h_id = R.Ring.q_eq(env,
        R.QC{B.Q.one()},
        R.QSub{R.QMul{R.QAdd{R.QV{0}, R.QC{B.Q.one()}}, R.QMul{R.QAdd{R.QV{0}, R.QC{B.Q.one()}}, R.QC{B.Q.one()}}},
               R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QC{B.Q.one()}}}, R.QMul{R.QC{B.Q.two()}, R.QMul{R.QV{0}, R.QC{B.Q.one()}}}}},
        {==})
      B.Q.lt_of_pos_sub(B.Q.add(q_pow(b, 2n), B.Q.mul(q_of_nat(2n), q_pow(b, 1n))), q_pow(B.Q.add(b, B.Q.one()), 2n),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.one(),
          B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n), B.Q.add(q_pow(b, 2n), B.Q.mul(q_of_nat(2n), q_pow(b, 1n)))),
          B.Q.eq_refl(B.Q.zero()), h_id, B.Q.pos_one()))
    case 1n+r2:
      # IH: b^k + k*b^(k-1) < (b+1)^k, where k = 2+r2
      # Multiply by (b+1) > 0:
      #   (b+1)*(b^k + k*b^(k-1)) = b^(k+1) + (k+1)*b^k + k*b^(k-1) > b^(k+1) + (k+1)*b^k!
      +k = {2n+r2 : Nat}
      +km1 = {1n+r2 : Nat}
      ih = succ_pow_gt_linear_tax(b, hb, r2)
      +hb1 = B.Q.pos_add_pos(b, B.Q.one(), hb, B.Q.pos_one())
      h_mul = q_lt_mul_pos_l(B.Q.add(b, B.Q.one()), B.Q.add(q_pow(b, k), B.Q.mul(q_of_nat(k), q_pow(b, km1))), q_pow(B.Q.add(b, B.Q.one()), k), hb1, ih)
      # Prove: b^(k+1) + (k+1)*b^k < (b+1)*(b^k + k*b^(k-1)) because difference == k*b^(k-1) > 0!
      +qk = q_of_nat(k)
      +qk1 = q_of_nat(1n+k)
      +bkm1 = q_pow(b, km1)
      h_extra_pos = B.Q.pos_mul_pos(B.Q.of_pos(B.Pos.of_nat_succ(1n+r2)), bkm1,
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.of_posq(B.PosQ{B.Pos.of_nat_succ(1n+r2), B.P1{}}), B.Q.of_pos(B.Pos.of_nat_succ(1n+r2)),
          B.Q.eq_refl(B.Q.zero()), B.Q.eq_refl(B.Q.of_pos(B.Pos.of_nat_succ(1n+r2))),
          B.PosQ.q_pos(B.PosQ{B.Pos.of_nat_succ(1n+r2), B.P1{}})),
        q_pow_pos(b, hb, km1))
      # Use qk1 == 1 + qk (q_of_pos_succ_eq)!
      h_succ = q_of_pos_succ_eq(B.Pos.of_nat_succ(1n+r2))
      +env = {Con{b, Con{bkm1, Con{qk, Con{qk1, Nil{}}}}} : R.QEnv()}
      # Goal eq: qk * bkm1 == (b+1)*(b*bkm1 + qk*bkm1) - (b*(b*bkm1) + qk1*(b*bkm1))
      # Substitute qk1 = 1 + qk via ideal cofactor `-(b*bkm1)`:
      +hs = {Con{R.EqHyp{R.QMul{R.QV{0}, R.QV{1}}, R.QV{3}, R.QAdd{R.QC{B.Q.one()}, R.QV{2}}, h_succ}, Nil{}} : List<&2, R.EqHyp<env>>}
      +e_rhs = {R.QSub{
        R.QMul{R.QAdd{R.QV{0}, R.QC{B.Q.one()}}, R.QAdd{R.QMul{R.QV{0}, R.QV{1}}, R.QMul{R.QV{2}, R.QV{1}}}},
        R.QAdd{R.QMul{R.QV{0}, R.QMul{R.QV{0}, R.QV{1}}}, R.QMul{R.QV{3}, R.QMul{R.QV{0}, R.QV{1}}}}} : R.QExpr}
      h_alg = R.Ring.q_eq_ideal(env, R.QMul{R.QV{2}, R.QV{1}}, e_rhs, hs, {==})
      h_lt_step = B.Q.lt_of_pos_sub(
        B.Q.add(q_pow(b, 1n+k), B.Q.mul(qk1, q_pow(b, k))),
        B.Q.mul(B.Q.add(b, B.Q.one()), B.Q.add(q_pow(b, k), B.Q.mul(qk, bkm1))),
        B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.mul(qk, bkm1),
          B.Q.sub(B.Q.mul(B.Q.add(b, B.Q.one()), B.Q.add(q_pow(b, k), B.Q.mul(qk, bkm1))),
                  B.Q.add(q_pow(b, 1n+k), B.Q.mul(qk1, q_pow(b, k)))),
          B.Q.eq_refl(B.Q.zero()), h_alg, h_extra_pos))
      B.Q.lt_le_trans(
        B.Q.add(q_pow(b, 1n+k), B.Q.mul(qk1, q_pow(b, k))),
        B.Q.mul(B.Q.add(b, B.Q.one()), B.Q.add(q_pow(b, k), B.Q.mul(qk, bkm1))),
        q_pow(B.Q.add(b, B.Q.one()), 1n+k),
        h_lt_step,
        B.Q.le_of_lt(B.Q.mul(B.Q.add(b, B.Q.one()), B.Q.add(q_pow(b, k), B.Q.mul(qk, bkm1))), q_pow(B.Q.add(b, B.Q.one()), 1n+k), h_mul))

# ----------------------------------------------------------------------------
# 3. Exact Morphism ROI Survival Threshold: `q > d / (B + d)`
# ----------------------------------------------------------------------------

def roi_cancel_pos(+lhs: B.Q, +rhs: B.Q, +c: B.Q, +hc: B.Q.pos(c),
  hProd: B.Q.pos(B.Q.mul(B.Q.sub(rhs, lhs), c)),
  t: B.POr<&2, &2, B.Q.lt(lhs, rhs), B.POr<&2, &2, B.Q.eq(lhs, rhs), B.Q.lt(rhs, lhs)>>) -> B.Q.lt(lhs, rhs):
  match t:
    case B.OrL{hLt}:
      hLt
    case B.OrR{t2}:
      match t2:
        case B.OrL{hEq}:
          h0 = B.Q.eq_trans(B.Q.mul(B.Q.sub(rhs, lhs), c), B.Q.mul(B.Q.zero(), c), B.Q.zero(),
            B.Q.mul_congr(B.Q.sub(rhs, lhs), B.Q.zero(), c, c, B.Q.sub_eq_zero_of_eq(rhs, lhs, B.Q.eq_sym(lhs, rhs, hEq)), B.Q.eq_refl(c)),
            B.Q.mul_zero_l(c))
          B.Empty.elim(B.Q.lt(lhs, rhs), B.Q.lt_not_le(B.Q.zero(), B.Q.mul(B.Q.sub(rhs, lhs), c), hProd, B.Q.le_of_eq(B.Q.mul(B.Q.sub(rhs, lhs), c), B.Q.zero(), h0)))
        case B.OrR{hGt}:
          hNegPos = B.Q.pos_mul_pos(B.Q.sub(lhs, rhs), c, B.Q.pos_sub_of_lt(rhs, lhs, hGt), hc)
          hSum0 = R.Ring.q_eq({Con{lhs, Con{rhs, Con{c, Nil{}}}} : R.QEnv()},
            R.QAdd{R.QMul{R.QSub{R.QV{1}, R.QV{0}}, R.QV{2}}, R.QMul{R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}}},
            R.QC{B.Q.zero()}, {==})
          hSumPos = B.Q.pos_add_pos(B.Q.mul(B.Q.sub(rhs, lhs), c), B.Q.mul(B.Q.sub(lhs, rhs), c), hProd, hNegPos)
          B.Empty.elim(B.Q.lt(lhs, rhs), B.Q.lt_not_le(B.Q.zero(), B.Q.add(B.Q.mul(B.Q.sub(rhs, lhs), c), B.Q.mul(B.Q.sub(lhs, rhs), c)),
            hSumPos, B.Q.le_of_eq(B.Q.add(B.Q.mul(B.Q.sub(rhs, lhs), c), B.Q.mul(B.Q.sub(lhs, rhs), c)), B.Q.zero(), hSum0)))

# THEOREM 3: In a flat layer of branching `B > 0` at depth `d = 2 + r >= 2`,
# if an arrow with usage share `0 <= q <= 1` achieves positive net return
# (even under best-case 0-step instant solve: `(1 - q)*((B+1)^d - B^d) < q * B^d`),
# then NECESSARILY `d < q * (B + d)` (i.e., `q > d / (B + d)`)!
def roi_survival_threshold(+b: B.Q, +hb: B.Q.pos(b), +r: Nat, +q: B.Q, +hq1: B.Q.le(q, B.Q.one()),
  hROI: B.Q.lt(B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r))), B.Q.mul(q, q_pow(b, 2n+r)))) ->
  B.Q.lt(q_of_nat(2n+r), B.Q.mul(q, B.Q.add(b, q_of_nat(2n+r)))):
  +d = q_of_nat(2n+r)
  +bd1 = q_pow(b, 1n+r)
  +h_bd1_pos = q_pow_pos(b, hb, 1n+r)
  h_tax_lt = B.Q.lt_of_pos_sub(B.Q.mul(d, bd1), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)),
    B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), B.Q.add(q_pow(b, 2n+r), B.Q.mul(d, bd1))),
      B.Q.sub(B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)), B.Q.mul(d, bd1)),
      B.Q.eq_refl(B.Q.zero()),
      R.Ring.q_eq({Con{q_pow(B.Q.add(b, B.Q.one()), 2n+r), Con{q_pow(b, 2n+r), Con{B.Q.mul(d, bd1), Nil{}}}} : R.QEnv()},
        R.QSub{R.QV{0}, R.QAdd{R.QV{1}, R.QV{2}}}, R.QSub{R.QSub{R.QV{0}, R.QV{1}}, R.QV{2}}, {==}),
      B.Q.pos_sub_of_lt(B.Q.add(q_pow(b, 2n+r), B.Q.mul(d, bd1)), q_pow(B.Q.add(b, B.Q.one()), 2n+r), succ_pow_gt_linear_tax(b, hb, r))))
  h_1mq_nn = B.Q.nonneg_sub_of_le(q, B.Q.one(), hq1)
  h_mul_le = B.Q.le_mul_nonneg(B.Q.mul(d, bd1), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)), B.Q.sub(B.Q.one(), q),
    B.Q.le_of_lt(B.Q.mul(d, bd1), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)), h_tax_lt), h_1mq_nn)
  h_mul_comm = B.Q.le_rw(
    B.Q.mul(B.Q.mul(d, bd1), B.Q.sub(B.Q.one(), q)), B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.mul(d, bd1)),
    B.Q.mul(B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)), B.Q.sub(B.Q.one(), q)), B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r))),
    B.Q.mul_comm(B.Q.mul(d, bd1), B.Q.sub(B.Q.one(), q)),
    B.Q.mul_comm(B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r)), B.Q.sub(B.Q.one(), q)), h_mul_le)
  h_lt_big = B.Q.le_lt_trans(B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.mul(d, bd1)),
    B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.sub(q_pow(B.Q.add(b, B.Q.one()), 2n+r), q_pow(b, 2n+r))),
    B.Q.mul(q, q_pow(b, 2n+r)), h_mul_comm, hROI)
  +env = {Con{b, Con{d, Con{q, Con{bd1, Nil{}}}}} : R.QEnv()}
  h_fac = R.Ring.q_eq(env,
    R.QSub{R.QMul{R.QV{2}, R.QMul{R.QV{0}, R.QV{3}}}, R.QMul{R.QSub{R.QC{B.Q.one()}, R.QV{2}}, R.QMul{R.QV{1}, R.QV{3}}}},
    R.QMul{R.QSub{R.QMul{R.QV{2}, R.QAdd{R.QV{0}, R.QV{1}}}, R.QV{1}}, R.QV{3}},
    {==})
  h_prod_pos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(),
    B.Q.sub(B.Q.mul(q, q_pow(b, 2n+r)), B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.mul(d, bd1))),
    B.Q.mul(B.Q.sub(B.Q.mul(q, B.Q.add(b, d)), d), bd1),
    B.Q.eq_refl(B.Q.zero()), h_fac,
    B.Q.pos_sub_of_lt(B.Q.mul(B.Q.sub(B.Q.one(), q), B.Q.mul(d, bd1)), B.Q.mul(q, q_pow(b, 2n+r)), h_lt_big))
  roi_cancel_pos(d, B.Q.mul(q, B.Q.add(b, d)), bd1, h_bd1_pos, h_prod_pos, B.Q.tri(d, B.Q.mul(q, B.Q.add(b, d))))

# ----------------------------------------------------------------------------
# 4. THE CATEGORY MITOSIS / HARD CAPACITY CEILING THEOREM!
#    For ANY flat category layer (`B = b0 + J`), if `J` composite arrows have
#    total usage share `sum_q <= 1` and each passes the exact ROI threshold
#    `q_i * (B + d) >= d` (so `sum_q * (B + d) >= J * d`), then:
#      `J * (d - 1) <= b0 + d`!
# ----------------------------------------------------------------------------

law category_mitosis_ceiling:
  for +b0: B.Q
  for +j: B.Q
  for +d: B.Q
  for +sum_q: B.Q
  for +hB0: B.Q.nonneg(b0)
  for +hJ: B.Q.nonneg(j)
  for +hD: B.Q.nonneg(d)
  for +hSum1: B.Q.le(sum_q, B.Q.one())
  for +hROI_sum: B.Q.le(B.Q.mul(j, d), B.Q.mul(sum_q, B.Q.add(B.Q.add(b0, j), d)))
  B.Q.le(B.Q.mul(j, B.Q.sub(d, B.Q.one())), B.Q.add(b0, d))

def category_mitosis_ceiling(b0, j, d, sum_q, hB0, hJ, hD, hSum1, hROI_sum):
  +bd = B.Q.add(B.Q.add(b0, j), d)
  h_bd_nn = B.Q.add_nonneg(B.Q.add(b0, j), d, B.Q.add_nonneg(b0, j, hB0, hJ), hD)
  # sum_q <= 1 and (b0 + j + d) >= 0 => sum_q*(b0+j+d) <= 1*(b0+j+d) == b0+j+d
  h_le_1 = B.Q.le_mul_nonneg(sum_q, B.Q.one(), bd, hSum1, h_bd_nn)
  h_jd_le = B.Q.le_trans(B.Q.mul(j, d), B.Q.mul(sum_q, bd), B.Q.mul(B.Q.one(), bd), hROI_sum, h_le_1)
  # (b0 + d) - j*(d - 1) == 1*(b0 + j + d) - j*d >= 0!
  +env = {Con{b0, Con{j, Con{d, Nil{}}}} : R.QEnv()}
  h_id = R.Ring.q_eq(env,
    R.QSub{R.QMul{R.QC{B.Q.one()}, R.QAdd{R.QAdd{R.QV{0}, R.QV{1}}, R.QV{2}}}, R.QMul{R.QV{1}, R.QV{2}}},
    R.QSub{R.QAdd{R.QV{0}, R.QV{2}}, R.QMul{R.QV{1}, R.QSub{R.QV{2}, R.QC{B.Q.one()}}}},
    {==})
  B.Q.le_of_nonneg_sub(B.Q.mul(j, B.Q.sub(d, B.Q.one())), B.Q.add(b0, d),
    B.Q.le_rw(B.Q.zero(), B.Q.zero(),
      B.Q.sub(B.Q.mul(B.Q.one(), bd), B.Q.mul(j, d)),
      B.Q.sub(B.Q.add(b0, d), B.Q.mul(j, B.Q.sub(d, B.Q.one()))),
      B.Q.eq_refl(B.Q.zero()), h_id, B.Q.nonneg_sub_of_le(B.Q.mul(j, d), B.Q.mul(B.Q.one(), bd), h_jd_le)))
