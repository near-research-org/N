import Base
import ./rationals.bend as B
import ./polynomials.bend as R

# ============================================================================
# Theory of N (`ToN`) — Kernel Pillar 1: Primes & 4D Hurwitz Quaternions
# (`categories/primes.bend`)
#
# Built directly on `n/base.bend` + `n/ring.bend` in 100% pure Bend 2:
# ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, mandatory termination.
#
# Migrates every definition, structure, witness, and theorem from
# `ToN/Kernel/Primes.lean`:
#   1. 4D Quaternionic Algebra (`HQ`) laws (congruence, linearity, conjugation,
#      Euler's 4-square norm identity, associativity, scaling, unit/pure spin)
#   2. Gauge trace invariance & Wilson action positivity (`0 <= S_YM(W)`)
#   3. 24-cell Hurwitz half-unit (`hUnitSum`, `hurwitzHalf`), axis cycling,
#      canonical Hurwitz primes (`alpha1..4`, `beta1..6`), non-commutativity,
#      and lossless functorial `PrimeWave` channels
#   4. Infinitesimal `dt^2 = 0` Dual Numbers & Dual Quaternions (`DualQ`, `DualHQ`)
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Internal Reflective Lifting Helpers (`R.Ring.*`)
# ----------------------------------------------------------------------------

def h_v0() -> R.HExpr: R.HExpr.vars(0, 1, 2, 3)
def h_v1() -> R.HExpr: R.HExpr.vars(4, 5, 6, 7)
def h_v2() -> R.HExpr: R.HExpr.vars(8, 9, 10, 11)
def h_v3() -> R.HExpr: R.HExpr.vars(12, 13, 14, 15)

def h_env1(q: B.HQ) -> R.QEnv():
  B.HQ{w, x, y, z} = q
  Con{w, Con{x, Con{y, Con{z, Nil{}}}}}

def h_env2(a: B.HQ, b: B.HQ) -> R.QEnv():
  B.HQ{aw, ax, ay, az} = a
  B.HQ{bw, bx, by, bz} = b
  Con{aw, Con{ax, Con{ay, Con{az, Con{bw, Con{bx, Con{by, Con{bz, Nil{}}}}}}}}}

def h_env3(a: B.HQ, b: B.HQ, c: B.HQ) -> R.QEnv():
  B.HQ{aw, ax, ay, az} = a
  B.HQ{bw, bx, by, bz} = b
  B.HQ{cw, cx, cy, cz} = c
  Con{aw, Con{ax, Con{ay, Con{az,
  Con{bw, Con{bx, Con{by, Con{bz,
  Con{cw, Con{cx, Con{cy, Con{cz, Nil{}}}}}}}}}}}}}

def h_env4(a: B.HQ, b: B.HQ, c: B.HQ, d: B.HQ) -> R.QEnv():
  B.HQ{aw, ax, ay, az} = a
  B.HQ{bw, bx, by, bz} = b
  B.HQ{cw, cx, cy, cz} = c
  B.HQ{dw, dx, dy, dz} = d
  Con{aw, Con{ax, Con{ay, Con{az,
  Con{bw, Con{bx, Con{by, Con{bz,
  Con{cw, Con{cx, Con{cy, Con{cz,
  Con{dw, Con{dx, Con{dy, Con{dz, Nil{}}}}}}}}}}}}}}}}}

def h_eq_pure(
  +env: R.QEnv(),
  +ea: R.HExpr,
  +eb: R.HExpr,
  hw: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.w(ea), R.HExpr.w(eb)})) == True{} : Bool},
  hx: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.x(ea), R.HExpr.x(eb)})) == True{} : Bool},
  hy: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.y(ea), R.HExpr.y(eb)})) == True{} : Bool},
  hz: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.z(ea), R.HExpr.z(eb)})) == True{} : Bool}
) -> B.HQ.eq(R.evalH(env, ea), R.evalH(env, eb)):
  match ea eb hw hx hy hz:
    case R.HExpr{aw, ax, ay, az} R.HExpr{bw, bx, by, bz} hw hx hy hz:
      B.AndIntro{
        R.Ring.q_eq(env, aw, bw, hw),
        B.AndIntro{
          R.Ring.q_eq(env, ax, bx, hx),
          B.AndIntro{
            R.Ring.q_eq(env, ay, by, hy),
            R.Ring.q_eq(env, az, bz, hz)}}}

# ----------------------------------------------------------------------------
# 1. 4D Quaternionic Algebra (`HQ`): Congruence, Linearity, Conjugation & Norm
# ----------------------------------------------------------------------------

def hAdd_congr(+a: B.HQ, +a2: B.HQ, +b: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a, a2), hb: B.HQ.eq(b, b2)) -> B.HQ.eq(B.HQ.add(a, b), B.HQ.add(a2, b2)):
  match a a2 b b2 ha hb:
    case B.HQ{aw, ax, ay, az} B.HQ{aw2, ax2, ay2, az2} B.HQ{bw, bx, by, bz} B.HQ{bw2, bx2, by2, bz2} B.AndIntro{haw, B.AndIntro{hax, B.AndIntro{hay, haz}}} B.AndIntro{hbw, B.AndIntro{hbx, B.AndIntro{hby, hbz}}}:
      B.AndIntro{
        B.Q.add_congr(aw, aw2, bw, bw2, haw, hbw),
        B.AndIntro{
          B.Q.add_congr(ax, ax2, bx, bx2, hax, hbx),
          B.AndIntro{
            B.Q.add_congr(ay, ay2, by, by2, hay, hby),
            B.Q.add_congr(az, az2, bz, bz2, haz, hbz)}}}

def hNeg_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.HQ.eq(B.HQ.neg(a), B.HQ.neg(b)):
  match a b h:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}:
      B.AndIntro{
        B.Q.neg_congr(aw, bw, hw),
        B.AndIntro{
          B.Q.neg_congr(ax, bx, hx),
          B.AndIntro{
            B.Q.neg_congr(ay, by, hy),
            B.Q.neg_congr(az, bz, hz)}}}

def hNeg_neg(+q: B.HQ) -> B.HQ.eq(B.HQ.neg(B.HQ.neg(q)), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.neg(R.HExpr.neg(h_v0())), h_v0(), {==}, {==}, {==}, {==})

def hSub_congr(+a: B.HQ, +a2: B.HQ, +b: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a, a2), hb: B.HQ.eq(b, b2)) -> B.HQ.eq(B.HQ.sub(a, b), B.HQ.sub(a2, b2)):
  match a a2 b b2 ha hb:
    case B.HQ{aw, ax, ay, az} B.HQ{aw2, ax2, ay2, az2} B.HQ{bw, bx, by, bz} B.HQ{bw2, bx2, by2, bz2} B.AndIntro{haw, B.AndIntro{hax, B.AndIntro{hay, haz}}} B.AndIntro{hbw, B.AndIntro{hbx, B.AndIntro{hby, hbz}}}:
      B.AndIntro{
        B.Q.sub_congr(aw, aw2, bw, bw2, haw, hbw),
        B.AndIntro{
          B.Q.sub_congr(ax, ax2, bx, bx2, hax, hbx),
          B.AndIntro{
            B.Q.sub_congr(ay, ay2, by, by2, hay, hby),
            B.Q.sub_congr(az, az2, bz, bz2, haz, hbz)}}}

def hScale_congr(+s: B.Q, +s2: B.Q, +a: B.HQ, +a2: B.HQ, +hs: B.Q.eq(s, s2), ha: B.HQ.eq(a, a2)) -> B.HQ.eq(B.HQ.scale(s, a), B.HQ.scale(s2, a2)):
  match a a2 ha:
    case B.HQ{aw, ax, ay, az} B.HQ{aw2, ax2, ay2, az2} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}:
      B.AndIntro{
        B.Q.mul_congr(s, s2, aw, aw2, hs, hw),
        B.AndIntro{
          B.Q.mul_congr(s, s2, ax, ax2, hs, hx),
          B.AndIntro{
            B.Q.mul_congr(s, s2, ay, ay2, hs, hy),
            B.Q.mul_congr(s, s2, az, az2, hs, hz)}}}

def hConj_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.HQ.eq(B.HQ.conj(a), B.HQ.conj(b)):
  match a b h:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}:
      B.AndIntro{
        hw,
        B.AndIntro{
          B.Q.neg_congr(ax, bx, hx),
          B.AndIntro{
            B.Q.neg_congr(ay, by, hy),
            B.Q.neg_congr(az, bz, hz)}}}

def hMul_congr(+a: B.HQ, +a2: B.HQ, +b: B.HQ, +b2: B.HQ, ha: B.HQ.eq(a, a2), hb: B.HQ.eq(b, b2)) -> B.HQ.eq(B.HQ.mul(a, b), B.HQ.mul(a2, b2)):
  match a a2 b b2 ha hb:
    case B.HQ{aw, ax, ay, az} B.HQ{aw2, ax2, ay2, az2} B.HQ{bw, bx, by, bz} B.HQ{bw2, bx2, by2, bz2} B.AndIntro{+haw, B.AndIntro{+hax, B.AndIntro{+hay, +haz}}} B.AndIntro{+hbw, B.AndIntro{+hbx, B.AndIntro{+hby, +hbz}}}:
      hw = B.Q.sub_congr(
        B.Q.sub(B.Q.sub(B.Q.mul(aw, bw), B.Q.mul(ax, bx)), B.Q.mul(ay, by)),
        B.Q.sub(B.Q.sub(B.Q.mul(aw2, bw2), B.Q.mul(ax2, bx2)), B.Q.mul(ay2, by2)),
        B.Q.mul(az, bz), B.Q.mul(az2, bz2),
        B.Q.sub_congr(
          B.Q.sub(B.Q.mul(aw, bw), B.Q.mul(ax, bx)),
          B.Q.sub(B.Q.mul(aw2, bw2), B.Q.mul(ax2, bx2)),
          B.Q.mul(ay, by), B.Q.mul(ay2, by2),
          B.Q.sub_congr(B.Q.mul(aw, bw), B.Q.mul(aw2, bw2), B.Q.mul(ax, bx), B.Q.mul(ax2, bx2),
            B.Q.mul_congr(aw, aw2, bw, bw2, haw, hbw), B.Q.mul_congr(ax, ax2, bx, bx2, hax, hbx)),
          B.Q.mul_congr(ay, ay2, by, by2, hay, hby)),
        B.Q.mul_congr(az, az2, bz, bz2, haz, hbz))
      hx = B.Q.sub_congr(
        B.Q.add(B.Q.add(B.Q.mul(aw, bx), B.Q.mul(ax, bw)), B.Q.mul(ay, bz)),
        B.Q.add(B.Q.add(B.Q.mul(aw2, bx2), B.Q.mul(ax2, bw2)), B.Q.mul(ay2, bz2)),
        B.Q.mul(az, by), B.Q.mul(az2, by2),
        B.Q.add_congr(
          B.Q.add(B.Q.mul(aw, bx), B.Q.mul(ax, bw)),
          B.Q.add(B.Q.mul(aw2, bx2), B.Q.mul(ax2, bw2)),
          B.Q.mul(ay, bz), B.Q.mul(ay2, bz2),
          B.Q.add_congr(B.Q.mul(aw, bx), B.Q.mul(aw2, bx2), B.Q.mul(ax, bw), B.Q.mul(ax2, bw2),
            B.Q.mul_congr(aw, aw2, bx, bx2, haw, hbx), B.Q.mul_congr(ax, ax2, bw, bw2, hax, hbw)),
          B.Q.mul_congr(ay, ay2, bz, bz2, hay, hbz)),
        B.Q.mul_congr(az, az2, by, by2, haz, hby))
      hy = B.Q.add_congr(
        B.Q.sub(B.Q.add(B.Q.mul(aw, by), B.Q.mul(ay, bw)), B.Q.mul(ax, bz)),
        B.Q.sub(B.Q.add(B.Q.mul(aw2, by2), B.Q.mul(ay2, bw2)), B.Q.mul(ax2, bz2)),
        B.Q.mul(az, bx), B.Q.mul(az2, bx2),
        B.Q.sub_congr(
          B.Q.add(B.Q.mul(aw, by), B.Q.mul(ay, bw)),
          B.Q.add(B.Q.mul(aw2, by2), B.Q.mul(ay2, bw2)),
          B.Q.mul(ax, bz), B.Q.mul(ax2, bz2),
          B.Q.add_congr(B.Q.mul(aw, by), B.Q.mul(aw2, by2), B.Q.mul(ay, bw), B.Q.mul(ay2, bw2),
            B.Q.mul_congr(aw, aw2, by, by2, haw, hby), B.Q.mul_congr(ay, ay2, bw, bw2, hay, hbw)),
          B.Q.mul_congr(ax, ax2, bz, bz2, hax, hbz)),
        B.Q.mul_congr(az, az2, bx, bx2, haz, hbx))
      hz = B.Q.sub_congr(
        B.Q.add(B.Q.add(B.Q.mul(aw, bz), B.Q.mul(az, bw)), B.Q.mul(ax, by)),
        B.Q.add(B.Q.add(B.Q.mul(aw2, bz2), B.Q.mul(az2, bw2)), B.Q.mul(ax2, by2)),
        B.Q.mul(ay, bx), B.Q.mul(ay2, bx2),
        B.Q.add_congr(
          B.Q.add(B.Q.mul(aw, bz), B.Q.mul(az, bw)),
          B.Q.add(B.Q.mul(aw2, bz2), B.Q.mul(az2, bw2)),
          B.Q.mul(ax, by), B.Q.mul(ax2, by2),
          B.Q.add_congr(B.Q.mul(aw, bz), B.Q.mul(aw2, bz2), B.Q.mul(az, bw), B.Q.mul(az2, bw2),
            B.Q.mul_congr(aw, aw2, bz, bz2, haw, hbz), B.Q.mul_congr(az, az2, bw, bw2, haz, hbw)),
          B.Q.mul_congr(ax, ax2, by, by2, hax, hby)),
        B.Q.mul_congr(ay, ay2, bx, bx2, hay, hbx))
      B.AndIntro{hw, B.AndIntro{hx, B.AndIntro{hy, hz}}}

def hNormSq_congr(+a: B.HQ, +b: B.HQ, h: B.HQ.eq(a, b)) -> B.Q.eq(B.HQ.norm_sq(a), B.HQ.norm_sq(b)):
  match a b h:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.AndIntro{+hw, B.AndIntro{+hx, B.AndIntro{+hy, +hz}}}:
      B.Q.add_congr(
        B.Q.add(B.Q.sq(aw), B.Q.sq(ax)), B.Q.add(B.Q.sq(bw), B.Q.sq(bx)),
        B.Q.add(B.Q.sq(ay), B.Q.sq(az)), B.Q.add(B.Q.sq(by), B.Q.sq(bz)),
        B.Q.add_congr(B.Q.sq(aw), B.Q.sq(bw), B.Q.sq(ax), B.Q.sq(bx),
          B.Q.mul_congr(aw, bw, aw, bw, hw, hw), B.Q.mul_congr(ax, bx, ax, bx, hx, hx)),
        B.Q.add_congr(B.Q.sq(ay), B.Q.sq(by), B.Q.sq(az), B.Q.sq(bz),
          B.Q.mul_congr(ay, by, ay, by, hy, hy), B.Q.mul_congr(az, bz, az, bz, hz, hz)))

def hNormSq_nonneg(+q: B.HQ) -> B.Q.nonneg(B.HQ.norm_sq(q)):
  match q:
    case B.HQ{w, x, y, z}:
      B.Q.add_nonneg(
        B.Q.add(B.Q.sq(w), B.Q.sq(x)), B.Q.add(B.Q.sq(y), B.Q.sq(z)),
        B.Q.add_nonneg(B.Q.sq(w), B.Q.sq(x), B.Q.sq_nonneg(w), B.Q.sq_nonneg(x)),
        B.Q.add_nonneg(B.Q.sq(y), B.Q.sq(z), B.Q.sq_nonneg(y), B.Q.sq_nonneg(z)))

def hAdd_zero_right(+q: B.HQ) -> B.HQ.eq(B.HQ.add(q, B.HQ.zero()), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.add(h_v0(), R.HExpr.zero()), h_v0(), {==}, {==}, {==}, {==})

def hAdd_zero_left(+q: B.HQ) -> B.HQ.eq(B.HQ.add(B.HQ.zero(), q), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.add(R.HExpr.zero(), h_v0()), h_v0(), {==}, {==}, {==}, {==})

def hScale_one_id(+q: B.HQ) -> B.HQ.eq(B.HQ.scale(B.Q.one(), q), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.scale(R.QC{B.Q.one()}, h_v0()), h_v0(), {==}, {==}, {==}, {==})

def hConj_conj(+q: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.conj(q)), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.conj(R.HExpr.conj(h_v0())), h_v0(), {==}, {==}, {==}, {==})

def hNormSq_conj(+q: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.conj(q)), B.HQ.norm_sq(q)):
  match q:
    case B.HQ{w, x, y, z}:
      R.Ring.q_eq(h_env1(B.HQ{w, x, y, z}), R.HExpr.norm_sq(R.HExpr.conj(h_v0())), R.HExpr.norm_sq(h_v0()), {==})

def hNormSq_neg(+q: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.neg(q)), B.HQ.norm_sq(q)):
  match q:
    case B.HQ{w, x, y, z}:
      R.Ring.q_eq(h_env1(B.HQ{w, x, y, z}), R.HExpr.norm_sq(R.HExpr.neg(h_v0())), R.HExpr.norm_sq(h_v0()), {==})

def hMul_one_right(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(q, B.HQ.one()), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.mul(h_v0(), R.HExpr.one()), h_v0(), {==}, {==}, {==}, {==})

def hMul_one_left(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.one(), q), q):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.mul(R.HExpr.one(), h_v0()), h_v0(), {==}, {==}, {==}, {==})

def hMul_zero_right(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(q, B.HQ.zero()), B.HQ.zero()):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}), R.HExpr.mul(h_v0(), R.HExpr.zero()), R.HExpr.zero(), {==}, {==}, {==}, {==})

def hMul_conj_eq_normSq(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(q, B.HQ.conj(q)), B.HQ{B.HQ.norm_sq(q), B.Q.zero(), B.Q.zero(), B.Q.zero()}):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}),
        R.HExpr.mul(h_v0(), R.HExpr.conj(h_v0())),
        R.HExpr{R.HExpr.norm_sq(h_v0()), R.QC{B.Q.zero()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}},
        {==}, {==}, {==}, {==})

def hMul_conj_eq_scale_one(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(q, B.HQ.conj(q)), B.HQ.scale(B.HQ.norm_sq(q), B.HQ.one())):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}),
        R.HExpr.mul(h_v0(), R.HExpr.conj(h_v0())),
        R.HExpr.scale(R.HExpr.norm_sq(h_v0()), R.HExpr.one()),
        {==}, {==}, {==}, {==})

def hConj_mul_eq_scale_one(+q: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.conj(q), q), B.HQ.scale(B.HQ.norm_sq(q), B.HQ.one())):
  match q:
    case B.HQ{w, x, y, z}:
      h_eq_pure(h_env1(B.HQ{w, x, y, z}),
        R.HExpr.mul(R.HExpr.conj(h_v0()), h_v0()),
        R.HExpr.scale(R.HExpr.norm_sq(h_v0()), R.HExpr.one()),
        {==}, {==}, {==}, {==})

def hAdd_comm(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.add(a, b), B.HQ.add(b, a)):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      h_eq_pure(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.add(h_v0(), h_v1()), R.HExpr.add(h_v1(), h_v0()),
        {==}, {==}, {==}, {==})

def hSub_eq_hAdd_neg(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.sub(a, b), B.HQ.add(a, B.HQ.neg(b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      h_eq_pure(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.sub(h_v0(), h_v1()), R.HExpr.add(h_v0(), R.HExpr.neg(h_v1())),
        {==}, {==}, {==}, {==})

def hRe_mul_comm(+a: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.w(B.HQ.mul(a, b)), B.HQ.w(B.HQ.mul(b, a))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      R.Ring.q_eq(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.w(R.HExpr.mul(h_v0(), h_v1())), R.HExpr.w(R.HExpr.mul(h_v1(), h_v0())), {==})

def hMul_neg_right(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.mul(a, B.HQ.neg(b)), B.HQ.neg(B.HQ.mul(a, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      h_eq_pure(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.mul(h_v0(), R.HExpr.neg(h_v1())), R.HExpr.neg(R.HExpr.mul(h_v0(), h_v1())),
        {==}, {==}, {==}, {==})

def hMul_neg_left(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.neg(a), b), B.HQ.neg(B.HQ.mul(a, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      h_eq_pure(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.mul(R.HExpr.neg(h_v0()), h_v1()), R.HExpr.neg(R.HExpr.mul(h_v0(), h_v1())),
        {==}, {==}, {==}, {==})

def hConj_mul(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.mul(a, b)), B.HQ.mul(B.HQ.conj(b), B.HQ.conj(a))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      h_eq_pure(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.conj(R.HExpr.mul(h_v0(), h_v1())), R.HExpr.mul(R.HExpr.conj(h_v1()), R.HExpr.conj(h_v0())),
        {==}, {==}, {==}, {==})

def hNormSq_mul(+a: B.HQ, +b: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.mul(a, b)), B.Q.mul(B.HQ.norm_sq(a), B.HQ.norm_sq(b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      R.Ring.q_eq(h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}),
        R.HExpr.norm_sq(R.HExpr.mul(h_v0(), h_v1())),
        R.QMul{R.HExpr.norm_sq(h_v0()), R.HExpr.norm_sq(h_v1())},
        {==})

def hAdd4(+a: B.HQ, +b: B.HQ, +c: B.HQ, +d: B.HQ) -> B.HQ.eq(B.HQ.add(B.HQ.add(a, b), B.HQ.add(c, d)), B.HQ.add(B.HQ.add(a, c), B.HQ.add(b, d))):
  match a b c d:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz} B.HQ{dw, dx, dy, dz}:
      h_eq_pure(h_env4(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}, B.HQ{dw, dx, dy, dz}),
        R.HExpr.add(R.HExpr.add(h_v0(), h_v1()), R.HExpr.add(h_v2(), h_v3())),
        R.HExpr.add(R.HExpr.add(h_v0(), h_v2()), R.HExpr.add(h_v1(), h_v3())),
        {==}, {==}, {==}, {==})

def hScale_add(+s: B.Q, +a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.scale(s, B.HQ.add(a, b)), B.HQ.add(B.HQ.scale(s, a), B.HQ.scale(s, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      +env = {Con{s, h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz})} : R.QEnv()}
      +va = R.HExpr.vars(1, 2, 3, 4)
      +vb = R.HExpr.vars(5, 6, 7, 8)
      h_eq_pure(env,
        R.HExpr.scale(R.QV{0}, R.HExpr.add(va, vb)),
        R.HExpr.add(R.HExpr.scale(R.QV{0}, va), R.HExpr.scale(R.QV{0}, vb)),
        {==}, {==}, {==}, {==})

def hScale_scale(+a: B.Q, +b: B.Q, +q: B.HQ) -> B.HQ.eq(B.HQ.scale(a, B.HQ.scale(b, q)), B.HQ.scale(B.Q.mul(a, b), q)):
  match q:
    case B.HQ{w, x, y, z}:
      +env = {Con{a, Con{b, h_env1(B.HQ{w, x, y, z})}} : R.QEnv()}
      +vq = R.HExpr.vars(2, 3, 4, 5)
      h_eq_pure(env,
        R.HExpr.scale(R.QV{0}, R.HExpr.scale(R.QV{1}, vq)),
        R.HExpr.scale(R.QMul{R.QV{0}, R.QV{1}}, vq),
        {==}, {==}, {==}, {==})

def hScale_one_eq(+s: B.Q) -> B.HQ.eq(B.HQ.scale(s, B.HQ.one()), B.HQ{s, B.Q.zero(), B.Q.zero(), B.Q.zero()}):
  h_eq_pure(Con{s, Nil{}},
    R.HExpr.scale(R.QV{0}, R.HExpr.one()),
    R.HExpr{R.QV{0}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}, R.QC{B.Q.zero()}},
    {==}, {==}, {==}, {==})

def hConj_scale(+s: B.Q, +q: B.HQ) -> B.HQ.eq(B.HQ.conj(B.HQ.scale(s, q)), B.HQ.scale(s, B.HQ.conj(q))):
  match q:
    case B.HQ{w, x, y, z}:
      +env = {Con{s, h_env1(B.HQ{w, x, y, z})} : R.QEnv()}
      +vq = R.HExpr.vars(1, 2, 3, 4)
      h_eq_pure(env,
        R.HExpr.conj(R.HExpr.scale(R.QV{0}, vq)),
        R.HExpr.scale(R.QV{0}, R.HExpr.conj(vq)),
        {==}, {==}, {==}, {==})

def hConj_pure_eq_neg(+q: B.HQ, hPure: B.HQ.is_pure(q)) -> B.HQ.eq(B.HQ.conj(q), B.HQ.neg(q)):
  match q hPure:
    case B.HQ{w, x, y, z} hPure:
      +env = h_env1(B.HQ{w, x, y, z})
      +hsw = {Con{R.EqHyp{R.QC{B.Q.two()}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, R.HExpr.conj(h_v0()), R.HExpr.neg(h_v0()), hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hNeg_pure(+u: B.HQ, hu: B.HQ.is_pure(u)) -> B.HQ.is_pure(B.HQ.neg(u)):
  match u hu:
    case B.HQ{w, x, y, z} hu:
      +env = {Con{w, Nil{}} : R.QEnv()}
      +hs = {Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QC{B.Q.zero()}, hu}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env, R.QNeg{R.QV{0}}, R.QC{B.Q.zero()}, hs, {==})

def hNormSq_scale(+s: B.Q, +q: B.HQ) -> B.Q.eq(B.HQ.norm_sq(B.HQ.scale(s, q)), B.Q.mul(B.Q.sq(s), B.HQ.norm_sq(q))):
  match q:
    case B.HQ{w, x, y, z}:
      +env = {Con{s, h_env1(B.HQ{w, x, y, z})} : R.QEnv()}
      +vq = R.HExpr.vars(1, 2, 3, 4)
      R.Ring.q_eq(env,
        R.HExpr.norm_sq(R.HExpr.scale(R.QV{0}, vq)),
        R.QMul{R.QExpr.sq(R.QV{0}), R.HExpr.norm_sq(vq)},
        {==})

def hUnit_mul_conj(+g: B.HQ, hg: B.HQ.is_unit(g)) -> B.HQ.eq(B.HQ.mul(g, B.HQ.conj(g)), B.HQ.one()):
  match g hg:
    case B.HQ{w, x, y, z} hg:
      +env = h_env1(B.HQ{w, x, y, z})
      +hsw = {Con{R.EqHyp{R.QC{B.Q.one()}, R.HExpr.norm_sq(h_v0()), R.QC{B.Q.one()}, hg}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, R.HExpr.mul(h_v0(), R.HExpr.conj(h_v0())), R.HExpr.one(), hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hConj_mul_unit(+g: B.HQ, hg: B.HQ.is_unit(g)) -> B.HQ.eq(B.HQ.mul(B.HQ.conj(g), g), B.HQ.one()):
  match g hg:
    case B.HQ{w, x, y, z} hg:
      +env = h_env1(B.HQ{w, x, y, z})
      +hsw = {Con{R.EqHyp{R.QC{B.Q.one()}, R.HExpr.norm_sq(h_v0()), R.QC{B.Q.one()}, hg}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, R.HExpr.mul(R.HExpr.conj(h_v0()), h_v0()), R.HExpr.one(), hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def hMul_add_left(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.add(a, b), c), B.HQ.add(B.HQ.mul(a, c), B.HQ.mul(b, c))):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      h_eq_pure(h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}),
        R.HExpr.mul(R.HExpr.add(h_v0(), h_v1()), h_v2()),
        R.HExpr.add(R.HExpr.mul(h_v0(), h_v2()), R.HExpr.mul(h_v1(), h_v2())),
        {==}, {==}, {==}, {==})

def hMul_add_right(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(a, B.HQ.add(b, c)), B.HQ.add(B.HQ.mul(a, b), B.HQ.mul(a, c))):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      h_eq_pure(h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}),
        R.HExpr.mul(h_v0(), R.HExpr.add(h_v1(), h_v2())),
        R.HExpr.add(R.HExpr.mul(h_v0(), h_v1()), R.HExpr.mul(h_v0(), h_v2())),
        {==}, {==}, {==}, {==})

def hMul_sub_left(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.sub(a, b), c), B.HQ.sub(B.HQ.mul(a, c), B.HQ.mul(b, c))):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      h_eq_pure(h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}),
        R.HExpr.mul(R.HExpr.sub(h_v0(), h_v1()), h_v2()),
        R.HExpr.sub(R.HExpr.mul(h_v0(), h_v2()), R.HExpr.mul(h_v1(), h_v2())),
        {==}, {==}, {==}, {==})

def hMul_sub_right(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(a, B.HQ.sub(b, c)), B.HQ.sub(B.HQ.mul(a, b), B.HQ.mul(a, c))):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      h_eq_pure(h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}),
        R.HExpr.mul(h_v0(), R.HExpr.sub(h_v1(), h_v2())),
        R.HExpr.sub(R.HExpr.mul(h_v0(), h_v1()), R.HExpr.mul(h_v0(), h_v2())),
        {==}, {==}, {==}, {==})

def hMul_assoc(+a: B.HQ, +b: B.HQ, +c: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.mul(a, b), c), B.HQ.mul(a, B.HQ.mul(b, c))):
  match a b c:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz} B.HQ{cw, cx, cy, cz}:
      h_eq_pure(h_env3(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz}, B.HQ{cw, cx, cy, cz}),
        R.HExpr.mul(R.HExpr.mul(h_v0(), h_v1()), h_v2()),
        R.HExpr.mul(h_v0(), R.HExpr.mul(h_v1(), h_v2())),
        {==}, {==}, {==}, {==})

def hMul_scale_left(+s: B.Q, +a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.mul(B.HQ.scale(s, a), b), B.HQ.scale(s, B.HQ.mul(a, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      +env = {Con{s, h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz})} : R.QEnv()}
      +va = R.HExpr.vars(1, 2, 3, 4)
      +vb = R.HExpr.vars(5, 6, 7, 8)
      h_eq_pure(env,
        R.HExpr.mul(R.HExpr.scale(R.QV{0}, va), vb),
        R.HExpr.scale(R.QV{0}, R.HExpr.mul(va, vb)),
        {==}, {==}, {==}, {==})

def hMul_scale_right(+s: B.Q, +a: B.HQ, +b: B.HQ) -> B.HQ.eq(B.HQ.mul(a, B.HQ.scale(s, b)), B.HQ.scale(s, B.HQ.mul(a, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      +env = {Con{s, h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz})} : R.QEnv()}
      +va = R.HExpr.vars(1, 2, 3, 4)
      +vb = R.HExpr.vars(5, 6, 7, 8)
      h_eq_pure(env,
        R.HExpr.mul(va, R.HExpr.scale(R.QV{0}, vb)),
        R.HExpr.scale(R.QV{0}, R.HExpr.mul(va, vb)),
        {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 2. Gauge Trace Invariance & Wilson Action Positivity (`0 <= S_YM(W)`)
# ----------------------------------------------------------------------------

def hRe_conj_invariant(+g: B.HQ, +W: B.HQ, hg: B.HQ.is_unit(g)) -> B.Q.eq(B.HQ.w(B.HQ.mul(B.HQ.mul(g, W), B.HQ.conj(g))), B.HQ.w(W)):
  match g W hg:
    case B.HQ{gw, gx, gy, gz} B.HQ{ww, wx, wy, wz} hg:
      +env = h_env2(B.HQ{gw, gx, gy, gz}, B.HQ{ww, wx, wy, wz})
      +hs = {Con{R.EqHyp{R.QV{4}, R.HExpr.norm_sq(h_v0()), R.QC{B.Q.one()}, hg}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.w(R.HExpr.mul(R.HExpr.mul(h_v0(), h_v1()), R.HExpr.conj(h_v0()))),
        R.QV{4}, hs, {==})

def wilson_dist_sq_eq_two_action(+W: B.HQ, hW: B.HQ.is_unit(W)) -> B.Q.eq(B.HQ.norm_sq(B.HQ.sub(W, B.HQ.one())), B.Q.mul(B.Q.two(), B.HQ.wilson(W))):
  match W hW:
    case B.HQ{w, x, y, z} hW:
      +env = h_env1(B.HQ{w, x, y, z})
      +hs = {Con{R.EqHyp{R.QC{B.Q.one()}, R.HExpr.norm_sq(h_v0()), R.QC{B.Q.one()}, hW}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_eq_ideal(env,
        R.HExpr.norm_sq(R.HExpr.sub(h_v0(), R.HExpr.one())),
        R.QMul{R.QC{B.Q.two()}, R.HExpr.wilson(h_v0())},
        hs, {==})

def wilson_action_nonneg(+W: B.HQ, hW: B.HQ.is_unit(W)) -> B.Q.nonneg(B.HQ.wilson(W)):
  match W hW:
    case B.HQ{w, x, y, z} hW:
      +env = h_env1(B.HQ{w, x, y, z})
      +ls = {Con{R.LeHyp.const(env, B.Q.half(), B.Q.nonneg_half(), R.QC{B.Q.zero()},
        R.HExpr.norm_sq(R.HExpr.sub(h_v0(), R.HExpr.one())),
        hNormSq_nonneg(B.HQ.sub(B.HQ{w, x, y, z}, B.HQ.one()))), Nil{}} : List<&2, R.LeHyp<env>>}
      +es = {Con{R.EqHyp{R.QC{B.Q.neg(B.Q.half())}, R.HExpr.norm_sq(h_v0()), R.QC{B.Q.one()}, hW}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.q_le_farkas(env, R.QC{B.Q.zero()}, R.HExpr.wilson(h_v0()), B.Q.zero(), B.Q.nonneg_zero(), ls, es, Nil{}, {==})

# ----------------------------------------------------------------------------
# 3. Canonical 24-Cell Hurwitz Unit, Hurwitz Primes (`p=3`, `p=5`) & Prime Waves
# ----------------------------------------------------------------------------

def hUnitSum() -> B.HQ: B.HQ{B.Q.one(), B.Q.one(), B.Q.one(), B.Q.one()}
def hurwitzHalf() -> B.HQ: B.HQ.scale(B.Q.half(), hUnitSum())

def hurwitz_half_spin_is_unit() -> B.HQ.is_unit(hurwitzHalf()):
  {==}

def hurwitz_cycles_i_to_j() -> B.HQ.eq(B.HQ.mul(B.HQ.mul(hurwitzHalf(), B.HQ.i()), B.HQ.conj(hurwitzHalf())), B.HQ.j()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hurwitz_cycles_j_to_k() -> B.HQ.eq(B.HQ.mul(B.HQ.mul(hurwitzHalf(), B.HQ.j()), B.HQ.conj(hurwitzHalf())), B.HQ.k()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hurwitz_cycles_k_to_i() -> B.HQ.eq(B.HQ.mul(B.HQ.mul(hurwitzHalf(), B.HQ.k()), B.HQ.conj(hurwitzHalf())), B.HQ.i()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def alpha1() -> B.HQ: B.HQ{B.Q.zero(), B.Q.one(), B.Q.one(), B.Q.one()}
def alpha2() -> B.HQ: B.HQ{B.Q.zero(), B.Q.one(), B.Q.neg_one(), B.Q.neg_one()}
def alpha3() -> B.HQ: B.HQ{B.Q.zero(), B.Q.neg_one(), B.Q.one(), B.Q.neg_one()}
def alpha4() -> B.HQ: B.HQ{B.Q.zero(), B.Q.neg_one(), B.Q.neg_one(), B.Q.one()}

def beta1() -> B.HQ: B.HQ{B.Q.one(), B.Q.two(), B.Q.zero(), B.Q.zero()}
def beta2() -> B.HQ: B.HQ{B.Q.one(), B.Q.neg_two(), B.Q.zero(), B.Q.zero()}
def beta3() -> B.HQ: B.HQ{B.Q.one(), B.Q.zero(), B.Q.two(), B.Q.zero()}
def beta4() -> B.HQ: B.HQ{B.Q.one(), B.Q.zero(), B.Q.neg_two(), B.Q.zero()}
def beta5() -> B.HQ: B.HQ{B.Q.one(), B.Q.zero(), B.Q.zero(), B.Q.two()}
def beta6() -> B.HQ: B.HQ{B.Q.one(), B.Q.zero(), B.Q.zero(), B.Q.neg_two()}

def alpha1_norm_three() -> B.Q.eq(B.HQ.norm_sq(alpha1()), B.Q.three()):
  {==}

def beta1_norm_five() -> B.Q.eq(B.HQ.norm_sq(beta1()), B.Q.five()):
  {==}

def hurwitz_primes_do_not_commute() -> B.Not(B.HQ.eq(B.HQ.mul(alpha1(), beta1()), B.HQ.mul(beta1(), alpha1()))):
  h =>
    hy = B.HQ.eq_y(B.HQ.mul(alpha1(), beta1()), B.HQ.mul(beta1(), alpha1()), h)
    B.Q.lt_not_le(
      B.HQ.y(B.HQ.mul(beta1(), alpha1())),
      B.HQ.y(B.HQ.mul(alpha1(), beta1())),
      B.Q.lt_of_dec(B.HQ.y(B.HQ.mul(beta1(), alpha1())), B.HQ.y(B.HQ.mul(alpha1(), beta1())), {==}),
      B.Q.le_of_eq(B.HQ.y(B.HQ.mul(alpha1(), beta1())), B.HQ.y(B.HQ.mul(beta1(), alpha1())), hy))

type PrimeWave is Data:
  PrimeWave{pi: B.HQ, normP: B.PosQ, norm_eq: B.Q.eq(B.HQ.norm_sq(pi), B.Q.of_posq(normP))}

def PrimeWave.pi(w: PrimeWave) -> B.HQ:
  PrimeWave{pi, _, _} = w
  pi

def PrimeWave.normP(w: PrimeWave) -> B.PosQ:
  PrimeWave{_, normP, _} = w
  normP

def PrimeWave.norm_eq(+w: PrimeWave) -> B.Q.eq(B.HQ.norm_sq(PrimeWave.pi(w)), B.Q.of_posq(PrimeWave.normP(w))):
  match w:
    case PrimeWave{_, _, norm_eq}:
      norm_eq

def primeWave_act(+w: PrimeWave, +v: B.HQ) -> B.HQ:
  B.HQ.scale(B.Q.inv_posq(PrimeWave.normP(w)), B.HQ.mul(B.HQ.mul(PrimeWave.pi(w), v), B.HQ.conj(PrimeWave.pi(w))))

def primeWave_comp(+w2: PrimeWave, +w1: PrimeWave) -> PrimeWave:
  match w2 w1:
    case PrimeWave{pi2, p2, h2} PrimeWave{pi1, p1, h1}:
      hNorm = B.Q.eq_trans(
        B.HQ.norm_sq(B.HQ.mul(pi2, pi1)),
        B.Q.mul(B.HQ.norm_sq(pi2), B.HQ.norm_sq(pi1)),
        B.Q.of_posq(B.PosQ.mul(p2, p1)),
        hNormSq_mul(pi2, pi1),
        B.Q.eq_trans(
          B.Q.mul(B.HQ.norm_sq(pi2), B.HQ.norm_sq(pi1)),
          B.Q.mul(B.Q.of_posq(p2), B.Q.of_posq(p1)),
          B.Q.of_posq(B.PosQ.mul(p2, p1)),
          B.Q.mul_congr(B.HQ.norm_sq(pi2), B.Q.of_posq(p2), B.HQ.norm_sq(pi1), B.Q.of_posq(p1), h2, h1),
          B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(p2, p1)), B.Q.mul(B.Q.of_posq(p2), B.Q.of_posq(p1)), B.PosQ.q_mul(p2, p1))))
      PrimeWave{B.HQ.mul(pi2, pi1), B.PosQ.mul(p2, p1), hNorm}

def posq_mul_inv_one(+p: B.PosQ) -> B.Q.eq(B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)), B.Q.one()):
  B.Q.eq_trans(
    B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)),
    B.Q.of_posq(B.PosQ.mul(p, B.PosQ.inv(p))),
    B.Q.one(),
    B.Q.eq_sym(B.Q.of_posq(B.PosQ.mul(p, B.PosQ.inv(p))), B.Q.mul(B.Q.of_posq(p), B.Q.inv_posq(p)), B.PosQ.q_mul(p, B.PosQ.inv(p))),
    B.PosQ.q_eq_of_eq(B.PosQ.mul(p, B.PosQ.inv(p)), B.PosQ.one(), B.PosQ.inv_cancel(p)))

def posq_inv_mul(+p2: B.PosQ, +p1: B.PosQ) -> B.Q.eq(B.Q.inv_posq(B.PosQ.mul(p2, p1)), B.Q.mul(B.Q.inv_posq(p2), B.Q.inv_posq(p1))):
  match p2 p1:
    case B.PosQ{n2, d2} B.PosQ{n1, d1}:
      B.PosQ.q_mul(B.PosQ{d2, n2}, B.PosQ{d1, n1})

def prime_wave_preserves_normSq(+w: PrimeWave, +v: B.HQ) -> B.Q.eq(B.HQ.norm_sq(primeWave_act(w, v)), B.HQ.norm_sq(v)):
  match w:
    case PrimeWave{pi, normP, hNorm}:
      +invP = B.Q.inv_posq(normP)
      +piV = B.HQ.mul(pi, v)
      +piC = B.HQ.conj(pi)
      s1 = hNormSq_scale(invP, B.HQ.mul(piV, piC))
      s2 = B.Q.mul_congr_r(B.Q.sq(invP),
        B.HQ.norm_sq(B.HQ.mul(piV, piC)),
        B.Q.mul(B.Q.mul(B.HQ.norm_sq(pi), B.HQ.norm_sq(v)), B.HQ.norm_sq(pi)),
        B.Q.eq_trans(
          B.HQ.norm_sq(B.HQ.mul(piV, piC)),
          B.Q.mul(B.HQ.norm_sq(piV), B.HQ.norm_sq(piC)),
          B.Q.mul(B.Q.mul(B.HQ.norm_sq(pi), B.HQ.norm_sq(v)), B.HQ.norm_sq(pi)),
          hNormSq_mul(piV, piC),
          B.Q.mul_congr(B.HQ.norm_sq(piV), B.Q.mul(B.HQ.norm_sq(pi), B.HQ.norm_sq(v)),
            B.HQ.norm_sq(piC), B.HQ.norm_sq(pi), hNormSq_mul(pi, v), hNormSq_conj(pi))))
      +env = {Con{B.Q.of_posq(normP), Con{invP, Con{B.HQ.norm_sq(pi), Con{B.HQ.norm_sq(v), Nil{}}}}} : R.QEnv()}
      +vp = R.QExpr.v(0)
      +vinv = R.QExpr.v(1)
      +vnpi = R.QExpr.v(2)
      +vnv = R.QExpr.v(3)
      +fac = R.QExpr.mul(vnv, R.QExpr.add(R.QExpr.mul(vinv, vnpi), R.QExpr.c(B.Q.one())))
      +hs = {
        Con{R.EqHyp{R.QExpr.mul(fac, vinv), vnpi, vp, hNorm},
        Con{R.EqHyp{fac, R.QExpr.mul(vp, vinv), R.QExpr.c(B.Q.one()), posq_mul_inv_one(normP)}, Nil{}}}
        : List<&2, R.EqHyp<env>>}
      s3 = R.Ring.q_eq_ideal(env,
        R.QMul{R.QExpr.sq(vinv), R.QMul{R.QMul{vnpi, vnv}, vnpi}},
        vnv, hs, {==})
      B.Q.eq_trans(
        B.HQ.norm_sq(B.HQ.scale(invP, B.HQ.mul(piV, piC))),
        B.Q.mul(B.Q.sq(invP), B.HQ.norm_sq(B.HQ.mul(piV, piC))),
        B.HQ.norm_sq(v),
        s1,
        B.Q.eq_trans(
          B.Q.mul(B.Q.sq(invP), B.HQ.norm_sq(B.HQ.mul(piV, piC))),
          B.Q.mul(B.Q.sq(invP), B.Q.mul(B.Q.mul(B.HQ.norm_sq(pi), B.HQ.norm_sq(v)), B.HQ.norm_sq(pi))),
          B.HQ.norm_sq(v),
          s2, s3))

def prime_wave_comp_functorial(+w2: PrimeWave, +w1: PrimeWave, +v: B.HQ) -> B.HQ.eq(primeWave_act(primeWave_comp(w2, w1), v), primeWave_act(w2, primeWave_act(w1, v))):
  match w2 w1:
    case PrimeWave{pi2, p2, h2} PrimeWave{pi1, p1, h1}:
      +i2 = B.Q.inv_posq(p2)
      +i1 = B.Q.inv_posq(p1)
      +pi2C = B.HQ.conj(pi2)
      +pi1C = B.HQ.conj(pi1)
      +inner = B.HQ.mul(B.HQ.mul(pi1, v), pi1C)
      hInv = posq_inv_mul(p2, p1)
      hConj = B.HQ.eq_trans(
        B.HQ.mul(B.HQ.mul(B.HQ.mul(pi2, pi1), v), B.HQ.conj(B.HQ.mul(pi2, pi1))),
        B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), B.HQ.mul(pi1C, pi2C)),
        B.HQ.mul(B.HQ.mul(pi2, inner), pi2C),
        hMul_congr(
          B.HQ.mul(B.HQ.mul(pi2, pi1), v), B.HQ.mul(pi2, B.HQ.mul(pi1, v)),
          B.HQ.conj(B.HQ.mul(pi2, pi1)), B.HQ.mul(pi1C, pi2C),
          hMul_assoc(pi2, pi1, v), hConj_mul(pi2, pi1)),
        B.HQ.eq_trans(
          B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), B.HQ.mul(pi1C, pi2C)),
          B.HQ.mul(B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), pi1C), pi2C),
          B.HQ.mul(B.HQ.mul(pi2, inner), pi2C),
          B.HQ.eq_sym(
            B.HQ.mul(B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), pi1C), pi2C),
            B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), B.HQ.mul(pi1C, pi2C)),
            hMul_assoc(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), pi1C, pi2C)),
          hMul_congr(
            B.HQ.mul(B.HQ.mul(pi2, B.HQ.mul(pi1, v)), pi1C), B.HQ.mul(pi2, inner),
            pi2C, pi2C,
            hMul_assoc(pi2, B.HQ.mul(pi1, v), pi1C), B.HQ.eq_refl(pi2C))))
      hRHS = B.HQ.eq_trans(
        B.HQ.scale(i2, B.HQ.mul(B.HQ.mul(pi2, B.HQ.scale(i1, inner)), pi2C)),
        B.HQ.scale(i2, B.HQ.scale(i1, B.HQ.mul(B.HQ.mul(pi2, inner), pi2C))),
        B.HQ.scale(B.Q.mul(i2, i1), B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)),
        hScale_congr(i2, i2,
          B.HQ.mul(B.HQ.mul(pi2, B.HQ.scale(i1, inner)), pi2C),
          B.HQ.scale(i1, B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)),
          B.Q.eq_refl(i2),
          B.HQ.eq_trans(
            B.HQ.mul(B.HQ.mul(pi2, B.HQ.scale(i1, inner)), pi2C),
            B.HQ.mul(B.HQ.scale(i1, B.HQ.mul(pi2, inner)), pi2C),
            B.HQ.scale(i1, B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)),
            hMul_congr(
              B.HQ.mul(pi2, B.HQ.scale(i1, inner)), B.HQ.scale(i1, B.HQ.mul(pi2, inner)),
              pi2C, pi2C,
              hMul_scale_right(i1, pi2, inner), B.HQ.eq_refl(pi2C)),
            hMul_scale_left(i1, B.HQ.mul(pi2, inner), pi2C))),
        hScale_scale(i2, i1, B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)))
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.inv_posq(B.PosQ.mul(p2, p1)), B.HQ.mul(B.HQ.mul(B.HQ.mul(pi2, pi1), v), B.HQ.conj(B.HQ.mul(pi2, pi1)))),
        B.HQ.scale(B.Q.mul(i2, i1), B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)),
        B.HQ.scale(i2, B.HQ.mul(B.HQ.mul(pi2, B.HQ.scale(i1, inner)), pi2C)),
        hScale_congr(B.Q.inv_posq(B.PosQ.mul(p2, p1)), B.Q.mul(i2, i1),
          B.HQ.mul(B.HQ.mul(B.HQ.mul(pi2, pi1), v), B.HQ.conj(B.HQ.mul(pi2, pi1))),
          B.HQ.mul(B.HQ.mul(pi2, inner), pi2C),
          hInv, hConj),
        B.HQ.eq_sym(
          B.HQ.scale(i2, B.HQ.mul(B.HQ.mul(pi2, B.HQ.scale(i1, inner)), pi2C)),
          B.HQ.scale(B.Q.mul(i2, i1), B.HQ.mul(B.HQ.mul(pi2, inner), pi2C)),
          hRHS))

# ----------------------------------------------------------------------------
# 4. Infinitesimal `dt^2 = 0` Dual Numbers & Dual Quaternions (`DualQ`, `DualHQ`)
# ----------------------------------------------------------------------------

type DualQ is Data:
  DualQ{val: B.Q, d: B.Q}

def DualQ.val(a: DualQ) -> B.Q:
  DualQ{val, _} = a
  val

def DualQ.d(a: DualQ) -> B.Q:
  DualQ{_, d} = a
  d

def dualQ_add(+a: DualQ, +b: DualQ) -> DualQ:
  DualQ{av, ad} = a
  DualQ{bv, bd} = b
  DualQ{B.Q.add(av, bv), B.Q.add(ad, bd)}

def dualQ_mul(+a: DualQ, +b: DualQ) -> DualQ:
  DualQ{av, ad} = a
  DualQ{bv, bd} = b
  DualQ{B.Q.mul(av, bv), B.Q.add(B.Q.mul(av, bd), B.Q.mul(ad, bv))}

type DualHQ is Data:
  DualHQ{val: B.HQ, d: B.HQ}

def DualHQ.val(x: DualHQ) -> B.HQ:
  DualHQ{val, _} = x
  val

def DualHQ.d(x: DualHQ) -> B.HQ:
  DualHQ{_, d} = x
  d

def dualH_one() -> DualHQ: DualHQ{B.HQ.one(), B.HQ.zero()}
def dualH_const(a: B.HQ) -> DualHQ: DualHQ{a, B.HQ.zero()}

def dualH_conj(x: DualHQ) -> DualHQ:
  DualHQ{val, d} = x
  DualHQ{B.HQ.conj(val), B.HQ.conj(d)}

def dualH_mul(+x: DualHQ, +y: DualHQ) -> DualHQ:
  DualHQ{xv, xd} = x
  DualHQ{yv, yd} = y
  DualHQ{B.HQ.mul(xv, yv), B.HQ.add(B.HQ.mul(xv, yd), B.HQ.mul(xd, yv))}

def dualH_eq(+x: DualHQ, +y: DualHQ) -> Data:
  B.PAnd<&2, &2, B.HQ.eq(DualHQ.val(x), DualHQ.val(y)), B.HQ.eq(DualHQ.d(x), DualHQ.d(y))>
