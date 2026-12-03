import Base
import ../kernel/rationals.bend as B
import ../kernel/polynomials.bend as R
import ../kernel/primes.bend as P

# ============================================================================
# Theory of N (`ToN`) — Stdlib Pillar: `SU(2)` Gauge Frames, Loops & Hecke
# Channels (`stdlib/gauge.bend`)
#
# Built directly on `kernel/rationals.bend`, `kernel/polynomials.bend`, and
# `kernel/primes.bend` in 100% pure Bend 2: ZERO axioms, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination.
#
# Migrates every definition, structure, inductive, witness, and theorem from
# `ToN/Kernel/Gauge.lean`:
#   1. Continuous `SU(2)` Quaternionic Dagger Category (`SpinFrame`, act,
#      comp, dag) & `dt^2 = 0` Tangent Functor (`spinFrame_tangent`,
#      `tangent_functor_chain_rule`).
#   2. Arbitrary-Length Loop Gauge Invariance = Natural Isomorphism
#      (`GaugeEdge`, `GaugePath`, `pathProdOrig`, `pathProdTrans`,
#      `naturality_path_transport`, `natural_iso_loop_conjugation`,
#      `wilsonAction_congr`, `natural_iso_preserves_wilson_action`).
#   3. Hurwitz-Prime Hecke Channels (`T3`, `T5`) & Non-Abelian Commutativity
#      (`T3 (T5 v) = T5 (T3 v) = (1/45) • v`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Continuous Quaternionic `SU(2)` Dagger Category & `dt^2 = 0` Tangent Functor
# ----------------------------------------------------------------------------

type SpinFrame is Data:
  SpinFrame{g: B.HQ, unit: B.HQ.is_unit(g)}

def SpinFrame.g(u: SpinFrame) -> B.HQ:
  SpinFrame{g, _} = u
  g

def SpinFrame.unit(+u: SpinFrame) -> B.HQ.is_unit(SpinFrame.g(u)):
  match u:
    case SpinFrame{_, unit}:
      unit

def spinFrame_id() -> SpinFrame:
  SpinFrame{B.HQ.one(), {==}}

def spinFrame_dag(+u: SpinFrame) -> SpinFrame:
  SpinFrame{
    B.HQ.conj(SpinFrame.g(u)),
    B.Q.eq_trans(
      B.HQ.norm_sq(B.HQ.conj(SpinFrame.g(u))),
      B.HQ.norm_sq(SpinFrame.g(u)),
      B.Q.one(),
      P.hNormSq_conj(SpinFrame.g(u)),
      SpinFrame.unit(u))}

def spinFrame_comp(+v: SpinFrame, +u: SpinFrame) -> SpinFrame:
  SpinFrame{
    B.HQ.mul(SpinFrame.g(v), SpinFrame.g(u)),
    B.Q.eq_trans(
      B.HQ.norm_sq(B.HQ.mul(SpinFrame.g(v), SpinFrame.g(u))),
      B.Q.mul(B.HQ.norm_sq(SpinFrame.g(v)), B.HQ.norm_sq(SpinFrame.g(u))),
      B.Q.one(),
      P.hNormSq_mul(SpinFrame.g(v), SpinFrame.g(u)),
      B.Q.eq_trans(
        B.Q.mul(B.HQ.norm_sq(SpinFrame.g(v)), B.HQ.norm_sq(SpinFrame.g(u))),
        B.Q.mul(B.Q.one(), B.Q.one()),
        B.Q.one(),
        B.Q.mul_congr(
          B.HQ.norm_sq(SpinFrame.g(v)), B.Q.one(),
          B.HQ.norm_sq(SpinFrame.g(u)), B.Q.one(),
          SpinFrame.unit(v), SpinFrame.unit(u)),
        B.Q.mul_one_l(B.Q.one())))}

def spinFrame_act(+u: SpinFrame, +X: B.HQ) -> B.HQ:
  B.HQ.mul(B.HQ.mul(SpinFrame.g(u), X), B.HQ.conj(SpinFrame.g(u)))

def spinFrame_tangent(+u: SpinFrame, +X: P.DualHQ) -> P.DualHQ:
  P.DualHQ{spinFrame_act(u, P.DualHQ.val(X)), spinFrame_act(u, P.DualHQ.d(X))}

def hConj_one() -> B.HQ.eq(B.HQ.conj(B.HQ.one()), B.HQ.one()):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def spinFrame_id_act(+X: B.HQ) -> B.HQ.eq(spinFrame_act(spinFrame_id(), X), X):
  s1 = P.hMul_congr(
    B.HQ.mul(B.HQ.one(), X), X,
    B.HQ.conj(B.HQ.one()), B.HQ.one(),
    P.hMul_one_left(X), hConj_one())
  B.HQ.eq_trans(
    B.HQ.mul(B.HQ.mul(B.HQ.one(), X), B.HQ.conj(B.HQ.one())),
    B.HQ.mul(X, B.HQ.one()),
    X,
    s1,
    P.hMul_one_right(X))

def spinFrame_comp_act(+v: SpinFrame, +u: SpinFrame, +X: B.HQ) -> B.HQ.eq(spinFrame_act(spinFrame_comp(v, u), X), spinFrame_act(v, spinFrame_act(u, X))):
  +vg = SpinFrame.g(v)
  +ug = SpinFrame.g(u)
  +vgC = B.HQ.conj(vg)
  +ugC = B.HQ.conj(ug)
  +ugX = B.HQ.mul(ug, X)
  +vgugX = B.HQ.mul(vg, ugX)
  s1 = P.hMul_congr(
    B.HQ.mul(B.HQ.mul(vg, ug), X), vgugX,
    B.HQ.conj(B.HQ.mul(vg, ug)), B.HQ.mul(ugC, vgC),
    P.hMul_assoc(vg, ug, X), P.hConj_mul(vg, ug))
  s2 = B.HQ.eq_sym(
    B.HQ.mul(B.HQ.mul(vgugX, ugC), vgC),
    B.HQ.mul(vgugX, B.HQ.mul(ugC, vgC)),
    P.hMul_assoc(vgugX, ugC, vgC))
  s3 = P.hMul_congr(
    B.HQ.mul(vgugX, ugC), B.HQ.mul(vg, B.HQ.mul(ugX, ugC)),
    vgC, vgC,
    P.hMul_assoc(vg, ugX, ugC), B.HQ.eq_refl(vgC))
  B.HQ.eq_trans(
    B.HQ.mul(B.HQ.mul(B.HQ.mul(vg, ug), X), B.HQ.conj(B.HQ.mul(vg, ug))),
    B.HQ.mul(vgugX, B.HQ.mul(ugC, vgC)),
    B.HQ.mul(B.HQ.mul(vg, B.HQ.mul(ugX, ugC)), vgC),
    s1,
    B.HQ.eq_trans(
      B.HQ.mul(vgugX, B.HQ.mul(ugC, vgC)),
      B.HQ.mul(B.HQ.mul(vgugX, ugC), vgC),
      B.HQ.mul(B.HQ.mul(vg, B.HQ.mul(ugX, ugC)), vgC),
      s2, s3))

def spinFrame_dag_comp(+v: SpinFrame, +u: SpinFrame) -> B.HQ.eq(SpinFrame.g(spinFrame_dag(spinFrame_comp(v, u))), SpinFrame.g(spinFrame_comp(spinFrame_dag(u), spinFrame_dag(v)))):
  P.hConj_mul(SpinFrame.g(v), SpinFrame.g(u))

def spinFrame_dag_inv(+u: SpinFrame, +X: B.HQ) -> B.HQ.eq(spinFrame_act(spinFrame_dag(u), spinFrame_act(u, X)), X):
  +g = SpinFrame.g(u)
  +gC = B.HQ.conj(g)
  +gg = B.HQ.mul(gC, g)
  s1 = B.HQ.eq_sym(
    spinFrame_act(spinFrame_comp(spinFrame_dag(u), u), X),
    spinFrame_act(spinFrame_dag(u), spinFrame_act(u, X)),
    spinFrame_comp_act(spinFrame_dag(u), u, X))
  +hUnit = P.hConj_mul_unit(g, SpinFrame.unit(u))
  s2 = P.hMul_congr(
    B.HQ.mul(gg, X), B.HQ.mul(B.HQ.one(), X),
    B.HQ.conj(gg), B.HQ.conj(B.HQ.one()),
    P.hMul_congr(gg, B.HQ.one(), X, X, hUnit, B.HQ.eq_refl(X)),
    P.hConj_congr(gg, B.HQ.one(), hUnit))
  B.HQ.eq_trans(
    spinFrame_act(spinFrame_dag(u), spinFrame_act(u, X)),
    spinFrame_act(spinFrame_comp(spinFrame_dag(u), u), X),
    X,
    s1,
    B.HQ.eq_trans(
      spinFrame_act(spinFrame_comp(spinFrame_dag(u), u), X),
      spinFrame_act(spinFrame_id(), X),
      X,
      s2,
      spinFrame_id_act(X)))

def tangent_functor_chain_rule(+v: SpinFrame, +u: SpinFrame, +X: P.DualHQ) -> P.dualH_eq(spinFrame_tangent(spinFrame_comp(v, u), X), spinFrame_tangent(v, spinFrame_tangent(u, X))):
  B.AndIntro{
    spinFrame_comp_act(v, u, P.DualHQ.val(X)),
    spinFrame_comp_act(v, u, P.DualHQ.d(X))}

# ----------------------------------------------------------------------------
# 2. Arbitrary-Length Loop Gauge Invariance = Natural Isomorphism (`GaugePath`)
# ----------------------------------------------------------------------------

type GaugeEdge<-x: SpinFrame, -y: SpinFrame> is Data:
  GaugeEdge{
    U: B.HQ,
    U_prime: B.HQ,
    naturality: B.HQ.eq(B.HQ.mul(U_prime, SpinFrame.g(x)), B.HQ.mul(SpinFrame.g(y), U))
  }

def GaugeEdge.U(-x: SpinFrame, -y: SpinFrame, e: GaugeEdge<x, y>) -> B.HQ:
  GaugeEdge{U, _, _} = e
  U

def GaugeEdge.U_prime(-x: SpinFrame, -y: SpinFrame, e: GaugeEdge<x, y>) -> B.HQ:
  GaugeEdge{_, U_prime, _} = e
  U_prime

def GaugeEdge.naturality(-x: SpinFrame, -y: SpinFrame, +e: GaugeEdge<x, y>) -> B.HQ.eq(B.HQ.mul(GaugeEdge.U_prime(x, y, e), SpinFrame.g(x)), B.HQ.mul(SpinFrame.g(y), GaugeEdge.U(x, y, e))):
  match e:
    case GaugeEdge{_, _, nat}:
      nat

type GaugePath<-x: SpinFrame, -y: SpinFrame> is Data:
  GPNil{eq: {x == y : SpinFrame}}
  GPCons{mid: SpinFrame, edge: GaugeEdge<x, mid>, rest: GaugePath<mid, y>}

def GaugePath.nil(-x: SpinFrame) -> GaugePath<x, x>:
  GPNil{{==}}

def GaugePath.cons(-x: SpinFrame, y: SpinFrame, -z: SpinFrame, edge: GaugeEdge<x, y>, rest: GaugePath<y, z>) -> GaugePath<x, z>:
  GPCons{y, edge, rest}

def pathProdOrig(-x: SpinFrame, -y: SpinFrame, p: GaugePath<x, y>) -> B.HQ:
  match p:
    case GPNil{_}:
      B.HQ.one()
    case GPCons{mid, GaugeEdge{U, _, _}, rest}:
      B.HQ.mul(pathProdOrig(mid, y, rest), U)

def pathProdTrans(-x: SpinFrame, -y: SpinFrame, p: GaugePath<x, y>) -> B.HQ:
  match p:
    case GPNil{_}:
      B.HQ.one()
    case GPCons{mid, GaugeEdge{_, U_prime, _}, rest}:
      B.HQ.mul(pathProdTrans(mid, y, rest), U_prime)

def naturality_path_transport.go(
  -x: SpinFrame,
  +y: SpinFrame,
  +p: GaugePath<x, y>,
  +xv: SpinFrame,
  ex: {x == xv : SpinFrame}
) -> B.HQ.eq(B.HQ.mul(pathProdTrans(x, y, p), SpinFrame.g(xv)), B.HQ.mul(SpinFrame.g(y), pathProdOrig(x, y, p))):
  match p:
    case GPNil{eq}:
      exy = Equal.trans(SpinFrame, xv, x, y, Equal.sym(SpinFrame, x, xv, ex), eq)
      %exy : B.HQ.eq(B.HQ.mul(B.HQ.one(), SpinFrame.g(xv)), B.HQ.mul(SpinFrame.g(_), B.HQ.one()))
      B.HQ.eq_trans(
        B.HQ.mul(B.HQ.one(), SpinFrame.g(xv)),
        SpinFrame.g(xv),
        B.HQ.mul(SpinFrame.g(xv), B.HQ.one()),
        P.hMul_one_left(SpinFrame.g(xv)),
        B.HQ.eq_sym(B.HQ.mul(SpinFrame.g(xv), B.HQ.one()), SpinFrame.g(xv), P.hMul_one_right(SpinFrame.g(xv))))
    case GPCons{mid, GaugeEdge{U, U_prime, nat}, rest}:
      ih = naturality_path_transport.go(mid, y, rest, mid, {==})
      nat2 = B.Eq.subst(
        SpinFrame,
        t => B.HQ.eq(B.HQ.mul(U_prime, SpinFrame.g(t)), B.HQ.mul(SpinFrame.g(mid), U)),
        x, xv, ex, nat)
      +pT = pathProdTrans(mid, y, rest)
      +pO = pathProdOrig(mid, y, rest)
      +gx = SpinFrame.g(xv)
      +gm = SpinFrame.g(mid)
      +gy = SpinFrame.g(y)
      s1 = P.hMul_assoc(pT, U_prime, gx)
      s2 = P.hMul_congr(pT, pT, B.HQ.mul(U_prime, gx), B.HQ.mul(gm, U), B.HQ.eq_refl(pT), nat2)
      s3 = B.HQ.eq_sym(B.HQ.mul(B.HQ.mul(pT, gm), U), B.HQ.mul(pT, B.HQ.mul(gm, U)), P.hMul_assoc(pT, gm, U))
      s4 = P.hMul_congr(B.HQ.mul(pT, gm), B.HQ.mul(gy, pO), U, U, ih, B.HQ.eq_refl(U))
      s5 = P.hMul_assoc(gy, pO, U)
      B.HQ.eq_trans(
        B.HQ.mul(B.HQ.mul(pT, U_prime), gx),
        B.HQ.mul(pT, B.HQ.mul(U_prime, gx)),
        B.HQ.mul(gy, B.HQ.mul(pO, U)),
        s1,
        B.HQ.eq_trans(
          B.HQ.mul(pT, B.HQ.mul(U_prime, gx)),
          B.HQ.mul(pT, B.HQ.mul(gm, U)),
          B.HQ.mul(gy, B.HQ.mul(pO, U)),
          s2,
          B.HQ.eq_trans(
            B.HQ.mul(pT, B.HQ.mul(gm, U)),
            B.HQ.mul(B.HQ.mul(pT, gm), U),
            B.HQ.mul(gy, B.HQ.mul(pO, U)),
            s3,
            B.HQ.eq_trans(
              B.HQ.mul(B.HQ.mul(pT, gm), U),
              B.HQ.mul(B.HQ.mul(gy, pO), U),
              B.HQ.mul(gy, B.HQ.mul(pO, U)),
              s4, s5))))

def naturality_path_transport(+x: SpinFrame, +y: SpinFrame, +p: GaugePath<x, y>) -> B.HQ.eq(B.HQ.mul(pathProdTrans(x, y, p), SpinFrame.g(x)), B.HQ.mul(SpinFrame.g(y), pathProdOrig(x, y, p))):
  naturality_path_transport.go(x, y, p, x, {==})

def natural_iso_loop_conjugation(+x: SpinFrame, +loop: GaugePath<x, x>) -> B.HQ.eq(pathProdTrans(x, x, loop), B.HQ.mul(B.HQ.mul(SpinFrame.g(x), pathProdOrig(x, x, loop)), B.HQ.conj(SpinFrame.g(x)))):
  +pT = pathProdTrans(x, x, loop)
  +pO = pathProdOrig(x, x, loop)
  +gx = SpinFrame.g(x)
  +gxC = B.HQ.conj(gx)
  s1 = B.HQ.eq_sym(
    B.HQ.mul(pT, B.HQ.mul(gx, gxC)),
    pT,
    B.HQ.eq_trans(
      B.HQ.mul(pT, B.HQ.mul(gx, gxC)),
      B.HQ.mul(pT, B.HQ.one()),
      pT,
      P.hMul_congr(pT, pT, B.HQ.mul(gx, gxC), B.HQ.one(), B.HQ.eq_refl(pT), P.hUnit_mul_conj(gx, SpinFrame.unit(x))),
      P.hMul_one_right(pT)))
  s2 = B.HQ.eq_sym(
    B.HQ.mul(B.HQ.mul(pT, gx), gxC),
    B.HQ.mul(pT, B.HQ.mul(gx, gxC)),
    P.hMul_assoc(pT, gx, gxC))
  s3 = P.hMul_congr(
    B.HQ.mul(pT, gx), B.HQ.mul(gx, pO),
    gxC, gxC,
    naturality_path_transport(x, x, loop), B.HQ.eq_refl(gxC))
  B.HQ.eq_trans(
    pT,
    B.HQ.mul(pT, B.HQ.mul(gx, gxC)),
    B.HQ.mul(B.HQ.mul(gx, pO), gxC),
    s1,
    B.HQ.eq_trans(
      B.HQ.mul(pT, B.HQ.mul(gx, gxC)),
      B.HQ.mul(B.HQ.mul(pT, gx), gxC),
      B.HQ.mul(B.HQ.mul(gx, pO), gxC),
      s2, s3))

def wilsonAction_congr(+a: B.HQ, +b: B.HQ, h: B.Q.eq(B.HQ.w(a), B.HQ.w(b))) -> B.Q.eq(B.HQ.wilson(a), B.HQ.wilson(b)):
  B.Q.sub_congr(B.Q.one(), B.Q.one(), B.HQ.w(a), B.HQ.w(b), B.Q.eq_refl(B.Q.one()), h)

def natural_iso_preserves_wilson_action(+x: SpinFrame, +loop: GaugePath<x, x>) -> B.Q.eq(B.HQ.wilson(pathProdTrans(x, x, loop)), B.HQ.wilson(pathProdOrig(x, x, loop))):
  +pT = pathProdTrans(x, x, loop)
  +pO = pathProdOrig(x, x, loop)
  +gx = SpinFrame.g(x)
  +conjO = B.HQ.mul(B.HQ.mul(gx, pO), B.HQ.conj(gx))
  wilsonAction_congr(
    pT, pO,
    B.Q.eq_trans(
      B.HQ.w(pT),
      B.HQ.w(conjO),
      B.HQ.w(pO),
      B.HQ.eq_w(pT, conjO, natural_iso_loop_conjugation(x, loop)),
      P.hRe_conj_invariant(gx, pO, SpinFrame.unit(x))))

# ----------------------------------------------------------------------------
# 3. Hurwitz-Prime Hecke Channels (`T3`, `T5`) & Non-Abelian Commutativity
# ----------------------------------------------------------------------------

def posTwelfth() -> B.PosQ: B.PosQ.twelfth()
def posFifteenth() -> B.PosQ: B.PosQ.fifteenth()
def posThirtieth() -> B.PosQ: B.PosQ.thirtieth()
def posFortyFifth() -> B.PosQ: B.PosQ.forty_fifth()
def posFifteen() -> B.PosQ: B.PosQ.fifteen()
def posEightFifteenths() -> B.PosQ: B.PosQ.eight_fifteenths()
def posSevenFifteenths() -> B.PosQ: B.PosQ.seven_fifteenths()

def qThird() -> B.Q: B.Q.of_posq(B.PosQ.third())
def qNegThird() -> B.Q: B.Q.neg(qThird())
def qTwelfth() -> B.Q: B.Q.of_posq(B.PosQ.twelfth())
def qFifteenth() -> B.Q: B.Q.of_posq(B.PosQ.fifteenth())
def qNegFifteenth() -> B.Q: B.Q.neg(qFifteenth())
def qThirtieth() -> B.Q: B.Q.of_posq(B.PosQ.thirtieth())
def qFortyFifth() -> B.Q: B.Q.of_posq(B.PosQ.forty_fifth())

def qMul_twelfth_twelve() -> B.Q.eq(B.Q.mul(qTwelfth(), B.Q.of_pos(B.Pos.twelve())), B.Q.one()):
  {==}

def qMul_twelfth_negFour() -> B.Q.eq(B.Q.mul(qTwelfth(), B.Q.neg_four()), qNegThird()):
  {==}

def qMul_thirtieth_thirty() -> B.Q.eq(B.Q.mul(qThirtieth(), B.Q.of_pos(B.Pos.thirty())), B.Q.one()):
  {==}

def qMul_thirtieth_negTwo() -> B.Q.eq(B.Q.mul(qThirtieth(), B.Q.neg_two()), qNegFifteenth()):
  {==}

def qMul_negThird_negFifteenth() -> B.Q.eq(B.Q.mul(qNegThird(), qNegFifteenth()), qFortyFifth()):
  {==}

def qMul_fifteen_fifteenth() -> B.Q.eq(B.Q.mul(B.Q.of_posq(B.PosQ.fifteen()), qFifteenth()), B.Q.one()):
  {==}

def conjBy(+p: B.HQ, +v: B.HQ) -> B.HQ:
  B.HQ.mul(B.HQ.mul(p, v), B.HQ.conj(p))

def conjBy_congr(+p: B.HQ, +v: B.HQ, +v2: B.HQ, hv: B.HQ.eq(v, v2)) -> B.HQ.eq(conjBy(p, v), conjBy(p, v2)):
  P.hMul_congr(
    B.HQ.mul(p, v), B.HQ.mul(p, v2),
    B.HQ.conj(p), B.HQ.conj(p),
    P.hMul_congr(p, p, v, v2, B.HQ.eq_refl(p), hv),
    B.HQ.eq_refl(B.HQ.conj(p)))

def conjBy_add(+p: B.HQ, +a: B.HQ, +b: B.HQ) -> B.HQ.eq(conjBy(p, B.HQ.add(a, b)), B.HQ.add(conjBy(p, a), conjBy(p, b))):
  +pC = B.HQ.conj(p)
  B.HQ.eq_trans(
    B.HQ.mul(B.HQ.mul(p, B.HQ.add(a, b)), pC),
    B.HQ.mul(B.HQ.add(B.HQ.mul(p, a), B.HQ.mul(p, b)), pC),
    B.HQ.add(B.HQ.mul(B.HQ.mul(p, a), pC), B.HQ.mul(B.HQ.mul(p, b), pC)),
    P.hMul_congr(
      B.HQ.mul(p, B.HQ.add(a, b)), B.HQ.add(B.HQ.mul(p, a), B.HQ.mul(p, b)),
      pC, pC,
      P.hMul_add_right(p, a, b), B.HQ.eq_refl(pC)),
    P.hMul_add_left(B.HQ.mul(p, a), B.HQ.mul(p, b), pC))

def conjBy_scale(+p: B.HQ, +s: B.Q, +v: B.HQ) -> B.HQ.eq(conjBy(p, B.HQ.scale(s, v)), B.HQ.scale(s, conjBy(p, v))):
  +pC = B.HQ.conj(p)
  B.HQ.eq_trans(
    B.HQ.mul(B.HQ.mul(p, B.HQ.scale(s, v)), pC),
    B.HQ.mul(B.HQ.scale(s, B.HQ.mul(p, v)), pC),
    B.HQ.scale(s, B.HQ.mul(B.HQ.mul(p, v), pC)),
    P.hMul_congr(
      B.HQ.mul(p, B.HQ.scale(s, v)), B.HQ.scale(s, B.HQ.mul(p, v)),
      pC, pC,
      P.hMul_scale_right(s, p, v), B.HQ.eq_refl(pC)),
    P.hMul_scale_left(s, B.HQ.mul(p, v), pC))

def pureBasisDecomp(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.scale(B.HQ.x(v), B.HQ.i()),
    B.HQ.add(B.HQ.scale(B.HQ.y(v), B.HQ.j()), B.HQ.scale(B.HQ.z(v), B.HQ.k())))

def pureBasisDecomp_eq(+v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.eq(pureBasisDecomp(v), v):
  match v hPure:
    case B.HQ{w, x, y, z} hPure:
      +env = P.h_env1(B.HQ{w, x, y, z})
      +ea = R.HExpr.add(
        R.HExpr.scale(R.QV{1}, R.HExpr.i()),
        R.HExpr.add(R.HExpr.scale(R.QV{2}, R.HExpr.j()), R.HExpr.scale(R.QV{3}, R.HExpr.k())))
      +hsw = {Con{R.EqHyp{R.QC{B.Q.neg_one()}, R.QV{0}, R.QC{B.Q.zero()}, hPure}, Nil{}} : List<&2, R.EqHyp<env>>}
      R.Ring.h_eq(env, ea, P.h_v0(), hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==})

def linear_pure_spin_lift.liftE(
  ~F: B.HQ -> B.HQ,
  ~hScaleF: @s: B.Q -> @v: B.HQ -> B.HQ.eq(F(B.HQ.scale(s, v)), B.HQ.scale(s, F(v))),
  +c: B.Q,
  +s: B.Q,
  +e: B.HQ,
  he: B.HQ.eq(F(e), B.HQ.scale(c, e))
) -> B.HQ.eq(F(B.HQ.scale(s, e)), B.HQ.scale(c, B.HQ.scale(s, e))):
  B.HQ.eq_trans(
    F(B.HQ.scale(s, e)),
    B.HQ.scale(s, F(e)),
    B.HQ.scale(c, B.HQ.scale(s, e)),
    hScaleF(s, e),
    B.HQ.eq_trans(
      B.HQ.scale(s, F(e)),
      B.HQ.scale(s, B.HQ.scale(c, e)),
      B.HQ.scale(c, B.HQ.scale(s, e)),
      P.hScale_congr(s, s, F(e), B.HQ.scale(c, e), B.Q.eq_refl(s), he),
      B.HQ.eq_trans(
        B.HQ.scale(s, B.HQ.scale(c, e)),
        B.HQ.scale(B.Q.mul(s, c), e),
        B.HQ.scale(c, B.HQ.scale(s, e)),
        P.hScale_scale(s, c, e),
        B.HQ.eq_trans(
          B.HQ.scale(B.Q.mul(s, c), e),
          B.HQ.scale(B.Q.mul(c, s), e),
          B.HQ.scale(c, B.HQ.scale(s, e)),
          P.hScale_congr(B.Q.mul(s, c), B.Q.mul(c, s), e, e, B.Q.mul_comm(s, c), B.HQ.eq_refl(e)),
          B.HQ.eq_sym(B.HQ.scale(c, B.HQ.scale(s, e)), B.HQ.scale(B.Q.mul(c, s), e), P.hScale_scale(c, s, e))))))

def linear_pure_spin_lift(
  ~F: B.HQ -> B.HQ,
  ~hCongr: @a: B.HQ -> @b: B.HQ -> B.HQ.eq(a, b) -> B.HQ.eq(F(a), F(b)),
  ~hAddF: @a: B.HQ -> @b: B.HQ -> B.HQ.eq(F(B.HQ.add(a, b)), B.HQ.add(F(a), F(b))),
  ~hScaleF: @s: B.Q -> @v: B.HQ -> B.HQ.eq(F(B.HQ.scale(s, v)), B.HQ.scale(s, F(v))),
  +c: B.Q,
  hI_eq: B.HQ.eq(F(B.HQ.i()), B.HQ.scale(c, B.HQ.i())),
  hJ_eq: B.HQ.eq(F(B.HQ.j()), B.HQ.scale(c, B.HQ.j())),
  hK_eq: B.HQ.eq(F(B.HQ.k()), B.HQ.scale(c, B.HQ.k())),
  +v: B.HQ,
  hPure: B.HQ.is_pure(v)
) -> B.HQ.eq(F(v), B.HQ.scale(c, v)):
  +tx = B.HQ.scale(B.HQ.x(v), B.HQ.i())
  +ty = B.HQ.scale(B.HQ.y(v), B.HQ.j())
  +tz = B.HQ.scale(B.HQ.z(v), B.HQ.k())
  +tyz = B.HQ.add(ty, tz)
  +decomp = B.HQ.add(tx, tyz)
  +hDecomp = pureBasisDecomp_eq(v, hPure)
  hLx = linear_pure_spin_lift.liftE(~F, ~hScaleF, c, B.HQ.x(v), B.HQ.i(), hI_eq)
  hLy = linear_pure_spin_lift.liftE(~F, ~hScaleF, c, B.HQ.y(v), B.HQ.j(), hJ_eq)
  hLz = linear_pure_spin_lift.liftE(~F, ~hScaleF, c, B.HQ.z(v), B.HQ.k(), hK_eq)
  hFyz = B.HQ.eq_trans(
    F(tyz),
    B.HQ.add(F(ty), F(tz)),
    B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz)),
    hAddF(ty, tz),
    P.hAdd_congr(F(ty), B.HQ.scale(c, ty), F(tz), B.HQ.scale(c, tz), hLy, hLz))
  hD1 = B.HQ.eq_trans(
    F(decomp),
    B.HQ.add(F(tx), F(tyz)),
    B.HQ.scale(c, decomp),
    hAddF(tx, tyz),
    B.HQ.eq_trans(
      B.HQ.add(F(tx), F(tyz)),
      B.HQ.add(B.HQ.scale(c, tx), B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz))),
      B.HQ.scale(c, decomp),
      P.hAdd_congr(F(tx), B.HQ.scale(c, tx), F(tyz), B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz)), hLx, hFyz),
      B.HQ.eq_trans(
        B.HQ.add(B.HQ.scale(c, tx), B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz))),
        B.HQ.add(B.HQ.scale(c, tx), B.HQ.scale(c, tyz)),
        B.HQ.scale(c, decomp),
        P.hAdd_congr(
          B.HQ.scale(c, tx), B.HQ.scale(c, tx),
          B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz)), B.HQ.scale(c, tyz),
          B.HQ.eq_refl(B.HQ.scale(c, tx)),
          B.HQ.eq_sym(B.HQ.scale(c, tyz), B.HQ.add(B.HQ.scale(c, ty), B.HQ.scale(c, tz)), P.hScale_add(c, ty, tz))),
        B.HQ.eq_sym(B.HQ.scale(c, decomp), B.HQ.add(B.HQ.scale(c, tx), B.HQ.scale(c, tyz)), P.hScale_add(c, tx, tyz)))))
  B.HQ.eq_trans(
    F(v),
    F(decomp),
    B.HQ.scale(c, v),
    hCongr(v, decomp, B.HQ.eq_sym(decomp, v, hDecomp)),
    B.HQ.eq_trans(
      F(decomp),
      B.HQ.scale(c, decomp),
      B.HQ.scale(c, v),
      hD1,
      P.hScale_congr(c, c, decomp, v, B.Q.eq_refl(c), hDecomp)))

# Exact `p = 3` Tetrahedral Hurwitz-Prime Hecke Channel (`T3(v) = (-1/3) • v`)

def hecke3Sum(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(conjBy(P.alpha1(), v), conjBy(P.alpha2(), v)),
    B.HQ.add(conjBy(P.alpha3(), v), conjBy(P.alpha4(), v)))

def hecke3(+v: B.HQ) -> B.HQ:
  B.HQ.scale(qTwelfth(), hecke3Sum(v))

def hecke3Sum_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke3Sum(a), hecke3Sum(b)):
  P.hAdd_congr(
    B.HQ.add(conjBy(P.alpha1(), a), conjBy(P.alpha2(), a)),
    B.HQ.add(conjBy(P.alpha1(), b), conjBy(P.alpha2(), b)),
    B.HQ.add(conjBy(P.alpha3(), a), conjBy(P.alpha4(), a)),
    B.HQ.add(conjBy(P.alpha3(), b), conjBy(P.alpha4(), b)),
    P.hAdd_congr(
      conjBy(P.alpha1(), a), conjBy(P.alpha1(), b),
      conjBy(P.alpha2(), a), conjBy(P.alpha2(), b),
      conjBy_congr(P.alpha1(), a, b, h), conjBy_congr(P.alpha2(), a, b, h)),
    P.hAdd_congr(
      conjBy(P.alpha3(), a), conjBy(P.alpha3(), b),
      conjBy(P.alpha4(), a), conjBy(P.alpha4(), b),
      conjBy_congr(P.alpha3(), a, b, h), conjBy_congr(P.alpha4(), a, b, h)))

def hecke3Sum_add(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(hecke3Sum(B.HQ.add(a, b)), B.HQ.add(hecke3Sum(a), hecke3Sum(b))):
  +c1a = conjBy(P.alpha1(), a)
  +c1b = conjBy(P.alpha1(), b)
  +c2a = conjBy(P.alpha2(), a)
  +c2b = conjBy(P.alpha2(), b)
  +c3a = conjBy(P.alpha3(), a)
  +c3b = conjBy(P.alpha3(), b)
  +c4a = conjBy(P.alpha4(), a)
  +c4b = conjBy(P.alpha4(), b)
  p12 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.alpha1(), B.HQ.add(a, b)), conjBy(P.alpha2(), B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(c1a, c1b), B.HQ.add(c2a, c2b)),
    B.HQ.add(B.HQ.add(c1a, c2a), B.HQ.add(c1b, c2b)),
    P.hAdd_congr(
      conjBy(P.alpha1(), B.HQ.add(a, b)), B.HQ.add(c1a, c1b),
      conjBy(P.alpha2(), B.HQ.add(a, b)), B.HQ.add(c2a, c2b),
      conjBy_add(P.alpha1(), a, b), conjBy_add(P.alpha2(), a, b)),
    P.hAdd4(c1a, c1b, c2a, c2b))
  p34 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.alpha3(), B.HQ.add(a, b)), conjBy(P.alpha4(), B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(c3a, c3b), B.HQ.add(c4a, c4b)),
    B.HQ.add(B.HQ.add(c3a, c4a), B.HQ.add(c3b, c4b)),
    P.hAdd_congr(
      conjBy(P.alpha3(), B.HQ.add(a, b)), B.HQ.add(c3a, c3b),
      conjBy(P.alpha4(), B.HQ.add(a, b)), B.HQ.add(c4a, c4b),
      conjBy_add(P.alpha3(), a, b), conjBy_add(P.alpha4(), a, b)),
    P.hAdd4(c3a, c3b, c4a, c4b))
  B.HQ.eq_trans(
    hecke3Sum(B.HQ.add(a, b)),
    B.HQ.add(B.HQ.add(B.HQ.add(c1a, c2a), B.HQ.add(c1b, c2b)), B.HQ.add(B.HQ.add(c3a, c4a), B.HQ.add(c3b, c4b))),
    B.HQ.add(hecke3Sum(a), hecke3Sum(b)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.alpha1(), B.HQ.add(a, b)), conjBy(P.alpha2(), B.HQ.add(a, b))),
      B.HQ.add(B.HQ.add(c1a, c2a), B.HQ.add(c1b, c2b)),
      B.HQ.add(conjBy(P.alpha3(), B.HQ.add(a, b)), conjBy(P.alpha4(), B.HQ.add(a, b))),
      B.HQ.add(B.HQ.add(c3a, c4a), B.HQ.add(c3b, c4b)),
      p12, p34),
    P.hAdd4(B.HQ.add(c1a, c2a), B.HQ.add(c1b, c2b), B.HQ.add(c3a, c4a), B.HQ.add(c3b, c4b)))

def hecke3Sum_scale(+s: B.Q, +v: B.HQ) -> B.HQ.eq(hecke3Sum(B.HQ.scale(s, v)), B.HQ.scale(s, hecke3Sum(v))):
  +c1 = conjBy(P.alpha1(), v)
  +c2 = conjBy(P.alpha2(), v)
  +c3 = conjBy(P.alpha3(), v)
  +c4 = conjBy(P.alpha4(), v)
  p12 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.alpha1(), B.HQ.scale(s, v)), conjBy(P.alpha2(), B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)),
    B.HQ.scale(s, B.HQ.add(c1, c2)),
    P.hAdd_congr(
      conjBy(P.alpha1(), B.HQ.scale(s, v)), B.HQ.scale(s, c1),
      conjBy(P.alpha2(), B.HQ.scale(s, v)), B.HQ.scale(s, c2),
      conjBy_scale(P.alpha1(), s, v), conjBy_scale(P.alpha2(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)), P.hScale_add(s, c1, c2)))
  p34 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.alpha3(), B.HQ.scale(s, v)), conjBy(P.alpha4(), B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)),
    B.HQ.scale(s, B.HQ.add(c3, c4)),
    P.hAdd_congr(
      conjBy(P.alpha3(), B.HQ.scale(s, v)), B.HQ.scale(s, c3),
      conjBy(P.alpha4(), B.HQ.scale(s, v)), B.HQ.scale(s, c4),
      conjBy_scale(P.alpha3(), s, v), conjBy_scale(P.alpha4(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c3, c4)), B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)), P.hScale_add(s, c3, c4)))
  B.HQ.eq_trans(
    hecke3Sum(B.HQ.scale(s, v)),
    B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
    B.HQ.scale(s, hecke3Sum(v)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.alpha1(), B.HQ.scale(s, v)), conjBy(P.alpha2(), B.HQ.scale(s, v))),
      B.HQ.scale(s, B.HQ.add(c1, c2)),
      B.HQ.add(conjBy(P.alpha3(), B.HQ.scale(s, v)), conjBy(P.alpha4(), B.HQ.scale(s, v))),
      B.HQ.scale(s, B.HQ.add(c3, c4)),
      p12, p34),
    B.HQ.eq_sym(
      B.HQ.scale(s, hecke3Sum(v)),
      B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
      P.hScale_add(s, B.HQ.add(c1, c2), B.HQ.add(c3, c4))))

def hecke3Sum_one() -> B.HQ.eq(hecke3Sum(B.HQ.one()), B.HQ.scale(B.Q.of_pos(B.Pos.twelve()), B.HQ.one())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke3Sum_I() -> B.HQ.eq(hecke3Sum(B.HQ.i()), B.HQ.scale(B.Q.neg_four(), B.HQ.i())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke3Sum_J() -> B.HQ.eq(hecke3Sum(B.HQ.j()), B.HQ.scale(B.Q.neg_four(), B.HQ.j())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke3Sum_K() -> B.HQ.eq(hecke3Sum(B.HQ.k()), B.HQ.scale(B.Q.neg_four(), B.HQ.k())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke3_preserves_scalar() -> B.HQ.eq(hecke3(B.HQ.one()), B.HQ.one()):
  B.HQ.eq_trans(
    B.HQ.scale(qTwelfth(), hecke3Sum(B.HQ.one())),
    B.HQ.scale(qTwelfth(), B.HQ.scale(B.Q.of_pos(B.Pos.twelve()), B.HQ.one())),
    B.HQ.one(),
    P.hScale_congr(
      qTwelfth(), qTwelfth(),
      hecke3Sum(B.HQ.one()), B.HQ.scale(B.Q.of_pos(B.Pos.twelve()), B.HQ.one()),
      B.Q.eq_refl(qTwelfth()), hecke3Sum_one()),
    B.HQ.eq_trans(
      B.HQ.scale(qTwelfth(), B.HQ.scale(B.Q.of_pos(B.Pos.twelve()), B.HQ.one())),
      B.HQ.scale(B.Q.mul(qTwelfth(), B.Q.of_pos(B.Pos.twelve())), B.HQ.one()),
      B.HQ.one(),
      P.hScale_scale(qTwelfth(), B.Q.of_pos(B.Pos.twelve()), B.HQ.one()),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(qTwelfth(), B.Q.of_pos(B.Pos.twelve())), B.HQ.one()),
        B.HQ.scale(B.Q.one(), B.HQ.one()),
        B.HQ.one(),
        P.hScale_congr(
          B.Q.mul(qTwelfth(), B.Q.of_pos(B.Pos.twelve())), B.Q.one(),
          B.HQ.one(), B.HQ.one(),
          qMul_twelfth_twelve(), B.HQ.eq_refl(B.HQ.one())),
        P.hScale_one_id(B.HQ.one()))))

def hecke3_contracts_pure_spin(+v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.eq(hecke3(v), B.HQ.scale(qNegThird(), v)):
  hS = linear_pure_spin_lift(
    ~(q => hecke3Sum(q)),
    ~(a => b => h => hecke3Sum_congr(a, b, h)),
    ~(a => b => hecke3Sum_add(a, b)),
    ~(s => q => hecke3Sum_scale(s, q)),
    B.Q.neg_four(),
    hecke3Sum_I(), hecke3Sum_J(), hecke3Sum_K(),
    v, hPure)
  B.HQ.eq_trans(
    B.HQ.scale(qTwelfth(), hecke3Sum(v)),
    B.HQ.scale(qTwelfth(), B.HQ.scale(B.Q.neg_four(), v)),
    B.HQ.scale(qNegThird(), v),
    P.hScale_congr(qTwelfth(), qTwelfth(), hecke3Sum(v), B.HQ.scale(B.Q.neg_four(), v), B.Q.eq_refl(qTwelfth()), hS),
    B.HQ.eq_trans(
      B.HQ.scale(qTwelfth(), B.HQ.scale(B.Q.neg_four(), v)),
      B.HQ.scale(B.Q.mul(qTwelfth(), B.Q.neg_four()), v),
      B.HQ.scale(qNegThird(), v),
      P.hScale_scale(qTwelfth(), B.Q.neg_four(), v),
      P.hScale_congr(B.Q.mul(qTwelfth(), B.Q.neg_four()), qNegThird(), v, v, qMul_twelfth_negFour(), B.HQ.eq_refl(v))))

# Exact `p = 5` Octahedral LPS Hurwitz-Prime Hecke Channel (`T5(v) = (-1/15) • v`)

def hecke5Sum(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(conjBy(P.beta1(), v), conjBy(P.beta2(), v)),
    B.HQ.add(
      B.HQ.add(conjBy(P.beta3(), v), conjBy(P.beta4(), v)),
      B.HQ.add(conjBy(P.beta5(), v), conjBy(P.beta6(), v))))

def hecke5(+v: B.HQ) -> B.HQ:
  B.HQ.scale(qThirtieth(), hecke5Sum(v))

def hecke5Sum_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke5Sum(a), hecke5Sum(b)):
  P.hAdd_congr(
    B.HQ.add(conjBy(P.beta1(), a), conjBy(P.beta2(), a)),
    B.HQ.add(conjBy(P.beta1(), b), conjBy(P.beta2(), b)),
    B.HQ.add(B.HQ.add(conjBy(P.beta3(), a), conjBy(P.beta4(), a)), B.HQ.add(conjBy(P.beta5(), a), conjBy(P.beta6(), a))),
    B.HQ.add(B.HQ.add(conjBy(P.beta3(), b), conjBy(P.beta4(), b)), B.HQ.add(conjBy(P.beta5(), b), conjBy(P.beta6(), b))),
    P.hAdd_congr(
      conjBy(P.beta1(), a), conjBy(P.beta1(), b),
      conjBy(P.beta2(), a), conjBy(P.beta2(), b),
      conjBy_congr(P.beta1(), a, b, h), conjBy_congr(P.beta2(), a, b, h)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.beta3(), a), conjBy(P.beta4(), a)),
      B.HQ.add(conjBy(P.beta3(), b), conjBy(P.beta4(), b)),
      B.HQ.add(conjBy(P.beta5(), a), conjBy(P.beta6(), a)),
      B.HQ.add(conjBy(P.beta5(), b), conjBy(P.beta6(), b)),
      P.hAdd_congr(
        conjBy(P.beta3(), a), conjBy(P.beta3(), b),
        conjBy(P.beta4(), a), conjBy(P.beta4(), b),
        conjBy_congr(P.beta3(), a, b, h), conjBy_congr(P.beta4(), a, b, h)),
      P.hAdd_congr(
        conjBy(P.beta5(), a), conjBy(P.beta5(), b),
        conjBy(P.beta6(), a), conjBy(P.beta6(), b),
        conjBy_congr(P.beta5(), a, b, h), conjBy_congr(P.beta6(), a, b, h))))

def hecke5Sum_add(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(hecke5Sum(B.HQ.add(a, b)), B.HQ.add(hecke5Sum(a), hecke5Sum(b))):
  +c1a = conjBy(P.beta1(), a)
  +c1b = conjBy(P.beta1(), b)
  +c2a = conjBy(P.beta2(), a)
  +c2b = conjBy(P.beta2(), b)
  +c3a = conjBy(P.beta3(), a)
  +c3b = conjBy(P.beta3(), b)
  +c4a = conjBy(P.beta4(), a)
  +c4b = conjBy(P.beta4(), b)
  +c5a = conjBy(P.beta5(), a)
  +c5b = conjBy(P.beta5(), b)
  +c6a = conjBy(P.beta6(), a)
  +c6b = conjBy(P.beta6(), b)
  +s12a = B.HQ.add(c1a, c2a)
  +s12b = B.HQ.add(c1b, c2b)
  +s34a = B.HQ.add(c3a, c4a)
  +s34b = B.HQ.add(c3b, c4b)
  +s56a = B.HQ.add(c5a, c6a)
  +s56b = B.HQ.add(c5b, c6b)
  p12 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta1(), B.HQ.add(a, b)), conjBy(P.beta2(), B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(c1a, c1b), B.HQ.add(c2a, c2b)),
    B.HQ.add(s12a, s12b),
    P.hAdd_congr(
      conjBy(P.beta1(), B.HQ.add(a, b)), B.HQ.add(c1a, c1b),
      conjBy(P.beta2(), B.HQ.add(a, b)), B.HQ.add(c2a, c2b),
      conjBy_add(P.beta1(), a, b), conjBy_add(P.beta2(), a, b)),
    P.hAdd4(c1a, c1b, c2a, c2b))
  p34 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta3(), B.HQ.add(a, b)), conjBy(P.beta4(), B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(c3a, c3b), B.HQ.add(c4a, c4b)),
    B.HQ.add(s34a, s34b),
    P.hAdd_congr(
      conjBy(P.beta3(), B.HQ.add(a, b)), B.HQ.add(c3a, c3b),
      conjBy(P.beta4(), B.HQ.add(a, b)), B.HQ.add(c4a, c4b),
      conjBy_add(P.beta3(), a, b), conjBy_add(P.beta4(), a, b)),
    P.hAdd4(c3a, c3b, c4a, c4b))
  p56 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta5(), B.HQ.add(a, b)), conjBy(P.beta6(), B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(c5a, c5b), B.HQ.add(c6a, c6b)),
    B.HQ.add(s56a, s56b),
    P.hAdd_congr(
      conjBy(P.beta5(), B.HQ.add(a, b)), B.HQ.add(c5a, c5b),
      conjBy(P.beta6(), B.HQ.add(a, b)), B.HQ.add(c6a, c6b),
      conjBy_add(P.beta5(), a, b), conjBy_add(P.beta6(), a, b)),
    P.hAdd4(c5a, c5b, c6a, c6b))
  p3456 = B.HQ.eq_trans(
    B.HQ.add(
      B.HQ.add(conjBy(P.beta3(), B.HQ.add(a, b)), conjBy(P.beta4(), B.HQ.add(a, b))),
      B.HQ.add(conjBy(P.beta5(), B.HQ.add(a, b)), conjBy(P.beta6(), B.HQ.add(a, b)))),
    B.HQ.add(B.HQ.add(s34a, s34b), B.HQ.add(s56a, s56b)),
    B.HQ.add(B.HQ.add(s34a, s56a), B.HQ.add(s34b, s56b)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.beta3(), B.HQ.add(a, b)), conjBy(P.beta4(), B.HQ.add(a, b))), B.HQ.add(s34a, s34b),
      B.HQ.add(conjBy(P.beta5(), B.HQ.add(a, b)), conjBy(P.beta6(), B.HQ.add(a, b))), B.HQ.add(s56a, s56b),
      p34, p56),
    P.hAdd4(s34a, s34b, s56a, s56b))
  B.HQ.eq_trans(
    hecke5Sum(B.HQ.add(a, b)),
    B.HQ.add(B.HQ.add(s12a, s12b), B.HQ.add(B.HQ.add(s34a, s56a), B.HQ.add(s34b, s56b))),
    B.HQ.add(hecke5Sum(a), hecke5Sum(b)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.beta1(), B.HQ.add(a, b)), conjBy(P.beta2(), B.HQ.add(a, b))), B.HQ.add(s12a, s12b),
      B.HQ.add(
        B.HQ.add(conjBy(P.beta3(), B.HQ.add(a, b)), conjBy(P.beta4(), B.HQ.add(a, b))),
        B.HQ.add(conjBy(P.beta5(), B.HQ.add(a, b)), conjBy(P.beta6(), B.HQ.add(a, b)))),
      B.HQ.add(B.HQ.add(s34a, s56a), B.HQ.add(s34b, s56b)),
      p12, p3456),
    P.hAdd4(s12a, s12b, B.HQ.add(s34a, s56a), B.HQ.add(s34b, s56b)))

def hecke5Sum_scale(+s: B.Q, +v: B.HQ) -> B.HQ.eq(hecke5Sum(B.HQ.scale(s, v)), B.HQ.scale(s, hecke5Sum(v))):
  +c1 = conjBy(P.beta1(), v)
  +c2 = conjBy(P.beta2(), v)
  +c3 = conjBy(P.beta3(), v)
  +c4 = conjBy(P.beta4(), v)
  +c5 = conjBy(P.beta5(), v)
  +c6 = conjBy(P.beta6(), v)
  +s12 = B.HQ.add(c1, c2)
  +s34 = B.HQ.add(c3, c4)
  +s56 = B.HQ.add(c5, c6)
  +s3456 = B.HQ.add(s34, s56)
  p12 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta1(), B.HQ.scale(s, v)), conjBy(P.beta2(), B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)),
    B.HQ.scale(s, s12),
    P.hAdd_congr(
      conjBy(P.beta1(), B.HQ.scale(s, v)), B.HQ.scale(s, c1),
      conjBy(P.beta2(), B.HQ.scale(s, v)), B.HQ.scale(s, c2),
      conjBy_scale(P.beta1(), s, v), conjBy_scale(P.beta2(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, s12), B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)), P.hScale_add(s, c1, c2)))
  p34 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta3(), B.HQ.scale(s, v)), conjBy(P.beta4(), B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)),
    B.HQ.scale(s, s34),
    P.hAdd_congr(
      conjBy(P.beta3(), B.HQ.scale(s, v)), B.HQ.scale(s, c3),
      conjBy(P.beta4(), B.HQ.scale(s, v)), B.HQ.scale(s, c4),
      conjBy_scale(P.beta3(), s, v), conjBy_scale(P.beta4(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, s34), B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)), P.hScale_add(s, c3, c4)))
  p56 = B.HQ.eq_trans(
    B.HQ.add(conjBy(P.beta5(), B.HQ.scale(s, v)), conjBy(P.beta6(), B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c5), B.HQ.scale(s, c6)),
    B.HQ.scale(s, s56),
    P.hAdd_congr(
      conjBy(P.beta5(), B.HQ.scale(s, v)), B.HQ.scale(s, c5),
      conjBy(P.beta6(), B.HQ.scale(s, v)), B.HQ.scale(s, c6),
      conjBy_scale(P.beta5(), s, v), conjBy_scale(P.beta6(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, s56), B.HQ.add(B.HQ.scale(s, c5), B.HQ.scale(s, c6)), P.hScale_add(s, c5, c6)))
  p3456 = B.HQ.eq_trans(
    B.HQ.add(
      B.HQ.add(conjBy(P.beta3(), B.HQ.scale(s, v)), conjBy(P.beta4(), B.HQ.scale(s, v))),
      B.HQ.add(conjBy(P.beta5(), B.HQ.scale(s, v)), conjBy(P.beta6(), B.HQ.scale(s, v)))),
    B.HQ.add(B.HQ.scale(s, s34), B.HQ.scale(s, s56)),
    B.HQ.scale(s, s3456),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.beta3(), B.HQ.scale(s, v)), conjBy(P.beta4(), B.HQ.scale(s, v))), B.HQ.scale(s, s34),
      B.HQ.add(conjBy(P.beta5(), B.HQ.scale(s, v)), conjBy(P.beta6(), B.HQ.scale(s, v))), B.HQ.scale(s, s56),
      p34, p56),
    B.HQ.eq_sym(B.HQ.scale(s, s3456), B.HQ.add(B.HQ.scale(s, s34), B.HQ.scale(s, s56)), P.hScale_add(s, s34, s56)))
  B.HQ.eq_trans(
    hecke5Sum(B.HQ.scale(s, v)),
    B.HQ.add(B.HQ.scale(s, s12), B.HQ.scale(s, s3456)),
    B.HQ.scale(s, hecke5Sum(v)),
    P.hAdd_congr(
      B.HQ.add(conjBy(P.beta1(), B.HQ.scale(s, v)), conjBy(P.beta2(), B.HQ.scale(s, v))), B.HQ.scale(s, s12),
      B.HQ.add(
        B.HQ.add(conjBy(P.beta3(), B.HQ.scale(s, v)), conjBy(P.beta4(), B.HQ.scale(s, v))),
        B.HQ.add(conjBy(P.beta5(), B.HQ.scale(s, v)), conjBy(P.beta6(), B.HQ.scale(s, v)))),
      B.HQ.scale(s, s3456),
      p12, p3456),
    B.HQ.eq_sym(B.HQ.scale(s, hecke5Sum(v)), B.HQ.add(B.HQ.scale(s, s12), B.HQ.scale(s, s3456)), P.hScale_add(s, s12, s3456)))

def hecke5Sum_one() -> B.HQ.eq(hecke5Sum(B.HQ.one()), B.HQ.scale(B.Q.of_pos(B.Pos.thirty()), B.HQ.one())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke5Sum_I() -> B.HQ.eq(hecke5Sum(B.HQ.i()), B.HQ.scale(B.Q.neg_two(), B.HQ.i())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke5Sum_J() -> B.HQ.eq(hecke5Sum(B.HQ.j()), B.HQ.scale(B.Q.neg_two(), B.HQ.j())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke5Sum_K() -> B.HQ.eq(hecke5Sum(B.HQ.k()), B.HQ.scale(B.Q.neg_two(), B.HQ.k())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke5_preserves_scalar() -> B.HQ.eq(hecke5(B.HQ.one()), B.HQ.one()):
  B.HQ.eq_trans(
    B.HQ.scale(qThirtieth(), hecke5Sum(B.HQ.one())),
    B.HQ.scale(qThirtieth(), B.HQ.scale(B.Q.of_pos(B.Pos.thirty()), B.HQ.one())),
    B.HQ.one(),
    P.hScale_congr(
      qThirtieth(), qThirtieth(),
      hecke5Sum(B.HQ.one()), B.HQ.scale(B.Q.of_pos(B.Pos.thirty()), B.HQ.one()),
      B.Q.eq_refl(qThirtieth()), hecke5Sum_one()),
    B.HQ.eq_trans(
      B.HQ.scale(qThirtieth(), B.HQ.scale(B.Q.of_pos(B.Pos.thirty()), B.HQ.one())),
      B.HQ.scale(B.Q.mul(qThirtieth(), B.Q.of_pos(B.Pos.thirty())), B.HQ.one()),
      B.HQ.one(),
      P.hScale_scale(qThirtieth(), B.Q.of_pos(B.Pos.thirty()), B.HQ.one()),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(qThirtieth(), B.Q.of_pos(B.Pos.thirty())), B.HQ.one()),
        B.HQ.scale(B.Q.one(), B.HQ.one()),
        B.HQ.one(),
        P.hScale_congr(
          B.Q.mul(qThirtieth(), B.Q.of_pos(B.Pos.thirty())), B.Q.one(),
          B.HQ.one(), B.HQ.one(),
          qMul_thirtieth_thirty(), B.HQ.eq_refl(B.HQ.one())),
        P.hScale_one_id(B.HQ.one()))))

def hecke5_contracts_pure_spin(+v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.eq(hecke5(v), B.HQ.scale(qNegFifteenth(), v)):
  hS = linear_pure_spin_lift(
    ~(q => hecke5Sum(q)),
    ~(a => b => h => hecke5Sum_congr(a, b, h)),
    ~(a => b => hecke5Sum_add(a, b)),
    ~(s => q => hecke5Sum_scale(s, q)),
    B.Q.neg_two(),
    hecke5Sum_I(), hecke5Sum_J(), hecke5Sum_K(),
    v, hPure)
  B.HQ.eq_trans(
    B.HQ.scale(qThirtieth(), hecke5Sum(v)),
    B.HQ.scale(qThirtieth(), B.HQ.scale(B.Q.neg_two(), v)),
    B.HQ.scale(qNegFifteenth(), v),
    P.hScale_congr(qThirtieth(), qThirtieth(), hecke5Sum(v), B.HQ.scale(B.Q.neg_two(), v), B.Q.eq_refl(qThirtieth()), hS),
    B.HQ.eq_trans(
      B.HQ.scale(qThirtieth(), B.HQ.scale(B.Q.neg_two(), v)),
      B.HQ.scale(B.Q.mul(qThirtieth(), B.Q.neg_two()), v),
      B.HQ.scale(qNegFifteenth(), v),
      P.hScale_scale(qThirtieth(), B.Q.neg_two(), v),
      P.hScale_congr(B.Q.mul(qThirtieth(), B.Q.neg_two()), qNegFifteenth(), v, v, qMul_thirtieth_negTwo(), B.HQ.eq_refl(v))))

def hIsPure_of_eq_scale(+q: B.HQ, +s: B.Q, +v: B.HQ, hEq: B.HQ.eq(q, B.HQ.scale(s, v)), hPure: B.HQ.is_pure(v)) -> B.HQ.is_pure(q):
  match v hEq hPure:
    case B.HQ{vw, vx, vy, vz} hEq hPure:
      B.Q.eq_trans(
        B.HQ.w(q),
        B.Q.mul(s, vw),
        B.Q.zero(),
        B.HQ.eq_w(q, B.HQ.scale(s, B.HQ{vw, vx, vy, vz}), hEq),
        B.Q.eq_trans(
          B.Q.mul(s, vw),
          B.Q.mul(s, B.Q.zero()),
          B.Q.zero(),
          B.Q.mul_congr_r(s, vw, B.Q.zero(), hPure),
          B.Q.mul_zero_r(s)))

# Hecke Commutativity from Non-Commuting Hurwitz Primes: `T3(T5(v)) = T5(T3(v)) = (1/45) • v`.
def hecke3_hecke5_commute(+v: B.HQ, +hPure: B.HQ.is_pure(v)) -> B.PAnd<&2, &2, B.HQ.eq(hecke3(hecke5(v)), B.HQ.scale(qFortyFifth(), v)), B.HQ.eq(hecke5(hecke3(v)), B.HQ.scale(qFortyFifth(), v))>:
  +h5 = hecke5_contracts_pure_spin(v, hPure)
  +h3 = hecke3_contracts_pure_spin(v, hPure)
  h5Pure = hIsPure_of_eq_scale(hecke5(v), qNegFifteenth(), v, h5, hPure)
  h3Pure = hIsPure_of_eq_scale(hecke3(v), qNegThird(), v, h3, hPure)
  h35 = B.HQ.eq_trans(
    hecke3(hecke5(v)),
    B.HQ.scale(qNegThird(), hecke5(v)),
    B.HQ.scale(qFortyFifth(), v),
    hecke3_contracts_pure_spin(hecke5(v), h5Pure),
    B.HQ.eq_trans(
      B.HQ.scale(qNegThird(), hecke5(v)),
      B.HQ.scale(qNegThird(), B.HQ.scale(qNegFifteenth(), v)),
      B.HQ.scale(qFortyFifth(), v),
      P.hScale_congr(qNegThird(), qNegThird(), hecke5(v), B.HQ.scale(qNegFifteenth(), v), B.Q.eq_refl(qNegThird()), h5),
      B.HQ.eq_trans(
        B.HQ.scale(qNegThird(), B.HQ.scale(qNegFifteenth(), v)),
        B.HQ.scale(B.Q.mul(qNegThird(), qNegFifteenth()), v),
        B.HQ.scale(qFortyFifth(), v),
        P.hScale_scale(qNegThird(), qNegFifteenth(), v),
        P.hScale_congr(B.Q.mul(qNegThird(), qNegFifteenth()), qFortyFifth(), v, v, qMul_negThird_negFifteenth(), B.HQ.eq_refl(v)))))
  h53 = B.HQ.eq_trans(
    hecke5(hecke3(v)),
    B.HQ.scale(qNegFifteenth(), hecke3(v)),
    B.HQ.scale(qFortyFifth(), v),
    hecke5_contracts_pure_spin(hecke3(v), h3Pure),
    B.HQ.eq_trans(
      B.HQ.scale(qNegFifteenth(), hecke3(v)),
      B.HQ.scale(qNegFifteenth(), B.HQ.scale(qNegThird(), v)),
      B.HQ.scale(qFortyFifth(), v),
      P.hScale_congr(qNegFifteenth(), qNegFifteenth(), hecke3(v), B.HQ.scale(qNegThird(), v), B.Q.eq_refl(qNegFifteenth()), h3),
      B.HQ.eq_trans(
        B.HQ.scale(qNegFifteenth(), B.HQ.scale(qNegThird(), v)),
        B.HQ.scale(B.Q.mul(qNegFifteenth(), qNegThird()), v),
        B.HQ.scale(qFortyFifth(), v),
        P.hScale_scale(qNegFifteenth(), qNegThird(), v),
        P.hScale_congr(
          B.Q.mul(qNegFifteenth(), qNegThird()), qFortyFifth(), v, v,
          B.Q.eq_trans(
            B.Q.mul(qNegFifteenth(), qNegThird()),
            B.Q.mul(qNegThird(), qNegFifteenth()),
            qFortyFifth(),
            B.Q.mul_comm(qNegFifteenth(), qNegThird()),
            qMul_negThird_negFifteenth()),
          B.HQ.eq_refl(v)))))
  B.AndIntro{h35, h53}
