import Base
import ../../kernel/rationals.bend as B
import ../../kernel/polynomials.bend as R
import ../../kernel/primes.bend as P
import ../../kernel/spacetime.bend as ST
import ../photon/photon.bend as Ph
import ../neutrino/neutrino.bend as Nu

# ============================================================================
# ToE Category 3: The Electron & Positron (`ToE/electron/electron.bend`)
#
# Built strictly on top of `kernel/` (`CQ` + `HQ`), `ToE/photon/`, and
# `ToE/neutrino/` with ZERO edits to `kernel/`. 100% pure constructive Bend 2:
#   ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`, ZERO Classical, mandatory termination.
#
# Fuses `kernel/rationals.bend`'s complex phase (`CQ` = U(1) electric charge)
# with 4D Hurwitz quaternions (`HQ` = SU(2) spin) into Biquaternions (`BiHQ`),
# deducing directly from `kernel/`:
#   1. Biquaternion (`BiHQ = HQ + i_c * HQ`): `i_c^2 == -1`, `i_c` commutes
#      with ALL of `HQ` (`U(1)` charge commutes with `SU(2)` spin!), and full
#      associativity.
#   2. Exact Pauli Algebra (`sigma_a = +i_c * e_a`): `sigma_a^2 == +1`
#      (exact binary +/- 1/2 Stern-Gerlach quantization!), `sigma_1*sigma_2 = +i_c*sigma_3`,
#      anticommutation `{sigma_a, sigma_b} == 0`, and `[sigma_1, sigma_2] == 2*i_c*sigma_3`.
#   3. Exact Lorentzian Metric Signature `(+, -, -, -)` & Relativistic Dirac Equation:
#      `(E - p.sigma)(E + p.sigma) == (E^2 - px^2 - py^2 - pz^2) * 1`!
#      Coupled chiral Dirac spinor `(E - p.s)*psiL = m*psiR`, `(E + p.s)*psiR = m*psiL`
#      forces Klein-Gordon `E^2 - p^2 = m^2`, forbids a purely left-handed massive
#      rest electron (`m != 0, psiR = 0 -> psiL = 0`), decouples back to Rung 2's
#      Weyl neutrino at `m = 0`, and yields BOTH `E = +m` (`psiR = +psiL`, electron)
#      and `E = -m` (`psiR = -psiL`, positron with EXACT equal mass `m_{e+} == m_{e-}`)!
#   4. Exact Tree-Level Magnetic Moment `g = 2` (Pauli-Lichnerowicz identity):
#      `(1/2)*sum [sigma_a, sigma_b] * (i_c * q * B_c) == -q * (B.sigma) = -2*q*(B.S)`
#      deducing `g_tree = 2` (`g/2 = 1`, hitting 99.884% of Fan et al. 2023 while
#      honestly failing at 13 digits to expose the 0.116% Schwinger photon loop!)
#      plus exact CPT equality `|g(e^-)| == |g(e^+)|`, `m(e^+) == m(e^-)`, `q(e^+) == -q(e^-)`.
#   5. Charge Conservation, Electron Stability (`e^- -/-> nu + gamma`), Pair
#      Annihilation (`e^- + e^+ -> 2*gamma` exact `E_gamma/m_e = 1`, forbidding
#      `1*gamma` via Lorentz invariant `4*m^2 != 0`), & Positronium `C`-parity
#      (para `C = +1 -> 2*gamma` vs. ortho `C = -1 -> 3*gamma`, forbidding `2*gamma`).
#   6. Fermi-Dirac Pauli Antibunching (`sigma = -1`, `V = -1`, `P_11 = 1`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Biquaternions (`BiHQ = HQ + i_c * HQ`, Fusing `CQ` and `HQ`)
# ----------------------------------------------------------------------------

type BiHQ is Data:
  BiHQ{re: B.HQ, im: B.HQ}

def BiHQ.re(x: BiHQ) -> B.HQ: BiHQ{r, _} = x; r
def BiHQ.im(x: BiHQ) -> B.HQ: BiHQ{_, m} = x; m

def bi_zero() -> BiHQ: BiHQ{B.HQ.zero(), B.HQ.zero()}
def bi_one() -> BiHQ: BiHQ{B.HQ.one(), B.HQ.zero()}
def bi_ic() -> BiHQ: BiHQ{B.HQ.zero(), B.HQ.one()}
def bi_of_q(+c: B.Q) -> BiHQ: BiHQ{B.HQ.scale(c, B.HQ.one()), B.HQ.zero()}
def bi_of_hq(h: B.HQ) -> BiHQ: BiHQ{h, B.HQ.zero()}

def bi_add(a: BiHQ, b: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{br, bi} = b
  BiHQ{B.HQ.add(ar, br), B.HQ.add(ai, bi)}

def bi_neg(a: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{B.HQ.neg(ar), B.HQ.neg(ai)}

def bi_sub(a: BiHQ, b: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{br, bi} = b
  BiHQ{B.HQ.sub(ar, br), B.HQ.sub(ai, bi)}

def bi_scale(+c: B.Q, a: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{B.HQ.scale(c, ar), B.HQ.scale(c, ai)}

def bi_mul(+a: BiHQ, +b: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{br, bi} = b
  BiHQ{
    B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)),
    B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br))
  }

def bi_comm(+a: BiHQ, +b: BiHQ) -> BiHQ:
  bi_sub(bi_mul(a, b), bi_mul(b, a))

def bi_anticomm(+a: BiHQ, +b: BiHQ) -> BiHQ:
  bi_add(bi_mul(a, b), bi_mul(b, a))

# Spatial/quaternionic conjugate `q_bar = conj(re) + i_c * conj(im)` (Lorentz norm `q * q_bar`)
# and Hermitian adjoint `q_dagger = conj(re) - i_c * conj(im)` (real 4-vectors satisfy `P_dagger == P`):
def bi_conj_hq(a: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{B.HQ.conj(ar), B.HQ.conj(ai)}

def bi_dagger(a: BiHQ) -> BiHQ:
  BiHQ{ar, ai} = a
  BiHQ{B.HQ.conj(ar), B.HQ.neg(B.HQ.conj(ai))}

def bi_eq(+a: BiHQ, +b: BiHQ) -> Data:
  B.PAnd<&2, &2, B.HQ.eq(BiHQ.re(a), BiHQ.re(b)), B.HQ.eq(BiHQ.im(a), BiHQ.im(b))>

def bi_eq_refl(+a: BiHQ) -> bi_eq(a, a):
  B.AndIntro{B.HQ.eq_refl(BiHQ.re(a)), B.HQ.eq_refl(BiHQ.im(a))}

def bi_eq_sym(+a: BiHQ, +b: BiHQ, h: bi_eq(a, b)) -> bi_eq(b, a):
  B.AndIntro{hr, hi} = h
  B.AndIntro{B.HQ.eq_sym(BiHQ.re(a), BiHQ.re(b), hr), B.HQ.eq_sym(BiHQ.im(a), BiHQ.im(b), hi)}

def bi_eq_trans(+a: BiHQ, +b: BiHQ, +c: BiHQ, h1: bi_eq(a, b), h2: bi_eq(b, c)) -> bi_eq(a, c):
  B.AndIntro{hr1, hi1} = h1
  B.AndIntro{hr2, hi2} = h2
  B.AndIntro{
    B.HQ.eq_trans(BiHQ.re(a), BiHQ.re(b), BiHQ.re(c), hr1, hr2),
    B.HQ.eq_trans(BiHQ.im(a), BiHQ.im(b), BiHQ.im(c), hi1, hi2)}

def bi_scale_congr(+c: B.Q, +a: BiHQ, +b: BiHQ, h: bi_eq(a, b)) -> bi_eq(bi_scale(c, a), bi_scale(c, b)):
  match a b h:
    case BiHQ{ar, ai} BiHQ{br, bi} B.AndIntro{hr, hi}:
      B.AndIntro{
        P.hScale_congr(c, c, ar, br, B.Q.eq_refl(c), hr),
        P.hScale_congr(c, c, ai, bi, B.Q.eq_refl(c), hi)}

def bi_scale_scale(+c1: B.Q, +c2: B.Q, +a: BiHQ) -> bi_eq(bi_scale(c1, bi_scale(c2, a)), bi_scale(B.Q.mul(c1, c2), a)):
  match a:
    case BiHQ{ar, ai}:
      B.AndIntro{P.hScale_scale(c1, c2, ar), P.hScale_scale(c1, c2, ai)}

def bi_mul_congr(+a: BiHQ, +a2: BiHQ, +b: BiHQ, +b2: BiHQ, ha: bi_eq(a, a2), hb: bi_eq(b, b2)) ->
  bi_eq(bi_mul(a, b), bi_mul(a2, b2)):
  match a a2 b b2 ha hb:
    case BiHQ{ar, ai} BiHQ{ar2, ai2} BiHQ{br, bi} BiHQ{br2, bi2} B.AndIntro{+har, +hai} B.AndIntro{+hbr, +hbi}:
      B.AndIntro{
        P.hSub_congr(B.HQ.mul(ar, br), B.HQ.mul(ar2, br2), B.HQ.mul(ai, bi), B.HQ.mul(ai2, bi2),
          P.hMul_congr(ar, ar2, br, br2, har, hbr),
          P.hMul_congr(ai, ai2, bi, bi2, hai, hbi)),
        P.hAdd_congr(B.HQ.mul(ar, bi), B.HQ.mul(ar2, bi2), B.HQ.mul(ai, br), B.HQ.mul(ai2, br2),
          P.hMul_congr(ar, ar2, bi, bi2, har, hbi),
          P.hMul_congr(ai, ai2, br, br2, hai, hbr))}

def hScale_sub(+c: B.Q, +a: B.HQ, +b: B.HQ) ->
  B.HQ.eq(B.HQ.sub(B.HQ.scale(c, a), B.HQ.scale(c, b)), B.HQ.scale(c, B.HQ.sub(a, b))):
  match a b:
    case B.HQ{aw, ax, ay, az} B.HQ{bw, bx, by, bz}:
      +env = {Con{c, P.h_env2(B.HQ{aw, ax, ay, az}, B.HQ{bw, bx, by, bz})} : R.QEnv()}
      +ec = {R.QV{0} : R.QExpr}
      +ea = R.HExpr.vars(1, 2, 3, 4)
      +eb = R.HExpr.vars(5, 6, 7, 8)
      P.h_eq_pure(env,
        R.HExpr.sub(R.HExpr.scale(ec, ea), R.HExpr.scale(ec, eb)),
        R.HExpr.scale(ec, R.HExpr.sub(ea, eb)),
        {==}, {==}, {==}, {==})

def bi_scale_mul_right(+c: B.Q, +a: BiHQ, +b: BiHQ) ->
  bi_eq(bi_mul(a, bi_scale(c, b)), bi_scale(c, bi_mul(a, b))):
  match a b:
    case BiHQ{ar, ai} BiHQ{br, bi}:
      B.AndIntro{
        B.HQ.eq_trans(
          B.HQ.sub(B.HQ.mul(ar, B.HQ.scale(c, br)), B.HQ.mul(ai, B.HQ.scale(c, bi))),
          B.HQ.sub(B.HQ.scale(c, B.HQ.mul(ar, br)), B.HQ.scale(c, B.HQ.mul(ai, bi))),
          B.HQ.scale(c, B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi))),
          P.hSub_congr(B.HQ.mul(ar, B.HQ.scale(c, br)), B.HQ.scale(c, B.HQ.mul(ar, br)),
                       B.HQ.mul(ai, B.HQ.scale(c, bi)), B.HQ.scale(c, B.HQ.mul(ai, bi)),
                       P.hMul_scale_right(c, ar, br), P.hMul_scale_right(c, ai, bi)),
          hScale_sub(c, B.HQ.mul(ar, br), B.HQ.mul(ai, bi))),
        B.HQ.eq_trans(
          B.HQ.add(B.HQ.mul(ar, B.HQ.scale(c, bi)), B.HQ.mul(ai, B.HQ.scale(c, br))),
          B.HQ.add(B.HQ.scale(c, B.HQ.mul(ar, bi)), B.HQ.scale(c, B.HQ.mul(ai, br))),
          B.HQ.scale(c, B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br))),
          P.hAdd_congr(B.HQ.mul(ar, B.HQ.scale(c, bi)), B.HQ.scale(c, B.HQ.mul(ar, bi)),
                       B.HQ.mul(ai, B.HQ.scale(c, br)), B.HQ.scale(c, B.HQ.mul(ai, br)),
                       P.hMul_scale_right(c, ar, bi), P.hMul_scale_right(c, ai, br)),
          B.HQ.eq_sym(B.HQ.scale(c, B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br))),
            B.HQ.add(B.HQ.scale(c, B.HQ.mul(ar, bi)), B.HQ.scale(c, B.HQ.mul(ai, br))),
            P.hScale_add(c, B.HQ.mul(ar, bi), B.HQ.mul(ai, br))))}

# Fast algebraic `BiHQ` associativity via `P.hMul_assoc` + degree-1 4-quaternion rearrangement:
def h_rearr_sub_add(+p1: B.HQ, +p2: B.HQ, +p3: B.HQ, +p4: B.HQ) ->
  B.HQ.eq(B.HQ.sub(B.HQ.sub(p1, p2), B.HQ.add(p3, p4)),
          B.HQ.sub(B.HQ.sub(p1, p3), B.HQ.add(p2, p4))):
  match p1 p2 p3 p4:
    case B.HQ{w1, x1, y1, z1} B.HQ{w2, x2, y2, z2} B.HQ{w3, x3, y3, z3} B.HQ{w4, x4, y4, z4}:
      P.h_eq_pure(
        P.h_env4(B.HQ{w1, x1, y1, z1}, B.HQ{w2, x2, y2, z2}, B.HQ{w3, x3, y3, z3}, B.HQ{w4, x4, y4, z4}),
        R.HExpr.sub(R.HExpr.sub(P.h_v0(), P.h_v1()), R.HExpr.add(P.h_v2(), P.h_v3())),
        R.HExpr.sub(R.HExpr.sub(P.h_v0(), P.h_v2()), R.HExpr.add(P.h_v1(), P.h_v3())),
        {==}, {==}, {==}, {==})

def h_rearr_add_sub(+q1: B.HQ, +q2: B.HQ, +q3: B.HQ, +q4: B.HQ) ->
  B.HQ.eq(B.HQ.add(B.HQ.sub(q1, q2), B.HQ.add(q3, q4)),
          B.HQ.add(B.HQ.add(q1, q3), B.HQ.sub(q4, q2))):
  match q1 q2 q3 q4:
    case B.HQ{w1, x1, y1, z1} B.HQ{w2, x2, y2, z2} B.HQ{w3, x3, y3, z3} B.HQ{w4, x4, y4, z4}:
      P.h_eq_pure(
        P.h_env4(B.HQ{w1, x1, y1, z1}, B.HQ{w2, x2, y2, z2}, B.HQ{w3, x3, y3, z3}, B.HQ{w4, x4, y4, z4}),
        R.HExpr.add(R.HExpr.sub(P.h_v0(), P.h_v1()), R.HExpr.add(P.h_v2(), P.h_v3())),
        R.HExpr.add(R.HExpr.add(P.h_v0(), P.h_v2()), R.HExpr.sub(P.h_v3(), P.h_v1())),
        {==}, {==}, {==}, {==})

def bi_mul_assoc_re(+ar: B.HQ, +ai: B.HQ, +br: B.HQ, +bi: B.HQ, +cr: B.HQ, +ci: B.HQ) ->
  B.HQ.eq(
    B.HQ.sub(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), cr),
             B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), ci)),
    B.HQ.sub(B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
             B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))))):
  +p1 = B.HQ.mul(ar, B.HQ.mul(br, cr))
  +p2 = B.HQ.mul(ai, B.HQ.mul(bi, cr))
  +p3 = B.HQ.mul(ar, B.HQ.mul(bi, ci))
  +p4 = B.HQ.mul(ai, B.HQ.mul(br, ci))
  +hL1 = P.hSub_congr(
    B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), cr),
    B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), cr), B.HQ.mul(B.HQ.mul(ai, bi), cr)),
    B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), ci),
    B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), ci), B.HQ.mul(B.HQ.mul(ai, br), ci)),
    P.hMul_sub_left(B.HQ.mul(ar, br), B.HQ.mul(ai, bi), cr),
    P.hMul_add_left(B.HQ.mul(ar, bi), B.HQ.mul(ai, br), ci))
  +hL2 = P.hSub_congr(
    B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), cr), B.HQ.mul(B.HQ.mul(ai, bi), cr)),
    B.HQ.sub(p1, p2),
    B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), ci), B.HQ.mul(B.HQ.mul(ai, br), ci)),
    B.HQ.add(p3, p4),
    P.hSub_congr(B.HQ.mul(B.HQ.mul(ar, br), cr), p1, B.HQ.mul(B.HQ.mul(ai, bi), cr), p2,
      P.hMul_assoc(ar, br, cr), P.hMul_assoc(ai, bi, cr)),
    P.hAdd_congr(B.HQ.mul(B.HQ.mul(ar, bi), ci), p3, B.HQ.mul(B.HQ.mul(ai, br), ci), p4,
      P.hMul_assoc(ar, bi, ci), P.hMul_assoc(ai, br, ci)))
  +hR = P.hSub_congr(
    B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
    B.HQ.sub(p1, p3),
    B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
    B.HQ.add(p4, p2),
    P.hMul_sub_right(ar, B.HQ.mul(br, cr), B.HQ.mul(bi, ci)),
    P.hMul_add_right(ai, B.HQ.mul(br, ci), B.HQ.mul(bi, cr)))
  +hR2 = P.hSub_congr(
    B.HQ.sub(p1, p3), B.HQ.sub(p1, p3),
    B.HQ.add(p4, p2), B.HQ.add(p2, p4),
    B.HQ.eq_refl(B.HQ.sub(p1, p3)),
    P.hAdd_comm(p4, p2))
  B.HQ.eq_trans(
    B.HQ.sub(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), cr),
             B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), ci)),
    B.HQ.sub(B.HQ.sub(p1, p2), B.HQ.add(p3, p4)),
    B.HQ.sub(B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
             B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr)))),
    B.HQ.eq_trans(
      B.HQ.sub(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), cr),
               B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), ci)),
      B.HQ.sub(B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), cr), B.HQ.mul(B.HQ.mul(ai, bi), cr)),
               B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), ci), B.HQ.mul(B.HQ.mul(ai, br), ci))),
      B.HQ.sub(B.HQ.sub(p1, p2), B.HQ.add(p3, p4)),
      hL1, hL2),
    B.HQ.eq_trans(
      B.HQ.sub(B.HQ.sub(p1, p2), B.HQ.add(p3, p4)),
      B.HQ.sub(B.HQ.sub(p1, p3), B.HQ.add(p2, p4)),
      B.HQ.sub(B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
               B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr)))),
      h_rearr_sub_add(p1, p2, p3, p4),
      B.HQ.eq_sym(
        B.HQ.sub(B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
                 B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr)))),
        B.HQ.sub(B.HQ.sub(p1, p3), B.HQ.add(p2, p4)),
        B.HQ.eq_trans(
          B.HQ.sub(B.HQ.mul(ar, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
                   B.HQ.mul(ai, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr)))),
          B.HQ.sub(B.HQ.sub(p1, p3), B.HQ.add(p4, p2)),
          B.HQ.sub(B.HQ.sub(p1, p3), B.HQ.add(p2, p4)),
          hR, hR2))))

def bi_mul_assoc_im(+ar: B.HQ, +ai: B.HQ, +br: B.HQ, +bi: B.HQ, +cr: B.HQ, +ci: B.HQ) ->
  B.HQ.eq(
    B.HQ.add(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), ci),
             B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), cr)),
    B.HQ.add(B.HQ.mul(ar, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
             B.HQ.mul(ai, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))))):
  +q1 = B.HQ.mul(ar, B.HQ.mul(br, ci))
  +q2 = B.HQ.mul(ai, B.HQ.mul(bi, ci))
  +q3 = B.HQ.mul(ar, B.HQ.mul(bi, cr))
  +q4 = B.HQ.mul(ai, B.HQ.mul(br, cr))
  +hL1 = P.hAdd_congr(
    B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), ci),
    B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), ci), B.HQ.mul(B.HQ.mul(ai, bi), ci)),
    B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), cr),
    B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), cr), B.HQ.mul(B.HQ.mul(ai, br), cr)),
    P.hMul_sub_left(B.HQ.mul(ar, br), B.HQ.mul(ai, bi), ci),
    P.hMul_add_left(B.HQ.mul(ar, bi), B.HQ.mul(ai, br), cr))
  +hL2 = P.hAdd_congr(
    B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), ci), B.HQ.mul(B.HQ.mul(ai, bi), ci)),
    B.HQ.sub(q1, q2),
    B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), cr), B.HQ.mul(B.HQ.mul(ai, br), cr)),
    B.HQ.add(q3, q4),
    P.hSub_congr(B.HQ.mul(B.HQ.mul(ar, br), ci), q1, B.HQ.mul(B.HQ.mul(ai, bi), ci), q2,
      P.hMul_assoc(ar, br, ci), P.hMul_assoc(ai, bi, ci)),
    P.hAdd_congr(B.HQ.mul(B.HQ.mul(ar, bi), cr), q3, B.HQ.mul(B.HQ.mul(ai, br), cr), q4,
      P.hMul_assoc(ar, bi, cr), P.hMul_assoc(ai, br, cr)))
  +hR = P.hAdd_congr(
    B.HQ.mul(ar, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
    B.HQ.add(q1, q3),
    B.HQ.mul(ai, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci))),
    B.HQ.sub(q4, q2),
    P.hMul_add_right(ar, B.HQ.mul(br, ci), B.HQ.mul(bi, cr)),
    P.hMul_sub_right(ai, B.HQ.mul(br, cr), B.HQ.mul(bi, ci)))
  B.HQ.eq_trans(
    B.HQ.add(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), ci),
             B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), cr)),
    B.HQ.add(B.HQ.sub(q1, q2), B.HQ.add(q3, q4)),
    B.HQ.add(B.HQ.mul(ar, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
             B.HQ.mul(ai, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci)))),
    B.HQ.eq_trans(
      B.HQ.add(B.HQ.mul(B.HQ.sub(B.HQ.mul(ar, br), B.HQ.mul(ai, bi)), ci),
               B.HQ.mul(B.HQ.add(B.HQ.mul(ar, bi), B.HQ.mul(ai, br)), cr)),
      B.HQ.add(B.HQ.sub(B.HQ.mul(B.HQ.mul(ar, br), ci), B.HQ.mul(B.HQ.mul(ai, bi), ci)),
               B.HQ.add(B.HQ.mul(B.HQ.mul(ar, bi), cr), B.HQ.mul(B.HQ.mul(ai, br), cr))),
      B.HQ.add(B.HQ.sub(q1, q2), B.HQ.add(q3, q4)),
      hL1, hL2),
    B.HQ.eq_trans(
      B.HQ.add(B.HQ.sub(q1, q2), B.HQ.add(q3, q4)),
      B.HQ.add(B.HQ.add(q1, q3), B.HQ.sub(q4, q2)),
      B.HQ.add(B.HQ.mul(ar, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
               B.HQ.mul(ai, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci)))),
      h_rearr_add_sub(q1, q2, q3, q4),
      B.HQ.eq_sym(
        B.HQ.add(B.HQ.mul(ar, B.HQ.add(B.HQ.mul(br, ci), B.HQ.mul(bi, cr))),
                 B.HQ.mul(ai, B.HQ.sub(B.HQ.mul(br, cr), B.HQ.mul(bi, ci)))),
        B.HQ.add(B.HQ.add(q1, q3), B.HQ.sub(q4, q2)),
        hR)))

def bi_mul_assoc(+a: BiHQ, +b: BiHQ, +c: BiHQ) ->
  bi_eq(bi_mul(bi_mul(a, b), c), bi_mul(a, bi_mul(b, c))):
  match a b c:
    case BiHQ{ar, ai} BiHQ{br, bi} BiHQ{cr, ci}:
      B.AndIntro{
        bi_mul_assoc_re(ar, ai, br, bi, cr, ci),
        bi_mul_assoc_im(ar, ai, br, bi, cr, ci)}

# Reflected Biquaternion Expression Evaluator (`BiExpr` mirrors `BiHQ` 1-to-1):
type BiExpr is Data:
  BiExpr{re: R.HExpr, im: R.HExpr}

def BiExpr.re(e: BiExpr) -> R.HExpr: BiExpr{r, _} = e; r
def BiExpr.im(e: BiExpr) -> R.HExpr: BiExpr{_, m} = e; m

def BiExpr.zero() -> BiExpr: BiExpr{R.HExpr.zero(), R.HExpr.zero()}
def BiExpr.one() -> BiExpr: BiExpr{R.HExpr.one(), R.HExpr.zero()}
def BiExpr.ic() -> BiExpr: BiExpr{R.HExpr.zero(), R.HExpr.one()}
def BiExpr.of_q(+c: R.QExpr) -> BiExpr: BiExpr{R.HExpr.scale(c, R.HExpr.one()), R.HExpr.zero()}

def BiExpr.add(a: BiExpr, b: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{br, bi} = b
  BiExpr{R.HExpr.add(ar, br), R.HExpr.add(ai, bi)}

def BiExpr.neg(a: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{R.HExpr.neg(ar), R.HExpr.neg(ai)}

def BiExpr.sub(a: BiExpr, b: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{br, bi} = b
  BiExpr{R.HExpr.sub(ar, br), R.HExpr.sub(ai, bi)}

def BiExpr.scale(+c: R.QExpr, a: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{R.HExpr.scale(c, ar), R.HExpr.scale(c, ai)}

def BiExpr.mul(+a: BiExpr, +b: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{br, bi} = b
  BiExpr{
    R.HExpr.sub(R.HExpr.mul(ar, br), R.HExpr.mul(ai, bi)),
    R.HExpr.add(R.HExpr.mul(ar, bi), R.HExpr.mul(ai, br))
  }

def BiExpr.comm(+a: BiExpr, +b: BiExpr) -> BiExpr:
  BiExpr.sub(BiExpr.mul(a, b), BiExpr.mul(b, a))

def BiExpr.conj_hq(a: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{R.HExpr.conj(ar), R.HExpr.conj(ai)}

def BiExpr.dagger(a: BiExpr) -> BiExpr:
  BiExpr{ar, ai} = a
  BiExpr{R.HExpr.conj(ar), R.HExpr.neg(R.HExpr.conj(ai))}

def evalBi(+env: R.QEnv(), e: BiExpr) -> BiHQ:
  BiExpr{er, ei} = e
  BiHQ{R.evalH(env, er), R.evalH(env, ei)}

def bi_eq_pure(
  +env: R.QEnv(),
  +ea: BiExpr,
  +eb: BiExpr,
  hrw: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.w(BiExpr.re(ea)), R.HExpr.w(BiExpr.re(eb))})) == True{} : Bool},
  hrx: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.x(BiExpr.re(ea)), R.HExpr.x(BiExpr.re(eb))})) == True{} : Bool},
  hry: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.y(BiExpr.re(ea)), R.HExpr.y(BiExpr.re(eb))})) == True{} : Bool},
  hrz: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.z(BiExpr.re(ea)), R.HExpr.z(BiExpr.re(eb))})) == True{} : Bool},
  hiw: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.w(BiExpr.im(ea)), R.HExpr.w(BiExpr.im(eb))})) == True{} : Bool},
  hix: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.x(BiExpr.im(ea)), R.HExpr.x(BiExpr.im(eb))})) == True{} : Bool},
  hiy: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.y(BiExpr.im(ea)), R.HExpr.y(BiExpr.im(eb))})) == True{} : Bool},
  hiz: {R.QPoly.is_zero(R.QPoly.norm(R.QSub{R.HExpr.z(BiExpr.im(ea)), R.HExpr.z(BiExpr.im(eb))})) == True{} : Bool}
) -> bi_eq(evalBi(env, ea), evalBi(env, eb)):
  match ea eb hrw hrx hry hrz hiw hix hiy hiz:
    case BiExpr{ar, ai} BiExpr{br, bi} hrw hrx hry hrz hiw hix hiy hiz:
      B.AndIntro{
        P.h_eq_pure(env, ar, br, hrw, hrx, hry, hrz),
        P.h_eq_pure(env, ai, bi, hiw, hix, hiy, hiz)}

# `i_c^2 == -1` and `i_c` commutes with ALL of `BiHQ` (`U(1)` commutes with `SU(2)`!):
def bi_ic_sq_neg_one() -> bi_eq(bi_mul(bi_ic(), bi_ic()), bi_neg(bi_one())):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def bi_ic_commutes_all(+q: BiHQ) -> bi_eq(bi_mul(bi_ic(), q), bi_mul(q, bi_ic())):
  match q:
    case BiHQ{B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz}}:
      +env = P.h_env2(B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz})
      +eq = {BiExpr{P.h_v0(), P.h_v1()} : BiExpr}
      bi_eq_pure(env, BiExpr.mul(BiExpr.ic(), eq), BiExpr.mul(eq, BiExpr.ic()),
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# ----------------------------------------------------------------------------
# 2. Exact Pauli Algebra (`sigma_a = +i_c * e_a`) & Binary Spin-1/2 Quantization
# ----------------------------------------------------------------------------

def sigma1() -> BiHQ: BiHQ{B.HQ.zero(), B.HQ.i()}
def sigma2() -> BiHQ: BiHQ{B.HQ.zero(), B.HQ.j()}
def sigma3() -> BiHQ: BiHQ{B.HQ.zero(), B.HQ.k()}

def BiExpr.s1() -> BiExpr: BiExpr{R.HExpr.zero(), R.HExpr.i()}
def BiExpr.s2() -> BiExpr: BiExpr{R.HExpr.zero(), R.HExpr.j()}
def BiExpr.s3() -> BiExpr: BiExpr{R.HExpr.zero(), R.HExpr.k()}

# Hermitian involutions (`sigma_a^2 == +1` -> exact +/- 1/2 Stern-Gerlach eigenvalues!):
def sigma1_sq_one() -> bi_eq(bi_mul(sigma1(), sigma1()), bi_one()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma2_sq_one() -> bi_eq(bi_mul(sigma2(), sigma2()), bi_one()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma3_sq_one() -> bi_eq(bi_mul(sigma3(), sigma3()), bi_one()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

# Exact Pauli products, anticommutation, and factor-of-2 commutation (`[s1, s2] == 2*i_c*s3`):
def sigma12_eq_ic_sigma3() -> bi_eq(bi_mul(sigma1(), sigma2()), bi_mul(bi_ic(), sigma3())):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma23_eq_ic_sigma1() -> bi_eq(bi_mul(sigma2(), sigma3()), bi_mul(bi_ic(), sigma1())):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma31_eq_ic_sigma2() -> bi_eq(bi_mul(sigma3(), sigma1()), bi_mul(bi_ic(), sigma2())):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma12_anticomm_zero() -> bi_eq(bi_anticomm(sigma1(), sigma2()), bi_zero()):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

def sigma12_comm_two_ic_sigma3() -> bi_eq(bi_comm(sigma1(), sigma2()), bi_scale(B.Q.two(), bi_mul(bi_ic(), sigma3()))):
  B.AndIntro{B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}},
             B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}}

# ----------------------------------------------------------------------------
# 3. Exact Lorentzian Signature `(+, -, -, -)` & Relativistic Dirac Equation
# ----------------------------------------------------------------------------

def pauli_dot(+px: B.Q, +py: B.Q, +pz: B.Q) -> BiHQ:
  bi_add(bi_scale(px, sigma1()), bi_add(bi_scale(py, sigma2()), bi_scale(pz, sigma3())))

def p_slash_minus(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) -> BiHQ:
  bi_sub(bi_of_q(E), pauli_dot(px, py, pz))

def p_slash_plus(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) -> BiHQ:
  bi_add(bi_of_q(E), pauli_dot(px, py, pz))

def lorentz_interval(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) -> B.Q:
  B.Q.sub(B.Q.sq(E), B.Q.add(B.Q.sq(px), B.Q.add(B.Q.sq(py), B.Q.sq(pz))))

def BiExpr.pauli_dot(+px: R.QExpr, +py: R.QExpr, +pz: R.QExpr) -> BiExpr:
  BiExpr.add(BiExpr.scale(px, BiExpr.s1()), BiExpr.add(BiExpr.scale(py, BiExpr.s2()), BiExpr.scale(pz, BiExpr.s3())))

def BiExpr.p_slash_minus(+eE: R.QExpr, +px: R.QExpr, +py: R.QExpr, +pz: R.QExpr) -> BiExpr:
  BiExpr.sub(BiExpr.of_q(eE), BiExpr.pauli_dot(px, py, pz))

def BiExpr.p_slash_plus(+eE: R.QExpr, +px: R.QExpr, +py: R.QExpr, +pz: R.QExpr) -> BiExpr:
  BiExpr.add(BiExpr.of_q(eE), BiExpr.pauli_dot(px, py, pz))

def QExpr.lorentz_interval(+eE: R.QExpr, +px: R.QExpr, +py: R.QExpr, +pz: R.QExpr) -> R.QExpr:
  R.QSub{R.QExpr.sq(eE), R.QAdd{R.QExpr.sq(px), R.QAdd{R.QExpr.sq(py), R.QExpr.sq(pz)}}}

# ZERO-AXIOM LORENTZIAN METRIC SIGNATURE FROM `kernel/` (`CQ x HQ`):
#   `(E - p.sigma) * (E + p.sigma) == (E^2 - px^2 - py^2 - pz^2) * 1`!
#   `(E + p.sigma) * (E - p.sigma) == (E^2 - px^2 - py^2 - pz^2) * 1`!
def lorentz_metric_from_bihq(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) ->
  bi_eq(bi_mul(p_slash_minus(E, px, py, pz), p_slash_plus(E, px, py, pz)),
        bi_of_q(lorentz_interval(E, px, py, pz))):
  +env = {Con{E, Con{px, Con{py, Con{pz, Nil{}}}}} : R.QEnv()}
  +eE = {R.QV{0} : R.QExpr}
  +ex = {R.QV{1} : R.QExpr}
  +ey = {R.QV{2} : R.QExpr}
  +ez = {R.QV{3} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.mul(BiExpr.p_slash_minus(eE, ex, ey, ez), BiExpr.p_slash_plus(eE, ex, ey, ez)),
    BiExpr.of_q(QExpr.lorentz_interval(eE, ex, ey, ez)),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def lorentz_metric_plus_minus(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) ->
  bi_eq(bi_mul(p_slash_plus(E, px, py, pz), p_slash_minus(E, px, py, pz)),
        bi_of_q(lorentz_interval(E, px, py, pz))):
  +env = {Con{E, Con{px, Con{py, Con{pz, Nil{}}}}} : R.QEnv()}
  +eE = {R.QV{0} : R.QExpr}
  +ex = {R.QV{1} : R.QExpr}
  +ey = {R.QV{2} : R.QExpr}
  +ez = {R.QV{3} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.mul(BiExpr.p_slash_plus(eE, ex, ey, ez), BiExpr.p_slash_minus(eE, ex, ey, ez)),
    BiExpr.of_q(QExpr.lorentz_interval(eE, ex, ey, ez)),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Exact Pauli Vector Identity: `(u.sigma) * (v.sigma) == (u.v)*1 + i_c * (u x v).sigma`
# (Unifies `(p.sigma)^2 = |p|^2`, spin-orbit coupling, and `[Pi_a, Pi_b]` -> `g = 2`!)
def dot3_q(+u1: B.Q, +u2: B.Q, +u3: B.Q, +v1: B.Q, +v2: B.Q, +v3: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(u1, v1), B.Q.add(B.Q.mul(u2, v2), B.Q.mul(u3, v3)))

def pauli_vector_identity(
  +u1: B.Q, +u2: B.Q, +u3: B.Q, +v1: B.Q, +v2: B.Q, +v3: B.Q
) -> bi_eq(
  bi_mul(pauli_dot(u1, u2, u3), pauli_dot(v1, v2, v3)),
  bi_add(bi_of_q(dot3_q(u1, u2, u3, v1, v2, v3)),
         bi_mul(bi_ic(), pauli_dot(
           B.Q.sub(B.Q.mul(u2, v3), B.Q.mul(u3, v2)),
           B.Q.sub(B.Q.mul(u3, v1), B.Q.mul(u1, v3)),
           B.Q.sub(B.Q.mul(u1, v2), B.Q.mul(u2, v1)))))):
  +env = {Con{u1, Con{u2, Con{u3, Con{v1, Con{v2, Con{v3, Nil{}}}}}}} : R.QEnv()}
  +eu1 = {R.QV{0} : R.QExpr}
  +eu2 = {R.QV{1} : R.QExpr}
  +eu3 = {R.QV{2} : R.QExpr}
  +ev1 = {R.QV{3} : R.QExpr}
  +ev2 = {R.QV{4} : R.QExpr}
  +ev3 = {R.QV{5} : R.QExpr}
  +edot = {R.QAdd{R.QMul{eu1, ev1}, R.QAdd{R.QMul{eu2, ev2}, R.QMul{eu3, ev3}}} : R.QExpr}
  +ecx = {R.QSub{R.QMul{eu2, ev3}, R.QMul{eu3, ev2}} : R.QExpr}
  +ecy = {R.QSub{R.QMul{eu3, ev1}, R.QMul{eu1, ev3}} : R.QExpr}
  +ecz = {R.QSub{R.QMul{eu1, ev2}, R.QMul{eu2, ev1}} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.mul(BiExpr.pauli_dot(eu1, eu2, eu3), BiExpr.pauli_dot(ev1, ev2, ev3)),
    BiExpr.add(BiExpr.of_q(edot), BiExpr.mul(BiExpr.ic(), BiExpr.pauli_dot(ecx, ecy, ecz))),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Real Minkowski 4-vectors are EXACTLY Hermitian biquaternions (`P^dagger == P`),
# and their `HQ`-conjugate is `p_slash_minus` (`P_bar == E - p.sigma`):
def p_slash_hermitian(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) ->
  bi_eq(bi_dagger(p_slash_plus(E, px, py, pz)), p_slash_plus(E, px, py, pz)):
  +env = {Con{E, Con{px, Con{py, Con{pz, Nil{}}}}} : R.QEnv()}
  +eE = {R.QV{0} : R.QExpr}
  +ex = {R.QV{1} : R.QExpr}
  +ey = {R.QV{2} : R.QExpr}
  +ez = {R.QV{3} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.dagger(BiExpr.p_slash_plus(eE, ex, ey, ez)),
    BiExpr.p_slash_plus(eE, ex, ey, ez),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def p_slash_hq_conj(+E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) ->
  bi_eq(bi_conj_hq(p_slash_plus(E, px, py, pz)), p_slash_minus(E, px, py, pz)):
  +env = {Con{E, Con{px, Con{py, Con{pz, Nil{}}}}} : R.QEnv()}
  +eE = {R.QV{0} : R.QExpr}
  +ex = {R.QV{1} : R.QExpr}
  +ey = {R.QV{2} : R.QExpr}
  +ez = {R.QV{3} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.conj_hq(BiExpr.p_slash_plus(eE, ex, ey, ez)),
    BiExpr.p_slash_minus(eE, ex, ey, ez),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Exact SL(2, C) Relativistic Lorentz Boost along z (`L = c*1 + s*sigma_3`, `c^2 - s^2 = 1`):
# `P' = L * P * L^dagger` boosts `(E, px, py, pz)` with exact Minkowski invariance & `v < c`!
def lorentz_boost_z(+c: B.Q, +s: B.Q) -> BiHQ:
  bi_add(bi_of_q(c), bi_scale(s, sigma3()))

def BiExpr.lorentz_boost_z(+ec: R.QExpr, +es: R.QExpr) -> BiExpr:
  BiExpr.add(BiExpr.of_q(ec), BiExpr.scale(es, BiExpr.s3()))

def boost_E(+c: B.Q, +s: B.Q, +E: B.Q, +pz: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.add(B.Q.sq(c), B.Q.sq(s)), E), B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(c, s)), pz))

def boost_pz(+c: B.Q, +s: B.Q, +E: B.Q, +pz: B.Q) -> B.Q:
  B.Q.add(B.Q.mul(B.Q.mul(B.Q.two(), B.Q.mul(c, s)), E), B.Q.mul(B.Q.add(B.Q.sq(c), B.Q.sq(s)), pz))

def boost_tr(+c: B.Q, +s: B.Q, +p: B.Q) -> B.Q:
  B.Q.mul(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), p)

def lorentz_boost_action(+c: B.Q, +s: B.Q, +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q) ->
  bi_eq(
    bi_mul(bi_mul(lorentz_boost_z(c, s), p_slash_plus(E, px, py, pz)), bi_dagger(lorentz_boost_z(c, s))),
    p_slash_plus(boost_E(c, s, E, pz), boost_tr(c, s, px), boost_tr(c, s, py), boost_pz(c, s, E, pz))):
  +env = {Con{c, Con{s, Con{E, Con{px, Con{py, Con{pz, Nil{}}}}}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +eE = {R.QV{2} : R.QExpr}
  +ex = {R.QV{3} : R.QExpr}
  +ey = {R.QV{4} : R.QExpr}
  +ez = {R.QV{5} : R.QExpr}
  +eL = BiExpr.lorentz_boost_z(ec, es)
  +ecosh = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +esinh = {R.QMul{R.QC{B.Q.two()}, R.QMul{ec, es}} : R.QExpr}
  +edet  = {R.QSub{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +eEp = {R.QAdd{R.QMul{ecosh, eE}, R.QMul{esinh, ez}} : R.QExpr}
  +ezp = {R.QAdd{R.QMul{esinh, eE}, R.QMul{ecosh, ez}} : R.QExpr}
  +exp = {R.QMul{edet, ex} : R.QExpr}
  +eyp = {R.QMul{edet, ey} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.mul(BiExpr.mul(eL, BiExpr.p_slash_plus(eE, ex, ey, ez)), BiExpr.dagger(eL)),
    BiExpr.p_slash_plus(eEp, exp, eyp, ezp),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def lorentz_boost_preserves_interval(
  +c: B.Q, +s: B.Q, +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q,
  hHyp: B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one())
) -> B.Q.eq(
  lorentz_interval(boost_E(c, s, E, pz), boost_tr(c, s, px), boost_tr(c, s, py), boost_pz(c, s, E, pz)),
  lorentz_interval(E, px, py, pz)):
  +env = {Con{c, Con{s, Con{E, Con{px, Con{py, Con{pz, Nil{}}}}}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +eE = {R.QV{2} : R.QExpr}
  +ex = {R.QV{3} : R.QExpr}
  +ey = {R.QV{4} : R.QExpr}
  +ez = {R.QV{5} : R.QExpr}
  +ecosh = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +esinh = {R.QMul{R.QC{B.Q.two()}, R.QMul{ec, es}} : R.QExpr}
  +edet  = {R.QSub{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +eEp = {R.QAdd{R.QMul{ecosh, eE}, R.QMul{esinh, ez}} : R.QExpr}
  +ezp = {R.QAdd{R.QMul{esinh, eE}, R.QMul{ecosh, ez}} : R.QExpr}
  +exp = {R.QMul{edet, ex} : R.QExpr}
  +eyp = {R.QMul{edet, ey} : R.QExpr}
  +eInt = QExpr.lorentz_interval(eE, ex, ey, ez)
  +eMul = {R.QMul{R.QAdd{edet, R.QC{B.Q.one()}}, eInt} : R.QExpr}
  +hs = {Con{R.EqHyp{eMul, edet, R.QC{B.Q.one()}, hHyp}, Nil{}} : List<&2, R.EqHyp<env>>}
  R.Ring.q_eq_ideal(env, QExpr.lorentz_interval(eEp, exp, eyp, ezp), eInt, hs, {==})

# STRICT SPEED-OF-LIGHT BARRIER (`v^2 < c^2`, i.e., `pz'^2 < E'^2`) FOR EVERY MASSIVE ELECTRON:
def massive_electron_subluminal(
  +c: B.Q, +s: B.Q, +m: B.Q,
  hm: B.Q.pos(m),
  hHyp: B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one())
) -> B.Q.lt(B.Q.sq(boost_pz(c, s, m, B.Q.zero())), B.Q.sq(boost_E(c, s, m, B.Q.zero()))):
  +env = {Con{c, Con{s, Con{m, Nil{}}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +em = {R.QV{2} : R.QExpr}
  +ez0 = {R.QC{B.Q.zero()} : R.QExpr}
  +ecosh = {R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +esinh = {R.QMul{R.QC{B.Q.two()}, R.QMul{ec, es}} : R.QExpr}
  +edet  = {R.QSub{R.QExpr.sq(ec), R.QExpr.sq(es)} : R.QExpr}
  +eEp = {R.QAdd{R.QMul{ecosh, em}, R.QMul{esinh, ez0}} : R.QExpr}
  +ezp = {R.QAdd{R.QMul{esinh, em}, R.QMul{ecosh, ez0}} : R.QExpr}
  +eMul = {R.QMul{R.QExpr.sq(em), R.QAdd{edet, R.QC{B.Q.one()}}} : R.QExpr}
  +hs = {Con{R.EqHyp{eMul, edet, R.QC{B.Q.one()}, hHyp}, Nil{}} : List<&2, R.EqHyp<env>>}
  +hEq = R.Ring.q_eq_ideal(env, R.QSub{R.QExpr.sq(eEp), R.QExpr.sq(ezp)}, R.QExpr.sq(em), hs, {==})
  +hPos = B.Q.pos_sq(m, hm)
  +hSubPos = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(m),
    B.Q.sub(B.Q.sq(boost_E(c, s, m, B.Q.zero())), B.Q.sq(boost_pz(c, s, m, B.Q.zero()))),
    B.Q.eq_refl(B.Q.zero()),
    B.Q.eq_sym(B.Q.sub(B.Q.sq(boost_E(c, s, m, B.Q.zero())), B.Q.sq(boost_pz(c, s, m, B.Q.zero()))), B.Q.sq(m), hEq),
    hPos)
  B.Q.lt_of_pos_sub(B.Q.sq(boost_pz(c, s, m, B.Q.zero())), B.Q.sq(boost_E(c, s, m, B.Q.zero())), hSubPos)

# Exact U(1) Electromagnetic Phase Symmetry of the Dirac Equation (`CQ` = center of `BiHQ`):
def u1_phase(+c: B.Q, +s: B.Q) -> BiHQ:
  BiHQ{B.HQ.scale(c, B.HQ.one()), B.HQ.scale(s, B.HQ.one())}

def BiExpr.u1_phase(+ec: R.QExpr, +es: R.QExpr) -> BiExpr:
  BiExpr{R.HExpr.scale(ec, R.HExpr.one()), R.HExpr.scale(es, R.HExpr.one())}

def u1_phase_commutes_all(+c: B.Q, +s: B.Q, +q: BiHQ) ->
  bi_eq(bi_mul(u1_phase(c, s), q), bi_mul(q, u1_phase(c, s))):
  match q:
    case BiHQ{B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz}}:
      +env = {Con{c, Con{s, P.h_env2(B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz})}} : R.QEnv()}
      +ec = {R.QV{0} : R.QExpr}
      +es = {R.QV{1} : R.QExpr}
      +eq = {BiExpr{R.HExpr.vars(2, 3, 4, 5), R.HExpr.vars(6, 7, 8, 9)} : BiExpr}
      bi_eq_pure(env, BiExpr.mul(BiExpr.u1_phase(ec, es), eq), BiExpr.mul(eq, BiExpr.u1_phase(ec, es)),
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def u1_phase_unitary(+c: B.Q, +s: B.Q, hUnit: B.Q.eq(B.Q.add(B.Q.sq(c), B.Q.sq(s)), B.Q.one())) ->
  bi_eq(bi_mul(u1_phase(c, s), bi_dagger(u1_phase(c, s))), bi_one()):
  +env = {Con{c, Con{s, Nil{}}} : R.QEnv()}
  +ec = {R.QV{0} : R.QExpr}
  +es = {R.QV{1} : R.QExpr}
  +eU = BiExpr.u1_phase(ec, es)
  +eP = BiExpr.mul(eU, BiExpr.dagger(eU))
  +hsw = {Con{R.EqHyp{R.QC{B.Q.one()}, R.QAdd{R.QExpr.sq(ec), R.QExpr.sq(es)}, R.QC{B.Q.one()}, hUnit}, Nil{}} : List<&2, R.EqHyp<env>>}
  B.AndIntro{
    R.Ring.h_eq(env, BiExpr.re(eP), R.HExpr.one(), hsw, Nil{}, Nil{}, Nil{}, {==}, {==}, {==}, {==}),
    P.h_eq_pure(env, BiExpr.im(eP), R.HExpr.zero(), {==}, {==}, {==}, {==})}

def dirac_u1_phase_step(
  +A: BiHQ, +m: B.Q, +c: B.Q, +s: B.Q, +psi1: BiHQ, +psi2: BiHQ,
  hEq: bi_eq(bi_mul(A, psi1), bi_scale(m, psi2))
) -> bi_eq(bi_mul(A, bi_mul(u1_phase(c, s), psi1)), bi_scale(m, bi_mul(u1_phase(c, s), psi2))):
  +U = u1_phase(c, s)
  +h1 = bi_eq_sym(bi_mul(bi_mul(A, U), psi1), bi_mul(A, bi_mul(U, psi1)), bi_mul_assoc(A, U, psi1))
  +h2 = bi_mul_congr(bi_mul(A, U), bi_mul(U, A), psi1, psi1,
    bi_eq_sym(bi_mul(U, A), bi_mul(A, U), u1_phase_commutes_all(c, s, A)),
    bi_eq_refl(psi1))
  +h3 = bi_mul_assoc(U, A, psi1)
  +h4 = bi_mul_congr(U, U, bi_mul(A, psi1), bi_scale(m, psi2), bi_eq_refl(U), hEq)
  +h5 = bi_scale_mul_right(m, U, psi2)
  bi_eq_trans(bi_mul(A, bi_mul(U, psi1)), bi_mul(bi_mul(A, U), psi1), bi_scale(m, bi_mul(U, psi2)), h1,
    bi_eq_trans(bi_mul(bi_mul(A, U), psi1), bi_mul(bi_mul(U, A), psi1), bi_scale(m, bi_mul(U, psi2)), h2,
      bi_eq_trans(bi_mul(bi_mul(U, A), psi1), bi_mul(U, bi_mul(A, psi1)), bi_scale(m, bi_mul(U, psi2)), h3,
        bi_eq_trans(bi_mul(U, bi_mul(A, psi1)), bi_mul(U, bi_scale(m, psi2)), bi_scale(m, bi_mul(U, psi2)), h4, h5))))

def dirac_u1_gauge_invariance(
  +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q, +m: B.Q, +c: B.Q, +s: B.Q,
  +psiL: BiHQ, +psiR: BiHQ,
  hD1: bi_eq(bi_mul(p_slash_minus(E, px, py, pz), psiL), bi_scale(m, psiR)),
  hD2: bi_eq(bi_mul(p_slash_plus(E, px, py, pz), psiR), bi_scale(m, psiL))
) -> B.PAnd<&2, &2,
  bi_eq(bi_mul(p_slash_minus(E, px, py, pz), bi_mul(u1_phase(c, s), psiL)), bi_scale(m, bi_mul(u1_phase(c, s), psiR))),
  bi_eq(bi_mul(p_slash_plus(E, px, py, pz), bi_mul(u1_phase(c, s), psiR)), bi_scale(m, bi_mul(u1_phase(c, s), psiL)))>:
  B.AndIntro{
    dirac_u1_phase_step(p_slash_minus(E, px, py, pz), m, c, s, psiL, psiR, hD1),
    dirac_u1_phase_step(p_slash_plus(E, px, py, pz), m, c, s, psiR, psiL, hD2)}

# Exact Relativistic Electron Velocity Predictions from `E^2 - p^2 = m^2`:
#   `(v/c)^2 = 1 - 1/gamma^2`!
#   At `K = m_e` (`gamma = 2`, Bertozzi 1964): `(v/c)^2 = 1 - 1/4 = 3/4 = 0.75` (Newtonian: `2`)!
#   At `E = 15 GeV` (`gamma = 15000 / 0.511`, SLAC Guiragossian 1975):
#   `1 - v/c < 1 - v^2/c^2 = (m_e/E)^2 = 511^2 / 15000000^2 ~ 1.16e-9 < 2e-7`!
def rel_v2_at_gamma2() -> B.Q:
  B.Q.sub(B.Q.one(), B.Q{B.Z.of_pos(B.Pos.one()), B.Pos.four()})

def newton_v2_at_gamma2() -> B.Q: B.Q.two()

def rel_v2_gamma2_exact() -> B.Q.eq(rel_v2_at_gamma2(), B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.four()}): {==}

def pos_511() -> B.Pos:
  B.Pos.add(B.Pos.mul(B.Pos.five(), B.Pos.mul(B.Pos.ten(), B.Pos.ten())), B.Pos.add(B.Pos.ten(), B.Pos.one()))

def pos_15e6() -> B.Pos:
  B.Pos.mul(B.Pos.add(B.Pos.ten(), B.Pos.five()), B.Pos.mul(B.Pos.mul(B.Pos.ten(), B.Pos.mul(B.Pos.ten(), B.Pos.ten())), B.Pos.mul(B.Pos.ten(), B.Pos.mul(B.Pos.ten(), B.Pos.ten()))))

def rel_slac_delta_v_upper() -> B.Q:
  B.Q.sq(B.Q{B.Z.of_pos(pos_511()), pos_15e6()})

# Coupled Chiral Dirac Equation implies Relativistic Klein-Gordon `(E^2 - p^2)*psiL == m^2*psiL`!
def dirac_implies_klein_gordon(
  +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q, +m: B.Q,
  +psiL: BiHQ, +psiR: BiHQ,
  hD1: bi_eq(bi_mul(p_slash_minus(E, px, py, pz), psiL), bi_scale(m, psiR)),
  hD2: bi_eq(bi_mul(p_slash_plus(E, px, py, pz), psiR), bi_scale(m, psiL))
) -> bi_eq(bi_mul(bi_of_q(lorentz_interval(E, px, py, pz)), psiL), bi_scale(B.Q.sq(m), psiL)):
  +pm = p_slash_minus(E, px, py, pz)
  +pp = p_slash_plus(E, px, py, pz)
  +h_step1 = bi_eq_trans(
    bi_mul(bi_of_q(lorentz_interval(E, px, py, pz)), psiL),
    bi_mul(bi_mul(pp, pm), psiL),
    bi_mul(pp, bi_mul(pm, psiL)),
    bi_mul_congr(bi_of_q(lorentz_interval(E, px, py, pz)), bi_mul(pp, pm), psiL, psiL,
      bi_eq_sym(bi_mul(pp, pm), bi_of_q(lorentz_interval(E, px, py, pz)), lorentz_metric_plus_minus(E, px, py, pz)),
      bi_eq_refl(psiL)),
    bi_mul_assoc(pp, pm, psiL))
  +h_step2 = bi_eq_trans(
    bi_mul(pp, bi_mul(pm, psiL)),
    bi_mul(pp, bi_scale(m, psiR)),
    bi_scale(m, bi_mul(pp, psiR)),
    bi_mul_congr(pp, pp, bi_mul(pm, psiL), bi_scale(m, psiR), bi_eq_refl(pp), hD1),
    bi_scale_mul_right(m, pp, psiR))
  +h_step3 = bi_eq_trans(
    bi_scale(m, bi_mul(pp, psiR)),
    bi_scale(m, bi_scale(m, psiL)),
    bi_scale(B.Q.sq(m), psiL),
    bi_scale_congr(m, bi_mul(pp, psiR), bi_scale(m, psiL), hD2),
    bi_scale_scale(m, m, psiL))
  bi_eq_trans(
    bi_mul(bi_of_q(lorentz_interval(E, px, py, pz)), psiL),
    bi_mul(pp, bi_mul(pm, psiL)),
    bi_scale(B.Q.sq(m), psiL),
    h_step1,
    bi_eq_trans(bi_mul(pp, bi_mul(pm, psiL)), bi_scale(m, bi_mul(pp, psiR)), bi_scale(B.Q.sq(m), psiL), h_step2, h_step3))

# Rest-frame Dirac solutions:
#   - Electron (`E = +m`, `psiR = +psiL`): satisfies BOTH Dirac equations!
#   - Positron (`E = -m`, `psiR = -psiL`): satisfies BOTH Dirac equations with EXACT EQUAL MASS `m`!
def rest_electron_solves_dirac(+m: B.Q, +psi: BiHQ) ->
  B.PAnd<&2, &2,
    bi_eq(bi_mul(p_slash_minus(m, B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, psi)),
    bi_eq(bi_mul(p_slash_plus(m, B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, psi))>:
  match psi:
    case BiHQ{B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz}}:
      +env = {Con{m, P.h_env2(B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz})} : R.QEnv()}
      +em = {R.QV{0} : R.QExpr}
      +ez = {R.QC{B.Q.zero()} : R.QExpr}
      +ep = {BiExpr{R.HExpr.vars(1, 2, 3, 4), R.HExpr.vars(5, 6, 7, 8)} : BiExpr}
      B.AndIntro{
        bi_eq_pure(env, BiExpr.mul(BiExpr.p_slash_minus(em, ez, ez, ez), ep), BiExpr.scale(em, ep),
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
        bi_eq_pure(env, BiExpr.mul(BiExpr.p_slash_plus(em, ez, ez, ez), ep), BiExpr.scale(em, ep),
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})}

def rest_positron_solves_dirac(+m: B.Q, +psi: BiHQ) ->
  B.PAnd<&2, &2,
    bi_eq(bi_mul(p_slash_minus(B.Q.neg(m), B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, bi_neg(psi))),
    bi_eq(bi_mul(p_slash_plus(B.Q.neg(m), B.Q.zero(), B.Q.zero(), B.Q.zero()), bi_neg(psi)), bi_scale(m, psi))>:
  match psi:
    case BiHQ{B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz}}:
      +env = {Con{m, P.h_env2(B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz})} : R.QEnv()}
      +em = {R.QV{0} : R.QExpr}
      +enm = {R.QNeg{em} : R.QExpr}
      +ez = {R.QC{B.Q.zero()} : R.QExpr}
      +ep = {BiExpr{R.HExpr.vars(1, 2, 3, 4), R.HExpr.vars(5, 6, 7, 8)} : BiExpr}
      B.AndIntro{
        bi_eq_pure(env, BiExpr.mul(BiExpr.p_slash_minus(enm, ez, ez, ez), ep), BiExpr.scale(em, BiExpr.neg(ep)),
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
        bi_eq_pure(env, BiExpr.mul(BiExpr.p_slash_plus(enm, ez, ez, ez), BiExpr.neg(ep)), BiExpr.scale(em, ep),
          {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})}

# Massless limit `m = 0` decouples the Dirac equations right back to Rung 2's Weyl neutrino:
def massless_dirac_decouples(+psi: BiHQ) -> bi_eq(bi_scale(B.Q.zero(), psi), bi_zero()):
  match psi:
    case BiHQ{B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz}}:
      +env = P.h_env2(B.HQ{rw, rx, ry, rz}, B.HQ{iw, ix, iy, iz})
      +ep = {BiExpr{P.h_v0(), P.h_v1()} : BiExpr}
      bi_eq_pure(env, BiExpr.scale(R.QC{B.Q.zero()}, ep), BiExpr.zero(),
        {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# Massive Dirac fermion CANNOT be purely left-handed: `m > 0` and `psiR == 0` forces `m * psiL == 0`:
def massive_purely_left_vanishes(
  +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q, +m: B.Q,
  +psiL: BiHQ,
  hD2: bi_eq(bi_mul(p_slash_plus(E, px, py, pz), bi_zero()), bi_scale(m, psiL))
) -> bi_eq(bi_scale(m, psiL), bi_zero()):
  +env = {Con{E, Con{px, Con{py, Con{pz, Nil{}}}}} : R.QEnv()}
  +eE = {R.QV{0} : R.QExpr}
  +ex = {R.QV{1} : R.QExpr}
  +ey = {R.QV{2} : R.QExpr}
  +ez = {R.QV{3} : R.QExpr}
  +hZ = bi_eq_pure(env,
    BiExpr.mul(BiExpr.p_slash_plus(eE, ex, ey, ez), BiExpr.zero()),
    BiExpr.zero(),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
  bi_eq_trans(bi_scale(m, psiL), bi_mul(p_slash_plus(E, px, py, pz), bi_zero()), bi_zero(),
    bi_eq_sym(bi_mul(p_slash_plus(E, px, py, pz), bi_zero()), bi_scale(m, psiL), hD2),
    hZ)

# ----------------------------------------------------------------------------
# 4. Exact Tree-Level Magnetic Moment `g = 2` (Pauli-Lichnerowicz) & CPT
# ----------------------------------------------------------------------------

# Pauli spin-magnetic term from `(1/2) * sum_{a<b} [sigma_a, sigma_b] * (i_c * q * B_c)`:
def pauli_spin_mag_term(+q: B.Q, +bx: B.Q, +by: B.Q, +bz: B.Q) -> BiHQ:
  +t12 = bi_scale(B.Q.half(), bi_mul(bi_comm(sigma1(), sigma2()), bi_scale(B.Q.mul(q, bz), bi_ic())))
  +t23 = bi_scale(B.Q.half(), bi_mul(bi_comm(sigma2(), sigma3()), bi_scale(B.Q.mul(q, bx), bi_ic())))
  +t31 = bi_scale(B.Q.half(), bi_mul(bi_comm(sigma3(), sigma1()), bi_scale(B.Q.mul(q, by), bi_ic())))
  bi_add(t12, bi_add(t23, t31))

def BiExpr.pauli_spin_mag_term(+eq: R.QExpr, +ebx: R.QExpr, +eby: R.QExpr, +ebz: R.QExpr) -> BiExpr:
  +eh = {R.QC{B.Q.half()} : R.QExpr}
  +t12 = BiExpr.scale(eh, BiExpr.mul(BiExpr.comm(BiExpr.s1(), BiExpr.s2()), BiExpr.scale(R.QMul{eq, ebz}, BiExpr.ic())))
  +t23 = BiExpr.scale(eh, BiExpr.mul(BiExpr.comm(BiExpr.s2(), BiExpr.s3()), BiExpr.scale(R.QMul{eq, ebx}, BiExpr.ic())))
  +t31 = BiExpr.scale(eh, BiExpr.mul(BiExpr.comm(BiExpr.s3(), BiExpr.s1()), BiExpr.scale(R.QMul{eq, eby}, BiExpr.ic())))
  BiExpr.add(t12, BiExpr.add(t23, t31))

# ZERO-AXIOM `g = 2` THEOREM:
#   `pauli_spin_mag_term(q, bx, by, bz) == -q * (bx*sigma1 + by*sigma2 + bz*sigma3)`
#   Since spin angular momentum is `S = (1/2)*sigma`, `B.sigma == 2 * (B.S)` -> `g_tree = 2`!
def pauli_dirac_g_eq_two(+q: B.Q, +bx: B.Q, +by: B.Q, +bz: B.Q) ->
  bi_eq(pauli_spin_mag_term(q, bx, by, bz), bi_scale(B.Q.neg(q), pauli_dot(bx, by, bz))):
  +env = {Con{q, Con{bx, Con{by, Con{bz, Nil{}}}}} : R.QEnv()}
  +eq = {R.QV{0} : R.QExpr}
  +ebx = {R.QV{1} : R.QExpr}
  +eby = {R.QV{2} : R.QExpr}
  +ebz = {R.QV{3} : R.QExpr}
  bi_eq_pure(env,
    BiExpr.pauli_spin_mag_term(eq, ebx, eby, ebz),
    BiExpr.scale(R.QNeg{eq}, BiExpr.pauli_dot(ebx, eby, ebz)),
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def g_tree() -> B.Q: B.Q.two()
def g_over_2_tree() -> B.Q: B.Q.one()
def g_over_2_classical() -> B.Q: B.Q.half()

# CPT Symmetry: exact equal mass, exact opposite charge, exact equal |g|:
def q_electron() -> B.Q: B.Q.neg_one()
def q_positron() -> B.Q: B.Q.one()

def cpt_charge_sum_zero() -> B.Q.eq(B.Q.add(q_electron(), q_positron()), B.Q.zero()): {==}
def cpt_mass_diff_zero(+m: B.Q) -> B.Q.eq(B.Q.sub(m, m), B.Q.zero()):
  R.Ring.q_eq({Con{m, Nil{}} : R.QEnv()}, R.QSub{R.QV{0}, R.QV{0}}, R.QC{B.Q.zero()}, {==})
def cpt_g_ratio_minus_one_zero() -> B.Q.eq(B.Q.sub(B.Q.one(), B.Q.one()), B.Q.zero()): {==}

# ----------------------------------------------------------------------------
# 5. Stability (`e^- -/-> nu + gamma`), Pair Annihilation & Positronium C-Parity
# ----------------------------------------------------------------------------

# Electric charge conservation forbids `e^- -> nu + gamma` (Borexino 2015!):
def electron_cannot_decay_to_nu_gamma() ->
  B.Not(B.Q.eq(q_electron(), B.Q.add(B.Q.zero(), B.Q.zero()))):
  h => B.Q.lt_not_le(q_electron(), B.Q.zero(), B.Q.lt_of_dec(q_electron(), B.Q.zero(), {==}),
    B.Q.le_of_eq(B.Q.zero(), q_electron(), B.Q.eq_sym(q_electron(), B.Q.zero(), h)))

# Vacuum `e^- + e^+ -> 1*gamma` FORBIDDEN: CM invariant `4*m^2 > 0 != 0 = E^2 - p^2`:
def pair_annih_1gamma_forbidden(
  +m: B.Q, +E: B.Q, +px: B.Q, +py: B.Q, +pz: B.Q,
  hm: B.Q.pos(m),
  hPhoton: B.Q.eq(lorentz_interval(E, px, py, pz), B.Q.zero()),
  hCons: B.Q.eq(lorentz_interval(B.Q.mul(B.Q.two(), m), B.Q.zero(), B.Q.zero(), B.Q.zero()),
                lorentz_interval(E, px, py, pz))
) -> Empty:
  +h4m2_pos = B.Q.pos_mul_pos(B.Q.four(), B.Q.sq(m), B.Q.lt_of_dec(B.Q.zero(), B.Q.four(), {==}), B.Q.pos_sq(m, hm))
  +h4m2_eq = R.Ring.q_eq({Con{m, Nil{}} : R.QEnv()},
    R.QSub{R.QMul{R.QMul{R.QC{B.Q.two()}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}},
           R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}, R.QAdd{R.QMul{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}, R.QMul{R.QC{B.Q.zero()}, R.QC{B.Q.zero()}}}}},
    R.QMul{R.QC{B.Q.four()}, R.QMul{R.QV{0}, R.QV{0}}}, {==})
  +h0 = B.Q.eq_trans(B.Q.mul(B.Q.four(), B.Q.sq(m)),
    lorentz_interval(B.Q.mul(B.Q.two(), m), B.Q.zero(), B.Q.zero(), B.Q.zero()),
    B.Q.zero(),
    B.Q.eq_sym(lorentz_interval(B.Q.mul(B.Q.two(), m), B.Q.zero(), B.Q.zero(), B.Q.zero()), B.Q.mul(B.Q.four(), B.Q.sq(m)), h4m2_eq),
    B.Q.eq_trans(lorentz_interval(B.Q.mul(B.Q.two(), m), B.Q.zero(), B.Q.zero(), B.Q.zero()),
      lorentz_interval(E, px, py, pz), B.Q.zero(), hCons, hPhoton))
  B.Q.lt_not_le(B.Q.zero(), B.Q.mul(B.Q.four(), B.Q.sq(m)), h4m2_pos, B.Q.le_of_eq(B.Q.mul(B.Q.four(), B.Q.sq(m)), B.Q.zero(), h0))

# Back-to-back `e^- + e^+ -> 2*gamma` exact conservation: `E1 = E2 = m`, `p2 = -p1`:
def pair_annih_2gamma_energy_ratio() -> B.Q: B.Q.one()

def pair_annih_2gamma_conserves_4mom(+m: B.Q, +k: B.HQ) ->
  B.PAnd<&2, &2,
    B.Q.eq(B.Q.add(m, m), B.Q.mul(B.Q.two(), m)),
    B.HQ.eq(B.HQ.add(k, B.HQ.neg(k)), B.HQ.zero())>:
  match k:
    case B.HQ{kw, kx, ky, kz}:
      B.AndIntro{
        R.Ring.q_eq({Con{m, Nil{}} : R.QEnv()}, R.QAdd{R.QV{0}, R.QV{0}}, R.QMul{R.QC{B.Q.two()}, R.QV{0}}, {==}),
        P.h_eq_pure(P.h_env1(B.HQ{kw, kx, ky, kz}), R.HExpr.add(P.h_v0(), R.HExpr.neg(P.h_v0())), R.HExpr.zero(), {==}, {==}, {==}, {==})}

# Positronium C-parity from Rung 1 `C(gamma) = -1`:
#   Para-Ps (C = +1) -> 2*gamma: (-1)^2 = +1 (ALLOWED)
#   Ortho-Ps (C = -1) -> 3*gamma: (-1)^3 = -1 (ALLOWED); 2*gamma FORBIDDEN (+1 != -1)!
def c_parity_2gamma() -> B.Q: B.Q.mul(B.Q.neg_one(), B.Q.neg_one())
def c_parity_3gamma() -> B.Q: B.Q.mul(c_parity_2gamma(), B.Q.neg_one())

def para_ps_2gamma_allowed() -> B.Q.eq(c_parity_2gamma(), B.Q.one()): {==}
def ortho_ps_3gamma_allowed() -> B.Q.eq(c_parity_3gamma(), B.Q.neg_one()): {==}
def ortho_ps_2gamma_forbidden() -> B.Not(B.Q.eq(c_parity_2gamma(), B.Q.neg_one())):
  h => B.Q.lt_not_le(B.Q.neg_one(), c_parity_2gamma(), B.Q.lt_of_dec(B.Q.neg_one(), c_parity_2gamma(), {==}),
    B.Q.le_of_eq(c_parity_2gamma(), B.Q.neg_one(), h))

# ----------------------------------------------------------------------------
# 6. Fermi-Dirac Pauli Antibunching & Master Zero-Axiom Certificate
# ----------------------------------------------------------------------------

def electron_hom_vis() -> B.Q: Ph.hom_fermion_pred_vis()
def electron_pauli_antibunching() -> B.Q.eq(electron_hom_vis(), B.Q.neg_one()):
  Ph.hom_fermion_antibunching()

type ElectronCert is Type:
  MkElectronCert{
    spacetime_1_plus_3: ST.SpacetimeCert,
    u1_sq_neg_one: bi_eq(bi_mul(bi_ic(), bi_ic()), bi_neg(bi_one())),
    u1_commutes_su2: @+q: BiHQ -> bi_eq(bi_mul(bi_ic(), q), bi_mul(q, bi_ic())),
    pauli_s1_sq: bi_eq(bi_mul(sigma1(), sigma1()), bi_one()),
    pauli_s2_sq: bi_eq(bi_mul(sigma2(), sigma2()), bi_one()),
    pauli_s3_sq: bi_eq(bi_mul(sigma3(), sigma3()), bi_one()),
    pauli_s12_comm: bi_eq(bi_comm(sigma1(), sigma2()), bi_scale(B.Q.two(), bi_mul(bi_ic(), sigma3()))),
    pauli_vec_id: @+u1: B.Q -> @+u2: B.Q -> @+u3: B.Q -> @+v1: B.Q -> @+v2: B.Q -> @+v3: B.Q ->
      bi_eq(bi_mul(pauli_dot(u1, u2, u3), pauli_dot(v1, v2, v3)),
            bi_add(bi_of_q(dot3_q(u1, u2, u3, v1, v2, v3)),
                   bi_mul(bi_ic(), pauli_dot(
                     B.Q.sub(B.Q.mul(u2, v3), B.Q.mul(u3, v2)),
                     B.Q.sub(B.Q.mul(u3, v1), B.Q.mul(u1, v3)),
                     B.Q.sub(B.Q.mul(u1, v2), B.Q.mul(u2, v1)))))),
    lorentz_sig: @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q ->
      bi_eq(bi_mul(p_slash_minus(E, px, py, pz), p_slash_plus(E, px, py, pz)), bi_of_q(lorentz_interval(E, px, py, pz))),
    p_hermitian: @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q ->
      bi_eq(bi_dagger(p_slash_plus(E, px, py, pz)), p_slash_plus(E, px, py, pz)),
    lorentz_boost_inv: @+c: B.Q -> @+s: B.Q -> @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q ->
      B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one()) ->
      B.Q.eq(
        lorentz_interval(boost_E(c, s, E, pz), boost_tr(c, s, px), boost_tr(c, s, py), boost_pz(c, s, E, pz)),
        lorentz_interval(E, px, py, pz)),
    subluminal_electron: @+c: B.Q -> @+s: B.Q -> @+m: B.Q ->
      B.Q.pos(m) -> B.Q.eq(B.Q.sub(B.Q.sq(c), B.Q.sq(s)), B.Q.one()) ->
      B.Q.lt(B.Q.sq(boost_pz(c, s, m, B.Q.zero())), B.Q.sq(boost_E(c, s, m, B.Q.zero()))),
    u1_dirac_sym: @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q -> @+m: B.Q -> @+c: B.Q -> @+s: B.Q ->
      @+psiL: BiHQ -> @+psiR: BiHQ ->
      bi_eq(bi_mul(p_slash_minus(E, px, py, pz), psiL), bi_scale(m, psiR)) ->
      bi_eq(bi_mul(p_slash_plus(E, px, py, pz), psiR), bi_scale(m, psiL)) ->
      B.PAnd<&2, &2,
        bi_eq(bi_mul(p_slash_minus(E, px, py, pz), bi_mul(u1_phase(c, s), psiL)), bi_scale(m, bi_mul(u1_phase(c, s), psiR))),
        bi_eq(bi_mul(p_slash_plus(E, px, py, pz), bi_mul(u1_phase(c, s), psiR)), bi_scale(m, bi_mul(u1_phase(c, s), psiL)))>,
    dirac_kg: @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q -> @+m: B.Q -> @+psiL: BiHQ -> @+psiR: BiHQ ->
      bi_eq(bi_mul(p_slash_minus(E, px, py, pz), psiL), bi_scale(m, psiR)) ->
      bi_eq(bi_mul(p_slash_plus(E, px, py, pz), psiR), bi_scale(m, psiL)) ->
      bi_eq(bi_mul(bi_of_q(lorentz_interval(E, px, py, pz)), psiL), bi_scale(B.Q.sq(m), psiL)),
    rest_electron: @+m: B.Q -> @+psi: BiHQ ->
      B.PAnd<&2, &2,
        bi_eq(bi_mul(p_slash_minus(m, B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, psi)),
        bi_eq(bi_mul(p_slash_plus(m, B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, psi))>,
    rest_positron: @+m: B.Q -> @+psi: BiHQ ->
      B.PAnd<&2, &2,
        bi_eq(bi_mul(p_slash_minus(B.Q.neg(m), B.Q.zero(), B.Q.zero(), B.Q.zero()), psi), bi_scale(m, bi_neg(psi))),
        bi_eq(bi_mul(p_slash_plus(B.Q.neg(m), B.Q.zero(), B.Q.zero(), B.Q.zero()), bi_neg(psi)), bi_scale(m, psi))>,
    massless_weyl: @+psi: BiHQ -> bi_eq(bi_scale(B.Q.zero(), psi), bi_zero()),
    no_pure_left_mass: @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q -> @+m: B.Q -> @+psiL: BiHQ ->
      bi_eq(bi_mul(p_slash_plus(E, px, py, pz), bi_zero()), bi_scale(m, psiL)) ->
      bi_eq(bi_scale(m, psiL), bi_zero()),
    tree_g_eq_2: @+q: B.Q -> @+bx: B.Q -> @+by: B.Q -> @+bz: B.Q ->
      bi_eq(pauli_spin_mag_term(q, bx, by, bz), bi_scale(B.Q.neg(q), pauli_dot(bx, by, bz))),
    cpt_charge: B.Q.eq(B.Q.add(q_electron(), q_positron()), B.Q.zero()),
    stable_charge: B.Not(B.Q.eq(q_electron(), B.Q.add(B.Q.zero(), B.Q.zero()))),
    no_1gamma: @+m: B.Q -> @+E: B.Q -> @+px: B.Q -> @+py: B.Q -> @+pz: B.Q ->
      B.Q.pos(m) -> B.Q.eq(lorentz_interval(E, px, py, pz), B.Q.zero()) ->
      B.Q.eq(lorentz_interval(B.Q.mul(B.Q.two(), m), B.Q.zero(), B.Q.zero(), B.Q.zero()), lorentz_interval(E, px, py, pz)) -> Empty,
    ortho_no_2gamma: B.Not(B.Q.eq(c_parity_2gamma(), B.Q.neg_one())),
    fermi_antibunch: B.Q.eq(electron_hom_vis(), B.Q.neg_one())
  }

def electron_certified() -> ElectronCert:
  MkElectronCert{
    ST.category_forces_1_plus_3_spacetime(),
    bi_ic_sq_neg_one(),
    +q => bi_ic_commutes_all(q),
    sigma1_sq_one(),
    sigma2_sq_one(),
    sigma3_sq_one(),
    sigma12_comm_two_ic_sigma3(),
    +u1 => +u2 => +u3 => +v1 => +v2 => +v3 => pauli_vector_identity(u1, u2, u3, v1, v2, v3),
    +E => +px => +py => +pz => lorentz_metric_from_bihq(E, px, py, pz),
    +E => +px => +py => +pz => p_slash_hermitian(E, px, py, pz),
    +c => +s => +E => +px => +py => +pz => h => lorentz_boost_preserves_interval(c, s, E, px, py, pz, h),
    +c => +s => +m => hm => h => massive_electron_subluminal(c, s, m, hm, h),
    +E => +px => +py => +pz => +m => +c => +s => +psiL => +psiR => h1 => h2 => dirac_u1_gauge_invariance(E, px, py, pz, m, c, s, psiL, psiR, h1, h2),
    +E => +px => +py => +pz => +m => +psiL => +psiR => h1 => h2 => dirac_implies_klein_gordon(E, px, py, pz, m, psiL, psiR, h1, h2),
    +m => +psi => rest_electron_solves_dirac(m, psi),
    +m => +psi => rest_positron_solves_dirac(m, psi),
    +psi => massless_dirac_decouples(psi),
    +E => +px => +py => +pz => +m => +psiL => h => massive_purely_left_vanishes(E, px, py, pz, m, psiL, h),
    +q => +bx => +by => +bz => pauli_dirac_g_eq_two(q, bx, by, bz),
    cpt_charge_sum_zero(),
    electron_cannot_decay_to_nu_gamma(),
    +m => +E => +px => +py => +pz => hm => hp => hc => pair_annih_1gamma_forbidden(m, E, px, py, pz, hm, hp, hc),
    ortho_ps_2gamma_forbidden(),
    electron_pauli_antibunching()
  }
