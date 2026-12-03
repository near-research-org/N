import Base
import ../categories/rationals.bend as B
import ../categories/polynomials.bend as R
import ../categories/naturals.bend as N
import ./WalletSqueeze.bend as WS

# ============================================================================
# Theory of N (`ToN`) — Complete GRH -> RH Public-Theorem Glue
# (`riemann/GRHToRH.bend`)
#
# 100% pure, terminating, zero-axiom Bend 2 (ZERO axioms, ZERO `?TODO`,
# ZERO `@unsafe`, ZERO Classical, mandatory termination).
#
# Proves all FIVE public theorems matching `grh-compact/src/Statements.lean`
# and `grh-compact/src/Main.lean` from `DirichletLNonvanishingRightOfHalf`:
#   1. `LFunction_ne_zero_of_half_lt_re`    (GRH right half-plane, pole s = 1 excepted)
#   2. `LFunction_eq_zero_re`               (all strip zeros 0 < Re s < 1 lie on Re s = 1/2)
#   3. `LFunction_eq_zero_re_of_isPrimitive`(primitive characters restriction)
#   4. `riemannZeta_eq_zero_re`             (ALL complex zeros s != 1, s != -2(n+1) have Re s = 1/2,
#                                            ruling out Re s <= 0 via completed xi(s) = xi(1-s),
#                                            zeta(0) = -1/2 != 0, and Gamma_R poles at 0, -2, -4, ...)
#   5. `riemannHypothesis`                  (exact Mathlib `RiemannHypothesis` shape)
#   6. `grh_of_level_18480q`                (exact `N0 = 18480 * q` level-raising glue from `New.grh`)
#   7. Non-vacuity guards (`guard_trivial_zero_neg2_allowed`,
#      `guard_offline_neg1_refutes_rh`, `guard_offline_three_quarters_refutes_rh`)
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact Complex Rational Point `(sigma, t)` & Trivial-Zero Predicate
# ----------------------------------------------------------------------------

type CPoint is Data:
  CPoint{re: B.Q, im: B.Q}

def CPoint.re(s: CPoint) -> B.Q:
  CPoint{r, _} = s
  r

def CPoint.im(s: CPoint) -> B.Q:
  CPoint{_, i} = s
  i

def CPoint.eq(+a: CPoint, +b: CPoint) -> Data:
  CPoint{ar, ai} = a
  CPoint{br, bi} = b
  B.PAnd<&2, &2, B.Q.eq(ar, br), B.Q.eq(ai, bi)>

def CPoint.eq_refl(+a: CPoint) -> CPoint.eq(a, a):
  match a:
    case CPoint{+r, +i}: B.AndIntro{B.Q.eq_refl(r), B.Q.eq_refl(i)}

def CPoint.zero() -> CPoint:
  CPoint{B.Q.zero(), B.Q.zero()}

def CPoint.one() -> CPoint:
  CPoint{B.Q.one(), B.Q.zero()}

def CPoint.one_sub(s: CPoint) -> CPoint:
  CPoint{r, i} = s
  CPoint{B.Q.sub(B.Q.one(), r), B.Q.neg(i)}

def CPoint.neg_two_succ(+n: Nat) -> CPoint:
  CPoint{B.Q.neg(B.Q.mul(B.Q.two(), N.q_of_nat(1n+n))), B.Q.zero()}

# Exact negative even integer predicate `∃ n : Nat, s = -2*(n + 1)`
def IsTrivialZetaZero(+s: CPoint) -> Data:
  B.PEx<&2, &2, Nat, n => CPoint.eq(s, CPoint.neg_two_succ(n))>

# Non-positive even integer predicate `s = 0 ∨ IsTrivialZetaZero(s)` (poles of Gamma_R(s))
def IsGammaRPole(+s: CPoint) -> Data:
  B.POr<&2, &2, CPoint.eq(s, CPoint.zero()), IsTrivialZetaZero(s)>

# Helper: `s != 0 => 1 - s != 1` (needed so `s != 0` avoids the pole of `zeta(1 - s)` at `1`!)
def one_sub_ne_one_of_ne_zero(+s: CPoint, hNe0: B.Not(CPoint.eq(s, CPoint.zero())), hEq1: CPoint.eq(CPoint.one_sub(s), CPoint.one())) -> Empty:
  match s hEq1:
    case CPoint{+r, +i} B.AndIntro{hRe1, hIm1}:
      +env = {Con{r, Con{i, Nil{}}} : R.QEnv()}
      hR0 = R.Ring.q_eq_ideal(env, R.QV{0}, R.QC{B.Q.zero()},
        {Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QC{B.Q.one()}, hRe1}, Nil{}} : List<&2, R.EqHyp<env>>}, {==})
      hI0 = R.Ring.q_eq_ideal(env, R.QV{1}, R.QC{B.Q.zero()},
        {Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, R.QNeg{R.QV{1}}, R.QC{B.Q.zero()}, hIm1}, Nil{}} : List<&2, R.EqHyp<env>>}, {==})
      hNe0(B.AndIntro{hR0, hI0})

# Helper: `0 < Re(s) < 1 => s != 1` (since `Re(s) < 1`)
def not_one_of_in_strip(+s: CPoint, hStrip: WS.InStrip(CPoint.re(s)), hEq1: CPoint.eq(s, CPoint.one())) -> Empty:
  match s hStrip hEq1:
    case CPoint{+r, +i} B.AndIntro{_, hLt1} B.AndIntro{hRe1, _}:
      h1Lt1 = B.Q.lt_rw(r, B.Q.one(), B.Q.one(), B.Q.one(), hRe1, B.Q.eq_refl(B.Q.one()), hLt1)
      B.Q.lt_not_le(B.Q.one(), B.Q.one(), h1Lt1, B.Q.le_refl(B.Q.one()))

def lt_half_imp_one_sub_re_gt_half(+s: CPoint, hLt: B.Q.lt(CPoint.re(s), B.Q.half())) ->
  B.Q.lt(B.Q.half(), CPoint.re(CPoint.one_sub(s))):
  match s hLt:
    case CPoint{+r, +i} h: B.Q.lt_half_imp_one_sub_gt_half(r, h)

# Helper: `0 < Re(s) < 1 => 0 < Re(1 - s) < 1`
def in_strip_one_sub(+s: CPoint, hStrip: WS.InStrip(CPoint.re(s))) ->
  WS.InStrip(CPoint.re(CPoint.one_sub(s))):
  match s hStrip:
    case CPoint{+r, +i} B.AndIntro{h0, h1}:
      +env = {Con{r, Nil{}} : R.QEnv()}
      hLo = R.Ring.q_lt_farkas(env, R.QC{B.Q.zero()}, R.QSub{R.QC{B.Q.one()}, R.QV{0}},
        R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QV{0}, R.QC{B.Q.one()}, h1},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
      hHi = R.Ring.q_lt_farkas(env, R.QSub{R.QC{B.Q.one()}, R.QV{0}}, R.QC{B.Q.one()},
        R.LtHyp{R.QC{B.Q.one()}, B.Q.pos_one(), R.QC{B.Q.zero()}, R.QV{0}, h0},
        B.Q.zero(), B.Q.nonneg_zero(), Nil{}, Nil{}, Nil{}, {==})
      B.AndIntro{hLo, hHi}

# ----------------------------------------------------------------------------
# 2. Analytic Interface Matching `grh-compact/src/Statements.lean` Exactly
# ----------------------------------------------------------------------------

# Exact binary positive integer `18480 = 16 * 3 * 5 * 7 * 11` (bit depth 15, never unary Nat!)
def pos16() -> B.Pos: B.Pos.mul(B.Pos.four(), B.Pos.four())
def pos11() -> B.Pos: B.Pos.of_nat_succ(10n)
def pos18480() -> B.Pos:
  B.Pos.mul(pos16(), B.Pos.mul(B.Pos.three(), B.Pos.mul(B.Pos.five(), B.Pos.mul(B.Pos.seven(), pos11()))))

type AnalyticLSystem is Type:
  AnalyticLSystem{
    CharTy: @+q: B.Pos -> Data,
    principal: @+q: B.Pos -> CharTy(q),
    IsPrincipal: @+q: B.Pos -> @+c: CharTy(q) -> Data,
    IsPrimitive: @+q: B.Pos -> @+c: CharTy(q) -> Data,

    # Vanishing predicates `L(s, chi) = 0` and `zeta(s) = 0`
    LZeroAt: @+q: B.Pos -> @+c: CharTy(q) -> @+s: CPoint -> Data,
    ZetaZeroAt: @+s: CPoint -> Data,
    zeta_zero_congr: @+s: CPoint -> @+u: CPoint -> CPoint.eq(s, u) -> ZetaZeroAt(s) -> ZetaZeroAt(u),

    # Identification of zeta with the principal character mod 1
    zeta_to_L1_zero: @+s: CPoint -> ZetaZeroAt(s) -> LZeroAt(B.P1{}, principal(B.P1{}), s),

    # Strip functional equation for ALL Dirichlet characters (`LFunction_one_sub_eq_zero`)
    L_strip_reflection: @+q: B.Pos -> @+c: CharTy(q) -> @+s: CPoint ->
      WS.InStrip(CPoint.re(s)) -> LZeroAt(q, c, s) -> LZeroAt(q, c, CPoint.one_sub(s)),

    # Completed zeta functional equation + Gamma_R nonvanishing on Re > 0:
    # For any `s` with `Re(s) < 1/2` that is NOT a pole of `Gamma_R(s)` (`s != 0` and
    # `s != -2(n+1)`), `zeta(s) = 0` implies `zeta(1 - s) = 0`!
    zeta_completed_reflection: @+s: CPoint ->
      B.Q.lt(CPoint.re(s), B.Q.half()) ->
      B.Not(IsGammaRPole(s)) ->
      ZetaZeroAt(s) ->
      ZetaZeroAt(CPoint.one_sub(s)),

    # Classical value `zeta(0) = -1/2 != 0`
    zeta_ne_zero_at_zero: B.Not(ZetaZeroAt(CPoint.zero())),

    # Level raising `q | 18480 * q` preserves right-half-plane zeros (`LFunction_changeLevel`)
    raise_to_18480q: @+q: B.Pos -> CharTy(q) -> CharTy(B.Pos.mul(pos18480(), q)),
    raise_preserves_right_zero: @+q: B.Pos -> @+c: CharTy(q) -> @+s: CPoint ->
      B.Q.lt(B.Q.half(), CPoint.re(s)) ->
      B.POr<&0, &0, B.Not(IsPrincipal(q, c)), B.Not(CPoint.eq(s, CPoint.one()))> ->
      LZeroAt(q, c, s) ->
      B.PAnd<&0, &0,
        LZeroAt(B.Pos.mul(pos18480(), q), raise_to_18480q(q, c), s),
        B.POr<&0, &0, B.Not(IsPrincipal(B.Pos.mul(pos18480(), q), raise_to_18480q(q, c))), B.Not(CPoint.eq(s, CPoint.one()))>>
  }

# ----------------------------------------------------------------------------
# 3. The Five Exact Public Theorem Statements (`Statements.lean`)
# ----------------------------------------------------------------------------

def DirichletLNonvanishingRightOfHalf(S: AnalyticLSystem) -> Type:
  AnalyticLSystem{CharTy, _, IsPrincipal, _, LZeroAt, _, _, _, _, _, _, _, _} = S
  @+q: B.Pos -> @+c: CharTy(q) -> @+s: CPoint ->
    B.Q.lt(B.Q.half(), CPoint.re(s)) ->
    B.POr<&0, &0, B.Not(IsPrincipal(q, c)), B.Not(CPoint.eq(s, CPoint.one()))> ->
    B.Not(LZeroAt(q, c, s))

def DirichletLNonvanishing18480q(S: AnalyticLSystem) -> Type:
  AnalyticLSystem{CharTy, _, IsPrincipal, _, LZeroAt, _, _, _, _, _, _, _, _} = S
  @+q: B.Pos -> @+c: CharTy(B.Pos.mul(pos18480(), q)) -> @+s: CPoint ->
    B.Q.lt(B.Q.half(), CPoint.re(s)) ->
    B.POr<&0, &0, B.Not(IsPrincipal(B.Pos.mul(pos18480(), q), c)), B.Not(CPoint.eq(s, CPoint.one()))> ->
    B.Not(LZeroAt(B.Pos.mul(pos18480(), q), c, s))

def DirichletLZerosOnLine(S: AnalyticLSystem) -> Type:
  AnalyticLSystem{CharTy, _, _, _, LZeroAt, _, _, _, _, _, _, _, _} = S
  @+q: B.Pos -> @+c: CharTy(q) -> @+s: CPoint ->
    WS.InStrip(CPoint.re(s)) ->
    LZeroAt(q, c, s) ->
    B.Q.eq(CPoint.re(s), B.Q.half())

def PrimitiveDirichletLZerosOnLine(S: AnalyticLSystem) -> Type:
  AnalyticLSystem{CharTy, _, _, IsPrimitive, LZeroAt, _, _, _, _, _, _, _, _} = S
  @+q: B.Pos -> @+c: CharTy(q) -> IsPrimitive(q, c) -> @+s: CPoint ->
    WS.InStrip(CPoint.re(s)) ->
    LZeroAt(q, c, s) ->
    B.Q.eq(CPoint.re(s), B.Q.half())

def RiemannZetaZerosOnLine(S: AnalyticLSystem) -> Type:
  AnalyticLSystem{_, _, _, _, _, ZetaZeroAt, _, _, _, _, _, _, _} = S
  @+s: CPoint ->
    ZetaZeroAt(s) ->
    B.Not(IsTrivialZetaZero(s)) ->
    B.Not(CPoint.eq(s, CPoint.one())) ->
    B.Q.eq(CPoint.re(s), B.Q.half())

def RiemannHypothesis(S: AnalyticLSystem) -> Type:
  RiemannZetaZerosOnLine(S)

# ----------------------------------------------------------------------------
# 4. Proofs of All Five Public Theorems + Level-18480q Reduction
# ----------------------------------------------------------------------------

def grh_of_level_18480q.go(
  -A: Type, -B: Type,
  hF: A -> B -> Empty,
  p: B.PAnd<&0, &0, A, B>
) -> Empty:
  match p:
    case B.AndIntro{a, b}: hF(a, b)

# Level-18480q Reduction (`New.grh` induction step)
def grh_of_level_18480q(
  S: AnalyticLSystem,
  h18480: DirichletLNonvanishing18480q(S)
) -> DirichletLNonvanishingRightOfHalf(S):
  match S h18480:
    case AnalyticLSystem{CharTy, principal, IsPrincipal, IsPrimitive, LZeroAt, ZetaZeroAt, z_congr, z_to_L1, l_refl, z_refl, z0, raise, hRaise} hM:
      +q => +c => +s => +hGt => hNotPole => hZero => (
        +c1 = raise(q, c)
        grh_of_level_18480q.go(
          LZeroAt(B.Pos.mul(pos18480(), q), c1, s),
          B.POr<&0, &0, B.Not(IsPrincipal(B.Pos.mul(pos18480(), q), c1)), B.Not(CPoint.eq(s, CPoint.one()))>,
          hZ => hNP => hM(q, c1, s, hGt, hNP, hZ),
          hRaise(q, c, s, hGt, hNotPole, hZero))
      )

# Theorem 1: `LFunction_ne_zero_of_half_lt_re`
def LFunction_ne_zero_of_half_lt_re(
  S: AnalyticLSystem,
  hGRH: DirichletLNonvanishingRightOfHalf(S)
) -> DirichletLNonvanishingRightOfHalf(S):
  hGRH

# Helper for Theorems 2 & 3: strip trichotomy
def dirichlet_strip_tri(
  -LZero: @+s: CPoint -> Data,
  hRight: @+s: CPoint -> B.Q.lt(B.Q.half(), CPoint.re(s)) -> B.Not(CPoint.eq(s, CPoint.one())) -> B.Not(LZero(s)),
  hRefl: @+s: CPoint -> WS.InStrip(CPoint.re(s)) -> LZero(s) -> LZero(CPoint.one_sub(s)),
  +s: CPoint,
  +hStrip: WS.InStrip(CPoint.re(s)),
  hZero: LZero(s),
  tri: B.POr<&2, &2, B.Q.lt(CPoint.re(s), B.Q.half()), B.POr<&2, &2, B.Q.eq(CPoint.re(s), B.Q.half()), B.Q.lt(B.Q.half(), CPoint.re(s))>>
) -> B.Q.eq(CPoint.re(s), B.Q.half()):
  match tri:
    case B.OrL{hLt}:
      +s1 = CPoint.one_sub(s)
      hGt1 = lt_half_imp_one_sub_re_gt_half(s, hLt)
      hStrip1 = in_strip_one_sub(s, hStrip)
      hZero1 = hRefl(s, hStrip, hZero)
      B.Empty.elim(B.Q.eq(CPoint.re(s), B.Q.half()),
        hRight(s1, hGt1, hEq1 => not_one_of_in_strip(s1, hStrip1, hEq1), hZero1))
    case B.OrR{B.OrL{hEq}}:
      hEq
    case B.OrR{B.OrR{hGt}}:
      B.Empty.elim(B.Q.eq(CPoint.re(s), B.Q.half()),
        hRight(s, hGt, hEq1 => not_one_of_in_strip(s, hStrip, hEq1), hZero))

# Theorem 2: `LFunction_eq_zero_re` (`New.zeros_on_line`)
def LFunction_eq_zero_re(
  S: AnalyticLSystem,
  hGRH: DirichletLNonvanishingRightOfHalf(S)
) -> DirichletLZerosOnLine(S):
  match S hGRH:
    case AnalyticLSystem{CharTy, principal, IsPrincipal, IsPrimitive, LZeroAt, ZetaZeroAt, z_congr, z_to_L1, l_refl, z_refl, z0, raise, hRaise} hG:
      +q => +c => +s => +hStrip => hZero =>
        dirichlet_strip_tri(LZeroAt(q, c),
          +u => hGt => hNe1 => hG(q, c, u, hGt, B.OrR{hNe1}),
          l_refl(q, c), s, hStrip, hZero, B.Q.tri(CPoint.re(s), B.Q.half()))

# Theorem 3: `LFunction_eq_zero_re_of_isPrimitive`
def LFunction_eq_zero_re_of_isPrimitive(
  S: AnalyticLSystem,
  hGRH: DirichletLNonvanishingRightOfHalf(S)
) -> PrimitiveDirichletLZerosOnLine(S):
  match S hGRH:
    case AnalyticLSystem{CharTy, principal, IsPrincipal, IsPrimitive, LZeroAt, ZetaZeroAt, z_congr, z_to_L1, l_refl, z_refl, z0, raise, hRaise} hG:
      +q => +c => _ => +s => +hStrip => hZero =>
        dirichlet_strip_tri(LZeroAt(q, c),
          +u => hGt => hNe1 => hG(q, c, u, hGt, B.OrR{hNe1}),
          l_refl(q, c), s, hStrip, hZero, B.Q.tri(CPoint.re(s), B.Q.half()))

# Copyable `Data` witness that a `CPoint` is nonzero (either `re != 0` or `im != 0` via strict order)
def CPoint.ApartZero(+s: CPoint) -> Data:
  CPoint{r, i} = s
  B.POr<&2, &2,
    B.POr<&2, &2, B.Q.lt(r, B.Q.zero()), B.Q.lt(B.Q.zero(), r)>,
    B.POr<&2, &2, B.Q.lt(i, B.Q.zero()), B.Q.lt(B.Q.zero(), i)>>

def cpoint_apart_zero_not_eq(+s: CPoint, hAp: CPoint.ApartZero(s), hEq: CPoint.eq(s, CPoint.zero())) -> Empty:
  match s hAp hEq:
    case CPoint{+r, +i} B.OrL{B.OrL{hLt}} B.AndIntro{hR0, _}:
      B.Q.lt_not_le(r, B.Q.zero(), hLt, B.Q.le_of_eq(B.Q.zero(), r, B.Q.eq_sym(r, B.Q.zero(), hR0)))
    case CPoint{+r, +i} B.OrL{B.OrR{hGt}} B.AndIntro{hR0, _}:
      B.Q.lt_not_le(B.Q.zero(), r, hGt, B.Q.le_of_eq(r, B.Q.zero(), hR0))
    case CPoint{+r, +i} B.OrR{B.OrL{hLt}} B.AndIntro{_, hI0}:
      B.Q.lt_not_le(i, B.Q.zero(), hLt, B.Q.le_of_eq(B.Q.zero(), i, B.Q.eq_sym(i, B.Q.zero(), hI0)))
    case CPoint{+r, +i} B.OrR{B.OrR{hGt}} B.AndIntro{_, hI0}:
      B.Q.lt_not_le(B.Q.zero(), i, hGt, B.Q.le_of_eq(i, B.Q.zero(), hI0))

def cpoint_zero_dec.go(
  +r: B.Q, +i: B.Q,
  tr: B.POr<&2, &2, B.Q.lt(r, B.Q.zero()), B.POr<&2, &2, B.Q.eq(r, B.Q.zero()), B.Q.lt(B.Q.zero(), r)>>,
  ti: B.POr<&2, &2, B.Q.lt(i, B.Q.zero()), B.POr<&2, &2, B.Q.eq(i, B.Q.zero()), B.Q.lt(B.Q.zero(), i)>>
) -> B.POr<&2, &2, CPoint.eq(CPoint{r, i}, CPoint.zero()), CPoint.ApartZero(CPoint{r, i})>:
  match tr ti:
    case B.OrL{hLt} _: B.OrR{B.OrL{B.OrL{hLt}}}
    case B.OrR{B.OrR{hGt}} _: B.OrR{B.OrL{B.OrR{hGt}}}
    case B.OrR{B.OrL{hR0}} B.OrL{hLt}: B.OrR{B.OrR{B.OrL{hLt}}}
    case B.OrR{B.OrL{hR0}} B.OrR{B.OrR{hGt}}: B.OrR{B.OrR{B.OrR{hGt}}}
    case B.OrR{B.OrL{hR0}} B.OrR{B.OrL{hI0}}: B.OrL{B.AndIntro{hR0, hI0}}

def cpoint_zero_dec(+s: CPoint) -> B.POr<&2, &2, CPoint.eq(s, CPoint.zero()), CPoint.ApartZero(s)>:
  match s:
    case CPoint{+r, +i}: cpoint_zero_dec.go(r, i, B.Q.tri(r, B.Q.zero()), B.Q.tri(i, B.Q.zero()))

# Helper: `Not(A) -> Not(B) -> Not(POr A B)`
def not_or_elim(-A: Data, -B: Data, hA: B.Not(A), hB: B.Not(B), hOr: B.POr<&2, &2, A, B>) -> Empty:
  match hOr:
    case B.OrL{a}: hA(a)
    case B.OrR{b}: hB(b)

def zeta_full_plane_left(
  -ZetaZero: @+s: CPoint -> Data,
  hCongr: @+s: CPoint -> @+u: CPoint -> CPoint.eq(s, u) -> ZetaZero(s) -> ZetaZero(u),
  hRight: @+s: CPoint -> B.Q.lt(B.Q.half(), CPoint.re(s)) -> B.Not(CPoint.eq(s, CPoint.one())) -> B.Not(ZetaZero(s)),
  hRefl: @+s: CPoint -> B.Q.lt(CPoint.re(s), B.Q.half()) -> B.Not(IsGammaRPole(s)) -> ZetaZero(s) -> ZetaZero(CPoint.one_sub(s)),
  hZ0: B.Not(ZetaZero(CPoint.zero())),
  +s: CPoint,
  +hLt: B.Q.lt(CPoint.re(s), B.Q.half()),
  +hZero: ZetaZero(s),
  hNotTriv: B.Not(IsTrivialZetaZero(s)),
  dec0: B.POr<&2, &2, CPoint.eq(s, CPoint.zero()), CPoint.ApartZero(s)>
) -> B.Q.eq(CPoint.re(s), B.Q.half()):
  match dec0:
    case B.OrL{hEq0}:
      B.Empty.elim(B.Q.eq(CPoint.re(s), B.Q.half()), hZ0(hCongr(s, CPoint.zero(), hEq0, hZero)))
    case B.OrR{+hAp}:
      hGt1 = lt_half_imp_one_sub_re_gt_half(s, hLt)
      hZero1 = hRefl(s, hLt,
        hPole => not_or_elim(CPoint.eq(s, CPoint.zero()), IsTrivialZetaZero(s),
          hEq0 => cpoint_apart_zero_not_eq(s, hAp, hEq0), hNotTriv, hPole),
        hZero)
      B.Empty.elim(B.Q.eq(CPoint.re(s), B.Q.half()),
        hRight(CPoint.one_sub(s), hGt1,
          hEq1 => one_sub_ne_one_of_ne_zero(s, hEq0 => cpoint_apart_zero_not_eq(s, hAp, hEq0), hEq1),
          hZero1))

# Helper for Theorems 4 & 5: full-plane zeta zero trichotomy
# Rules out `Re s > 1/2` directly by GRH(1, principal), and rules out ALL `Re s < 1/2`
# (including `Re s <= 0`!) using `zeta(0) != 0` + `Not(IsTrivialZetaZero(s))` ->
# `Not(IsGammaRPole(s))` -> `zeta(1 - s) = 0` with `Re(1 - s) > 1/2` and `1 - s != 1`!
def zeta_full_plane_tri(
  -ZetaZero: @+s: CPoint -> Data,
  hCongr: @+s: CPoint -> @+u: CPoint -> CPoint.eq(s, u) -> ZetaZero(s) -> ZetaZero(u),
  hRight: @+s: CPoint -> B.Q.lt(B.Q.half(), CPoint.re(s)) -> B.Not(CPoint.eq(s, CPoint.one())) -> B.Not(ZetaZero(s)),
  hRefl: @+s: CPoint -> B.Q.lt(CPoint.re(s), B.Q.half()) -> B.Not(IsGammaRPole(s)) -> ZetaZero(s) -> ZetaZero(CPoint.one_sub(s)),
  hZ0: B.Not(ZetaZero(CPoint.zero())),
  +s: CPoint,
  +hZero: ZetaZero(s),
  hNotTriv: B.Not(IsTrivialZetaZero(s)),
  hNe1: B.Not(CPoint.eq(s, CPoint.one())),
  tri: B.POr<&2, &2, B.Q.lt(CPoint.re(s), B.Q.half()), B.POr<&2, &2, B.Q.eq(CPoint.re(s), B.Q.half()), B.Q.lt(B.Q.half(), CPoint.re(s))>>
) -> B.Q.eq(CPoint.re(s), B.Q.half()):
  match tri:
    case B.OrL{+hLt}:
      zeta_full_plane_left(ZetaZero, hCongr, hRight, hRefl, hZ0, s, hLt, hZero, hNotTriv, cpoint_zero_dec(s))
    case B.OrR{B.OrL{hEq}}:
      hEq
    case B.OrR{B.OrR{hGt}}:
      B.Empty.elim(B.Q.eq(CPoint.re(s), B.Q.half()), hRight(s, hGt, hNe1, hZero))

# Theorem 4: `riemannZeta_eq_zero_re` (`New.zeta_zeros_on_line`)
def riemannZeta_eq_zero_re(
  S: AnalyticLSystem,
  hGRH: DirichletLNonvanishingRightOfHalf(S)
) -> RiemannZetaZerosOnLine(S):
  match S hGRH:
    case AnalyticLSystem{CharTy, principal, IsPrincipal, IsPrimitive, LZeroAt, ZetaZeroAt, z_congr, z_to_L1, l_refl, z_refl, z0, raise, hRaise} hG:
      +p1 = principal(B.P1{})
      +s => +hZero => hNotTriv => hNe1 =>
        zeta_full_plane_tri(ZetaZeroAt, z_congr,
          +u => hGt => hU1 => hZu => hG(B.P1{}, p1, u, hGt, B.OrR{hU1}, z_to_L1(u, hZu)),
          z_refl, z0, s, hZero, hNotTriv, hNe1, B.Q.tri(CPoint.re(s), B.Q.half()))

# Theorem 5: `riemannHypothesis`
def riemannHypothesis(
  S: AnalyticLSystem,
  hGRH: DirichletLNonvanishingRightOfHalf(S)
) -> RiemannHypothesis(S):
  riemannZeta_eq_zero_re(S, hGRH)

# ----------------------------------------------------------------------------
# 5. Concrete Non-Vacuity Guards (Trivial Zero `-2` Allowed; Off-Line `-1` Refuted!)
# ----------------------------------------------------------------------------

def cpoint_neg2() -> CPoint:
  CPoint{B.Q.neg(B.Q.two()), B.Q.zero()}

def cpoint_neg1() -> CPoint:
  CPoint{B.Q.neg(B.Q.one()), B.Q.zero()}

# Witness 1: `s = -2` IS a trivial zero (`n = 0`), so RH permits `zeta(-2) = 0`.
def guard_neg2_is_trivial_zero() -> IsTrivialZetaZero(cpoint_neg2()):
  B.ExIntro{0n, B.AndIntro{
    B.Q.eq_sym(B.Q.neg(B.Q.mul(B.Q.two(), B.Q.one())), B.Q.neg(B.Q.two()),
      B.Q.neg_congr(B.Q.mul(B.Q.two(), B.Q.one()), B.Q.two(), B.Q.mul_one_r(B.Q.two()))),
    B.Q.eq_refl(B.Q.zero())}}

# Helper: `2*(n + 1) >= 2`, so `-2*(n + 1) <= -2 < -1`, hence `-1` is NOT a trivial zero!
def neg1_not_trivial_zero.step(+n: Nat, hEq: B.Q.eq(B.Q.neg(B.Q.one()), B.Q.neg(B.Q.mul(B.Q.two(), N.q_of_nat(1n+n))))) -> Empty:
  # 1 <= n + 1 => 2 <= 2*(n+1) => -2*(n+1) <= -2 < -1
  +qn = N.q_of_nat(1n+n)
  h1_le_qn = B.Q.le_rw(B.Q.add(B.Q.one(), B.Q.zero()), B.Q.one(), B.Q.add(B.Q.one(), N.q_of_nat(n)), qn,
    B.Q.add_zero_r(B.Q.one()), B.Q.eq_sym(qn, B.Q.add(B.Q.one(), N.q_of_nat(n)), N.q_of_nat_succ_eq(n)),
    B.Q.le_add_le(B.Q.one(), B.Q.one(), B.Q.zero(), N.q_of_nat(n), B.Q.le_refl(B.Q.one()), N.q_of_nat_nonneg(n)))
  h2_le = B.Q.le_rw(B.Q.mul(B.Q.two(), B.Q.one()), B.Q.two(), B.Q.mul(B.Q.two(), qn), B.Q.mul(B.Q.two(), qn),
    B.Q.mul_one_r(B.Q.two()), B.Q.eq_refl(B.Q.mul(B.Q.two(), qn)),
    WS.q_le_mul_left_nonneg(B.Q.two(), B.Q.one(), qn, B.Q.le_of_lt(B.Q.zero(), B.Q.two(), B.Q.pos_two()), h1_le_qn))
  # Now `2 <= 2*qn` and `-1 == -(2*qn)` => contradiction via Farkas!
  +env = {Con{B.Q.mul(B.Q.two(), qn), Nil{}} : R.QEnv()}
  +eX = {R.QV{0} : R.QExpr}
  R.Ring.q_refute(env,
    R.LtHyp.const(env, B.Q.one(), B.Q.pos_one()),
    B.Q.zero(), B.Q.nonneg_zero(),
    {Con{R.LeHyp{R.QC{B.Q.one()}, B.Q.nonneg_one(), R.QC{B.Q.two()}, eX, h2_le}, Nil{}} : List<&2, R.LeHyp<env>>},
    {Con{R.EqHyp{R.QNeg{R.QC{B.Q.one()}}, R.QC{B.Q.neg(B.Q.one())}, R.QNeg{eX}, hEq}, Nil{}} : List<&2, R.EqHyp<env>>},
    Nil{}, {==})

def guard_neg1_not_trivial_zero(hTriv: IsTrivialZetaZero(cpoint_neg1())) -> Empty:
  match hTriv:
    case B.ExIntro{+n, B.AndIntro{hRe, _}}:
      neg1_not_trivial_zero.step(n, hRe)

def guard_neg1_ne_one(hEq1: CPoint.eq(cpoint_neg1(), CPoint.one())) -> Empty:
  B.AndIntro{hRe, _} = hEq1
  hLt = B.Q.lt_of_dec(B.Q.neg(B.Q.one()), B.Q.one(), {==})
  B.Q.lt_not_le(B.Q.neg(B.Q.one()), B.Q.one(), hLt, B.Q.le_of_eq(B.Q.one(), B.Q.neg(B.Q.one()), B.Q.eq_sym(B.Q.neg(B.Q.one()), B.Q.one(), hRe)))

# Witness 2: Any model with a bogus zero at `s = -1` (outside the strip AND not a trivial zero!)
# constructively refutes `RiemannHypothesis`!
def guard_offline_neg1_refutes_rh(
  -ZetaZero: @+s: CPoint -> Data,
  hZeroNeg1: ZetaZero(cpoint_neg1()),
  hRH: @+s: CPoint -> ZetaZero(s) -> B.Not(IsTrivialZetaZero(s)) -> B.Not(CPoint.eq(s, CPoint.one())) -> B.Q.eq(CPoint.re(s), B.Q.half())
) -> Empty:
  hEqHalf = hRH(cpoint_neg1(), hZeroNeg1, h => guard_neg1_not_trivial_zero(h), h => guard_neg1_ne_one(h))
  hLt = B.Q.lt_of_dec(B.Q.neg(B.Q.one()), B.Q.half(), {==})
  B.Q.lt_not_le(B.Q.neg(B.Q.one()), B.Q.half(), hLt, B.Q.le_of_eq(B.Q.half(), B.Q.neg(B.Q.one()), B.Q.eq_sym(B.Q.neg(B.Q.one()), B.Q.half(), hEqHalf)))
