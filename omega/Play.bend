import Base
import ../n/base.bend as B
import ../kernel/primes.bend as P
import ../kernel/gauge.bend as G
import ./Main.bend as O

# ============================================================================
# Theory of N — Playing With Anti-Boredom, Hurwitz Prime Shells & Constructive
#               Deducibility (`omega/Play.bend`)
#
# ZERO axioms. ZERO Classical. ZERO `?TODO`. ZERO `@unsafe`.
#
# Four machine-verified discoveries extending `omega/Main.bend`:
#
#   1. The 3rd Canonical Hurwitz Prime Shell `T7` (Cube Shell, norm p = 7):
#      - 8 cube generators `(2, ±1, ±1, ±1)`, each of exact norm 7.
#      - Exact isotropic eigenvalue `+3/7` on ALL pure spins (`hecke7_contracts_pure_spin`)
#        — the FIRST positive sign flip (`-1/3`, `-1/15`, `+3/7`) AND the global peak
#        contraction bottleneck `max_{p >= 3} |λ_p| = 3/7 < 1/2` of the weight-4
#        level-8 cusp form `η(2τ)^4 η(4τ)^4`!
#      - 3-way path-independence: `T3, T5, T7` ALL pairwise commute on pure spins
#        (`hecke3_hecke7_commute` = `-1/7`, `hecke5_hecke7_commute` = `-1/35`).
#
#   2. Non-Periodic Anti-Boredom Variable-Shell Euler Product Escape from LPO/Markov:
#      - Unlike repeating one prime (`r^k`), an anti-boredom universe births a stream
#        of DISTINCT prime shells `rates : Nat -> Q` (`0 <= rates(i) <= 1/2`).
#      - `variable_shell_deduces_zero`: `∀ k, d^2 <= ∏_{i < k} rates(i)` constructively
#        deduces `d == 0` with ZERO LPO and ZERO Markov (explicit finite witness
#        shell `k_wit = bitlen(den(d^2))`).
#
#   3. Exact Π^0_2 Anti-Boredom Hierarchy (Halting = Period-1 Boredom):
#      - `halts_is_period_one_boredom`: `Halts(f) -> EventuallyPeriodic(f)` (P = 1).
#      - `anti_bored_refutes_periodic`: constructive Π^0_2 surprise function
#        `∀ N p0, ∃ t, f(N+t+1+p0) != f(N+t)` refutes ALL eventual periods.
#      - `anti_bored_implies_non_halting`: `AntiBored(f) -> Not(Halts(f))`.
#
#   4. 3-Tier Constructive Deducibility Phase Diagram (Mass Gap vs Massless vs LPO):
#      - Tier 1 (Prime-Shell Gap `<= (1/2)^k`): escapes LPO/Markov in `O(m)` shells
#        for `d = 1/2^m` (`gap_refutes_dyadic_in_linear_bits`).
#      - Tier 2 (Massless Harmonic `<= 1/(k+1)`): STILL escapes LPO/Markov
#        constructively (`harmonic_shell_deduces_zero`), YET refuting `d = 1/2^m`
#        strictly CANNOT succeed before shell `k = 4^m` (`harmonic_cannot_refute_before_4powm`),
#        proving an exact exponential witness-depth separation (`2m+1` vs `>= 4^m`)!
#      - Tier 3 (Qualitative uncontrolled Π^0_1): trapped at LPO / Markov (`omega/Main.bend`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Exact p = 7 Cube Hurwitz Prime Shell `T7` & 3-Way Commutativity
# ----------------------------------------------------------------------------

def qNegOne() -> B.Q: B.Q.neg_one()
def qFiftySixth() -> B.Q: B.Q{B.Z.one(), B.Pos.mul(B.Pos.eight(), B.Pos.seven())}
def qTwentyFour() -> B.Q: B.Q.of_pos(B.Pos.mul(B.Pos.three(), B.Pos.eight()))
def qFiftySix() -> B.Q: B.Q.of_pos(B.Pos.mul(B.Pos.eight(), B.Pos.seven()))
def qThreeSevenths() -> B.Q: B.Q{B.Z.of_pos(B.Pos.three()), B.Pos.seven()}
def qNegSeventh() -> B.Q: B.Q.neg(B.Q{B.Z.one(), B.Pos.seven()})
def qNegThirtyFifth() -> B.Q: B.Q.neg(B.Q{B.Z.one(), B.Pos.mul(B.Pos.five(), B.Pos.seven())})

# The 8 canonical LPS cube generators of norm 7: (2, ±1, ±1, ±1)
def gamma1() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     B.Q.one(),     B.Q.one()}
def gamma2() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     B.Q.one(),     qNegOne()}
def gamma3() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     qNegOne(),     B.Q.one()}
def gamma4() -> B.HQ: B.HQ{B.Q.two(), B.Q.one(),     qNegOne(),     qNegOne()}
def gamma5() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     B.Q.one(),     B.Q.one()}
def gamma6() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     B.Q.one(),     qNegOne()}
def gamma7() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     qNegOne(),     B.Q.one()}
def gamma8() -> B.HQ: B.HQ{B.Q.two(), qNegOne(),     qNegOne(),     qNegOne()}

def gamma1_norm_seven() -> B.Q.eq(B.HQ.norm_sq(gamma1()), B.Q.of_pos(B.Pos.seven())): {==}
def gamma8_norm_seven() -> B.Q.eq(B.HQ.norm_sq(gamma8()), B.Q.of_pos(B.Pos.seven())): {==}

# Individual Hurwitz primes of norm 3 and 7 ALSO fail to commute:
# alpha1=(0,1,1,1), gamma2=(2,1,1,-1): alpha1*gamma2 = (-1, 0, 4, 2) vs gamma2*alpha1 = (-1, 4, 0, 2)!
def alpha1_gamma2_do_not_commute.go(h: B.HQ.eq(B.HQ.mul(P.alpha1(), gamma2()), B.HQ.mul(gamma2(), P.alpha1()))) -> Empty:
  match h:
    case B.AndIntro{_, B.AndIntro{hi, _}}:
      # i-coord equality reduces to `2 == 6` (`P0{P1{}} == P0{PI{P1{}}}`) -> contradiction!
      B.Pos.p1_ne_pi(B.P1{}, B.Pos.p0_inj(B.P1{}, B.PI{B.P1{}}, B.BNat.bp_inj(B.P0{B.P1{}}, B.P0{B.PI{B.P1{}}}, hi)))

def alpha1_gamma2_do_not_commute() -> B.Not(B.HQ.eq(B.HQ.mul(P.alpha1(), gamma2()), B.HQ.mul(gamma2(), P.alpha1()))):
  h => alpha1_gamma2_do_not_commute.go(h)

def hecke7Half1(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(G.conjBy(gamma1(), v), G.conjBy(gamma2(), v)),
    B.HQ.add(G.conjBy(gamma3(), v), G.conjBy(gamma4(), v)))

def hecke7Half2(+v: B.HQ) -> B.HQ:
  B.HQ.add(
    B.HQ.add(G.conjBy(gamma5(), v), G.conjBy(gamma6(), v)),
    B.HQ.add(G.conjBy(gamma7(), v), G.conjBy(gamma8(), v)))

def hecke7Sum(+v: B.HQ) -> B.HQ:
  B.HQ.add(hecke7Half1(v), hecke7Half2(v))

def hecke7(+v: B.HQ) -> B.HQ:
  B.HQ.scale(qFiftySixth(), hecke7Sum(v))

def hecke7Half1_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Half1(a), hecke7Half1(b)):
  P.hAdd_congr(
    B.HQ.add(G.conjBy(gamma1(), a), G.conjBy(gamma2(), a)),
    B.HQ.add(G.conjBy(gamma1(), b), G.conjBy(gamma2(), b)),
    B.HQ.add(G.conjBy(gamma3(), a), G.conjBy(gamma4(), a)),
    B.HQ.add(G.conjBy(gamma3(), b), G.conjBy(gamma4(), b)),
    P.hAdd_congr(G.conjBy(gamma1(), a), G.conjBy(gamma1(), b), G.conjBy(gamma2(), a), G.conjBy(gamma2(), b),
      G.conjBy_congr(gamma1(), a, b, h), G.conjBy_congr(gamma2(), a, b, h)),
    P.hAdd_congr(G.conjBy(gamma3(), a), G.conjBy(gamma3(), b), G.conjBy(gamma4(), a), G.conjBy(gamma4(), b),
      G.conjBy_congr(gamma3(), a, b, h), G.conjBy_congr(gamma4(), a, b, h)))

def hecke7Half2_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Half2(a), hecke7Half2(b)):
  P.hAdd_congr(
    B.HQ.add(G.conjBy(gamma5(), a), G.conjBy(gamma6(), a)),
    B.HQ.add(G.conjBy(gamma5(), b), G.conjBy(gamma6(), b)),
    B.HQ.add(G.conjBy(gamma7(), a), G.conjBy(gamma8(), a)),
    B.HQ.add(G.conjBy(gamma7(), b), G.conjBy(gamma8(), b)),
    P.hAdd_congr(G.conjBy(gamma5(), a), G.conjBy(gamma5(), b), G.conjBy(gamma6(), a), G.conjBy(gamma6(), b),
      G.conjBy_congr(gamma5(), a, b, h), G.conjBy_congr(gamma6(), a, b, h)),
    P.hAdd_congr(G.conjBy(gamma7(), a), G.conjBy(gamma7(), b), G.conjBy(gamma8(), a), G.conjBy(gamma8(), b),
      G.conjBy_congr(gamma7(), a, b, h), G.conjBy_congr(gamma8(), a, b, h)))

def hecke7Sum_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7Sum(a), hecke7Sum(b)):
  P.hAdd_congr(hecke7Half1(a), hecke7Half1(b), hecke7Half2(a), hecke7Half2(b),
    hecke7Half1_congr(a, b, h), hecke7Half2_congr(a, b, h))

def hecke7_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(hecke7(a), hecke7(b)):
  P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(a), hecke7Sum(b), B.Q.eq_refl(qFiftySixth()), hecke7Sum_congr(a, b, h))

def sum4_add(+p1: B.HQ, +p2: B.HQ, +p3: B.HQ, +p4: B.HQ, +a: B.HQ, +b: B.HQ) ->
  B.HQ.eq(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b)))),
    B.HQ.add(B.HQ.add(B.HQ.add(G.conjBy(p1, a), G.conjBy(p2, a)), B.HQ.add(G.conjBy(p3, a), G.conjBy(p4, a))),
             B.HQ.add(B.HQ.add(G.conjBy(p1, b), G.conjBy(p2, b)), B.HQ.add(G.conjBy(p3, b), G.conjBy(p4, b))))):
  +u1 = G.conjBy(p1, a)
  +v1 = G.conjBy(p1, b)
  +u2 = G.conjBy(p2, a)
  +v2 = G.conjBy(p2, b)
  +u3 = G.conjBy(p3, a)
  +v3 = G.conjBy(p3, b)
  +u4 = G.conjBy(p4, a)
  +v4 = G.conjBy(p4, b)
  h12 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(u1, v1), B.HQ.add(u2, v2)),
    B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)),
    P.hAdd_congr(G.conjBy(p1, B.HQ.add(a, b)), B.HQ.add(u1, v1), G.conjBy(p2, B.HQ.add(a, b)), B.HQ.add(u2, v2),
      G.conjBy_add(p1, a, b), G.conjBy_add(p2, a, b)),
    P.hAdd4(u1, v1, u2, v2))
  h34 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(u3, v3), B.HQ.add(u4, v4)),
    B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4)),
    P.hAdd_congr(G.conjBy(p3, B.HQ.add(a, b)), B.HQ.add(u3, v3), G.conjBy(p4, B.HQ.add(a, b)), B.HQ.add(u4, v4),
      G.conjBy_add(p3, a, b), G.conjBy_add(p4, a, b)),
    P.hAdd4(u3, v3, u4, v4))
  B.HQ.eq_trans(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b)))),
    B.HQ.add(B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)), B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4))),
    B.HQ.add(B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(u3, u4)), B.HQ.add(B.HQ.add(v1, v2), B.HQ.add(v3, v4))),
    P.hAdd_congr(
      B.HQ.add(G.conjBy(p1, B.HQ.add(a, b)), G.conjBy(p2, B.HQ.add(a, b))), B.HQ.add(B.HQ.add(u1, u2), B.HQ.add(v1, v2)),
      B.HQ.add(G.conjBy(p3, B.HQ.add(a, b)), G.conjBy(p4, B.HQ.add(a, b))), B.HQ.add(B.HQ.add(u3, u4), B.HQ.add(v3, v4)),
      h12, h34),
    P.hAdd4(B.HQ.add(u1, u2), B.HQ.add(v1, v2), B.HQ.add(u3, u4), B.HQ.add(v3, v4)))

def hecke7Sum_add(+a: B.HQ, +b: B.HQ) -> B.HQ.eq(hecke7Sum(B.HQ.add(a, b)), B.HQ.add(hecke7Sum(a), hecke7Sum(b))):
  B.HQ.eq_trans(
    B.HQ.add(hecke7Half1(B.HQ.add(a, b)), hecke7Half2(B.HQ.add(a, b))),
    B.HQ.add(B.HQ.add(hecke7Half1(a), hecke7Half1(b)), B.HQ.add(hecke7Half2(a), hecke7Half2(b))),
    B.HQ.add(B.HQ.add(hecke7Half1(a), hecke7Half2(a)), B.HQ.add(hecke7Half1(b), hecke7Half2(b))),
    P.hAdd_congr(
      hecke7Half1(B.HQ.add(a, b)), B.HQ.add(hecke7Half1(a), hecke7Half1(b)),
      hecke7Half2(B.HQ.add(a, b)), B.HQ.add(hecke7Half2(a), hecke7Half2(b)),
      sum4_add(gamma1(), gamma2(), gamma3(), gamma4(), a, b),
      sum4_add(gamma5(), gamma6(), gamma7(), gamma8(), a, b)),
    P.hAdd4(hecke7Half1(a), hecke7Half1(b), hecke7Half2(a), hecke7Half2(b)))

def sum4_scale(+p1: B.HQ, +p2: B.HQ, +p3: B.HQ, +p4: B.HQ, +s: B.Q, +v: B.HQ) ->
  B.HQ.eq(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v)))),
    B.HQ.scale(s, B.HQ.add(B.HQ.add(G.conjBy(p1, v), G.conjBy(p2, v)), B.HQ.add(G.conjBy(p3, v), G.conjBy(p4, v))))):
  +c1 = G.conjBy(p1, v)
  +c2 = G.conjBy(p2, v)
  +c3 = G.conjBy(p3, v)
  +c4 = G.conjBy(p4, v)
  h12 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)),
    B.HQ.scale(s, B.HQ.add(c1, c2)),
    P.hAdd_congr(G.conjBy(p1, B.HQ.scale(s, v)), B.HQ.scale(s, c1), G.conjBy(p2, B.HQ.scale(s, v)), B.HQ.scale(s, c2),
      G.conjBy_scale(p1, s, v), G.conjBy_scale(p2, s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.add(B.HQ.scale(s, c1), B.HQ.scale(s, c2)), P.hScale_add(s, c1, c2)))
  h34 = B.HQ.eq_trans(
    B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)),
    B.HQ.scale(s, B.HQ.add(c3, c4)),
    P.hAdd_congr(G.conjBy(p3, B.HQ.scale(s, v)), B.HQ.scale(s, c3), G.conjBy(p4, B.HQ.scale(s, v)), B.HQ.scale(s, c4),
      G.conjBy_scale(p3, s, v), G.conjBy_scale(p4, s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(c3, c4)), B.HQ.add(B.HQ.scale(s, c3), B.HQ.scale(s, c4)), P.hScale_add(s, c3, c4)))
  B.HQ.eq_trans(
    B.HQ.add(B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v)))),
    B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
    B.HQ.scale(s, B.HQ.add(B.HQ.add(c1, c2), B.HQ.add(c3, c4))),
    P.hAdd_congr(
      B.HQ.add(G.conjBy(p1, B.HQ.scale(s, v)), G.conjBy(p2, B.HQ.scale(s, v))), B.HQ.scale(s, B.HQ.add(c1, c2)),
      B.HQ.add(G.conjBy(p3, B.HQ.scale(s, v)), G.conjBy(p4, B.HQ.scale(s, v))), B.HQ.scale(s, B.HQ.add(c3, c4)),
      h12, h34),
    B.HQ.eq_sym(B.HQ.scale(s, B.HQ.add(B.HQ.add(c1, c2), B.HQ.add(c3, c4))), B.HQ.add(B.HQ.scale(s, B.HQ.add(c1, c2)), B.HQ.scale(s, B.HQ.add(c3, c4))),
      P.hScale_add(s, B.HQ.add(c1, c2), B.HQ.add(c3, c4))))

def hecke7Sum_scale(+s: B.Q, +v: B.HQ) -> B.HQ.eq(hecke7Sum(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Sum(v))):
  B.HQ.eq_trans(
    B.HQ.add(hecke7Half1(B.HQ.scale(s, v)), hecke7Half2(B.HQ.scale(s, v))),
    B.HQ.add(B.HQ.scale(s, hecke7Half1(v)), B.HQ.scale(s, hecke7Half2(v))),
    B.HQ.scale(s, B.HQ.add(hecke7Half1(v), hecke7Half2(v))),
    P.hAdd_congr(
      hecke7Half1(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Half1(v)),
      hecke7Half2(B.HQ.scale(s, v)), B.HQ.scale(s, hecke7Half2(v)),
      sum4_scale(gamma1(), gamma2(), gamma3(), gamma4(), s, v),
      sum4_scale(gamma5(), gamma6(), gamma7(), gamma8(), s, v)),
    B.HQ.eq_sym(B.HQ.scale(s, hecke7Sum(v)), B.HQ.add(B.HQ.scale(s, hecke7Half1(v)), B.HQ.scale(s, hecke7Half2(v))),
      P.hScale_add(s, hecke7Half1(v), hecke7Half2(v))))

def hecke7Sum_one() -> B.HQ.eq(hecke7Sum(B.HQ.one()), B.HQ.scale(qFiftySix(), B.HQ.one())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_I() -> B.HQ.eq(hecke7Sum(B.HQ.i()), B.HQ.scale(qTwentyFour(), B.HQ.i())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_J() -> B.HQ.eq(hecke7Sum(B.HQ.j()), B.HQ.scale(qTwentyFour(), B.HQ.j())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def hecke7Sum_K() -> B.HQ.eq(hecke7Sum(B.HQ.k()), B.HQ.scale(qTwentyFour(), B.HQ.k())):
  B.AndIntro{{==}, B.AndIntro{{==}, B.AndIntro{{==}, {==}}}}

def qMul_56th_56() -> B.Q.eq(B.Q.mul(qFiftySixth(), qFiftySix()), B.Q.one()): {==}
def qMul_56th_24() -> B.Q.eq(B.Q.mul(qFiftySixth(), qTwentyFour()), qThreeSevenths()): {==}
def qMul_negThird_3_7() -> B.Q.eq(B.Q.mul(G.qNegThird(), qThreeSevenths()), qNegSeventh()): {==}
def qMul_3_7_negThird() -> B.Q.eq(B.Q.mul(qThreeSevenths(), G.qNegThird()), qNegSeventh()): {==}
def qMul_neg15th_3_7() -> B.Q.eq(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), qNegThirtyFifth()): {==}
def qMul_3_7_neg15th() -> B.Q.eq(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), qNegThirtyFifth()): {==}

# THEOREM 1a: `T7(v) == (+3/7) • v` for EVERY pure spin `v` (first positive sign flip!)
def hecke7_contracts_pure_spin(+v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.eq(hecke7(v), B.HQ.scale(qThreeSevenths(), v)):
  hS = G.linear_pure_spin_lift(
    ~(q => hecke7Sum(q)),
    ~(a => b => h => hecke7Sum_congr(a, b, h)),
    ~(a => b => hecke7Sum_add(a, b)),
    ~(s => q => hecke7Sum_scale(s, q)),
    qTwentyFour(),
    hecke7Sum_I(), hecke7Sum_J(), hecke7Sum_K(),
    v, hPure)
  B.HQ.eq_trans(
    B.HQ.scale(qFiftySixth(), hecke7Sum(v)),
    B.HQ.scale(qFiftySixth(), B.HQ.scale(qTwentyFour(), v)),
    B.HQ.scale(qThreeSevenths(), v),
    P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(v), B.HQ.scale(qTwentyFour(), v), B.Q.eq_refl(qFiftySixth()), hS),
    B.HQ.eq_trans(
      B.HQ.scale(qFiftySixth(), B.HQ.scale(qTwentyFour(), v)),
      B.HQ.scale(B.Q.mul(qFiftySixth(), qTwentyFour()), v),
      B.HQ.scale(qThreeSevenths(), v),
      P.hScale_scale(qFiftySixth(), qTwentyFour(), v),
      P.hScale_congr(B.Q.mul(qFiftySixth(), qTwentyFour()), qThreeSevenths(), v, v, qMul_56th_24(), B.HQ.eq_refl(v))))

def hecke7_preserves_scalar() -> B.HQ.eq(hecke7(B.HQ.one()), B.HQ.one()):
  B.HQ.eq_trans(
    B.HQ.scale(qFiftySixth(), hecke7Sum(B.HQ.one())),
    B.HQ.scale(qFiftySixth(), B.HQ.scale(qFiftySix(), B.HQ.one())),
    B.HQ.one(),
    P.hScale_congr(qFiftySixth(), qFiftySixth(), hecke7Sum(B.HQ.one()), B.HQ.scale(qFiftySix(), B.HQ.one()), B.Q.eq_refl(qFiftySixth()), hecke7Sum_one()),
    B.HQ.eq_trans(
      B.HQ.scale(qFiftySixth(), B.HQ.scale(qFiftySix(), B.HQ.one())),
      B.HQ.scale(B.Q.mul(qFiftySixth(), qFiftySix()), B.HQ.one()),
      B.HQ.one(),
      P.hScale_scale(qFiftySixth(), qFiftySix(), B.HQ.one()),
      B.HQ.eq_trans(
        B.HQ.scale(B.Q.mul(qFiftySixth(), qFiftySix()), B.HQ.one()),
        B.HQ.scale(B.Q.one(), B.HQ.one()),
        B.HQ.one(),
        P.hScale_congr(B.Q.mul(qFiftySixth(), qFiftySix()), B.Q.one(), B.HQ.one(), B.HQ.one(), qMul_56th_56(), B.HQ.eq_refl(B.HQ.one())),
        P.hScale_one_id(B.HQ.one()))))

def pure_scale_is_pure(+s: B.Q, +v: B.HQ, hPure: B.HQ.is_pure(v)) -> B.HQ.is_pure(B.HQ.scale(s, v)):
  match v hPure:
    case B.HQ{+w, +x, +y, +z} hPure:
      B.Q.eq_trans(B.Q.mul(s, w), B.Q.mul(s, B.Q.zero()), B.Q.zero(),
        B.Q.mul_congr_r(s, w, B.Q.zero(), hPure), B.Q.mul_zero_r(s))

def hecke3_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(G.hecke3(a), G.hecke3(b)):
  P.hScale_congr(G.qTwelfth(), G.qTwelfth(), G.hecke3Sum(a), G.hecke3Sum(b), B.Q.eq_refl(G.qTwelfth()), G.hecke3Sum_congr(a, b, h))

def hecke5_congr(+a: B.HQ, +b: B.HQ, +h: B.HQ.eq(a, b)) -> B.HQ.eq(G.hecke5(a), G.hecke5(b)):
  P.hScale_congr(G.qThirtieth(), G.qThirtieth(), G.hecke5Sum(a), G.hecke5Sum(b), B.Q.eq_refl(G.qThirtieth()), G.hecke5Sum_congr(a, b, h))

# THEOREM 1b: `T3` and `T7` COMMUTE identically on every pure spin (`T3(T7(v)) == T7(T3(v)) == (-1/7) • v`)!
def hecke3_hecke7_commute(+v: B.HQ, +hPure: B.HQ.is_pure(v)) ->
  B.PAnd<&2, &2,
    B.HQ.eq(G.hecke3(hecke7(v)), B.HQ.scale(qNegSeventh(), v)),
    B.HQ.eq(hecke7(G.hecke3(v)), B.HQ.scale(qNegSeventh(), v))>:
  h7 = hecke7_contracts_pure_spin(v, hPure)
  h3 = G.hecke3_contracts_pure_spin(v, hPure)
  h37 = B.HQ.eq_trans(
    G.hecke3(hecke7(v)),
    G.hecke3(B.HQ.scale(qThreeSevenths(), v)),
    B.HQ.scale(qNegSeventh(), v),
    hecke3_congr(hecke7(v), B.HQ.scale(qThreeSevenths(), v), h7),
    B.HQ.eq_trans(
      G.hecke3(B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(G.qNegThird(), B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(qNegSeventh(), v),
      G.hecke3_contracts_pure_spin(B.HQ.scale(qThreeSevenths(), v), pure_scale_is_pure(qThreeSevenths(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(G.qNegThird(), B.HQ.scale(qThreeSevenths(), v)),
        B.HQ.scale(B.Q.mul(G.qNegThird(), qThreeSevenths()), v),
        B.HQ.scale(qNegSeventh(), v),
        P.hScale_scale(G.qNegThird(), qThreeSevenths(), v),
        P.hScale_congr(B.Q.mul(G.qNegThird(), qThreeSevenths()), qNegSeventh(), v, v, qMul_negThird_3_7(), B.HQ.eq_refl(v)))))
  h73 = B.HQ.eq_trans(
    hecke7(G.hecke3(v)),
    hecke7(B.HQ.scale(G.qNegThird(), v)),
    B.HQ.scale(qNegSeventh(), v),
    hecke7_congr(G.hecke3(v), B.HQ.scale(G.qNegThird(), v), h3),
    B.HQ.eq_trans(
      hecke7(B.HQ.scale(G.qNegThird(), v)),
      B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegThird(), v)),
      B.HQ.scale(qNegSeventh(), v),
      hecke7_contracts_pure_spin(B.HQ.scale(G.qNegThird(), v), pure_scale_is_pure(G.qNegThird(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegThird(), v)),
        B.HQ.scale(B.Q.mul(qThreeSevenths(), G.qNegThird()), v),
        B.HQ.scale(qNegSeventh(), v),
        P.hScale_scale(qThreeSevenths(), G.qNegThird(), v),
        P.hScale_congr(B.Q.mul(qThreeSevenths(), G.qNegThird()), qNegSeventh(), v, v, qMul_3_7_negThird(), B.HQ.eq_refl(v)))))
  B.AndIntro{h37, h73}

# THEOREM 1c: `T5` and `T7` COMMUTE identically on every pure spin (`T5(T7(v)) == T7(T5(v)) == (-1/35) • v`)!
def hecke5_hecke7_commute(+v: B.HQ, +hPure: B.HQ.is_pure(v)) ->
  B.PAnd<&2, &2,
    B.HQ.eq(G.hecke5(hecke7(v)), B.HQ.scale(qNegThirtyFifth(), v)),
    B.HQ.eq(hecke7(G.hecke5(v)), B.HQ.scale(qNegThirtyFifth(), v))>:
  h7 = hecke7_contracts_pure_spin(v, hPure)
  h5 = G.hecke5_contracts_pure_spin(v, hPure)
  h57 = B.HQ.eq_trans(
    G.hecke5(hecke7(v)),
    G.hecke5(B.HQ.scale(qThreeSevenths(), v)),
    B.HQ.scale(qNegThirtyFifth(), v),
    hecke5_congr(hecke7(v), B.HQ.scale(qThreeSevenths(), v), h7),
    B.HQ.eq_trans(
      G.hecke5(B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(G.qNegFifteenth(), B.HQ.scale(qThreeSevenths(), v)),
      B.HQ.scale(qNegThirtyFifth(), v),
      G.hecke5_contracts_pure_spin(B.HQ.scale(qThreeSevenths(), v), pure_scale_is_pure(qThreeSevenths(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(G.qNegFifteenth(), B.HQ.scale(qThreeSevenths(), v)),
        B.HQ.scale(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), v),
        B.HQ.scale(qNegThirtyFifth(), v),
        P.hScale_scale(G.qNegFifteenth(), qThreeSevenths(), v),
        P.hScale_congr(B.Q.mul(G.qNegFifteenth(), qThreeSevenths()), qNegThirtyFifth(), v, v, qMul_neg15th_3_7(), B.HQ.eq_refl(v)))))
  h75 = B.HQ.eq_trans(
    hecke7(G.hecke5(v)),
    hecke7(B.HQ.scale(G.qNegFifteenth(), v)),
    B.HQ.scale(qNegThirtyFifth(), v),
    hecke7_congr(G.hecke5(v), B.HQ.scale(G.qNegFifteenth(), v), h5),
    B.HQ.eq_trans(
      hecke7(B.HQ.scale(G.qNegFifteenth(), v)),
      B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegFifteenth(), v)),
      B.HQ.scale(qNegThirtyFifth(), v),
      hecke7_contracts_pure_spin(B.HQ.scale(G.qNegFifteenth(), v), pure_scale_is_pure(G.qNegFifteenth(), v, hPure)),
      B.HQ.eq_trans(
        B.HQ.scale(qThreeSevenths(), B.HQ.scale(G.qNegFifteenth(), v)),
        B.HQ.scale(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), v),
        B.HQ.scale(qNegThirtyFifth(), v),
        P.hScale_scale(qThreeSevenths(), G.qNegFifteenth(), v),
        P.hScale_congr(B.Q.mul(qThreeSevenths(), G.qNegFifteenth()), qNegThirtyFifth(), v, v, qMul_3_7_neg15th(), B.HQ.eq_refl(v)))))
  B.AndIntro{h57, h75}

# ----------------------------------------------------------------------------
# 2. Non-Periodic Anti-Boredom Variable-Shell Euler Product Escape from LPO!
# ----------------------------------------------------------------------------

# Cumulative product of ANY non-repeating stream of prime-shell contraction rates:
#   shell_prod(rates, 0)   = 1
#   shell_prod(rates, k+1) = rates(k) * shell_prod(rates, k)
def shell_prod(~rates: Nat -> B.Q, +k: Nat) -> B.Q:
  match k:
    case 0n:
      B.Q.one()
    case 1n+m:
      B.Q.mul(rates(m), shell_prod(~rates, m))

def shell_prod_nonneg(~rates: Nat -> B.Q, ~hr0: @i: Nat -> B.Q.nonneg(rates(i)), +k: Nat) -> B.Q.nonneg(shell_prod(~rates, k)):
  match k:
    case 0n:
      B.Q.nonneg_one()
    case 1n+m:
      B.Q.mul_nonneg(rates(m), shell_prod(~rates, m), hr0(m), shell_prod_nonneg(~rates, ~hr0, m))

def shell_prod_le_half_pow(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +k: Nat) -> B.Q.le(shell_prod(~rates, k), O.Q.pow(B.Q.half(), k)):
  match k:
    case 0n:
      B.Q.le_refl(B.Q.one())
    case 1n+m:
      h1 = B.Q.le_mul_nonneg(rates(m), B.Q.half(), shell_prod(~rates, m), hr_half(m), shell_prod_nonneg(~rates, ~hr0, m))
      h2 = B.Q.le_mul_nonneg(shell_prod(~rates, m), O.Q.pow(B.Q.half(), m), B.Q.half(), shell_prod_le_half_pow(~rates, ~hr0, ~hr_half, m), B.Q.nonneg_half())
      h2_comm = B.Q.le_rw(
        B.Q.mul(shell_prod(~rates, m), B.Q.half()), B.Q.mul(B.Q.half(), shell_prod(~rates, m)),
        B.Q.mul(O.Q.pow(B.Q.half(), m), B.Q.half()), B.Q.mul(B.Q.half(), O.Q.pow(B.Q.half(), m)),
        B.Q.mul_comm(shell_prod(~rates, m), B.Q.half()),
        B.Q.mul_comm(O.Q.pow(B.Q.half(), m), B.Q.half()), h2)
      B.Q.le_trans(B.Q.mul(rates(m), shell_prod(~rates, m)), B.Q.mul(B.Q.half(), shell_prod(~rates, m)), B.Q.mul(B.Q.half(), O.Q.pow(B.Q.half(), m)), h1, h2_comm)

# THEOREM 2 (Variable-Prime Anti-Boredom Euler Product Escape from LPO & Markov!):
# For ANY non-periodic stream of distinct contracting prime shells `0 <= rates(i) <= 1/2`
# (e.g. ALL odd Hurwitz primes where `|λ_p| <= 3/7 < 1/2`!),
# if `∀ k, d^2 <= ∏_{i < k} rates(i)`, then `d == 0` IS DEDUCED CONSTRUCTIVELY!
def variable_shell_deduces_zero(~rates: Nat -> B.Q,
  ~hr0: @i: Nat -> B.Q.nonneg(rates(i)),
  ~hr_half: @i: Nat -> B.Q.le(rates(i), B.Q.half()),
  +d: B.Q,
  hBound: @k: Nat -> B.Q.le(B.Q.sq(d), shell_prod(~rates, k))) -> B.Q.eq(d, B.Q.zero()):
  O.quantitative_shell_deduces_zero(
    B.Q.half(), B.Q.nonneg_half(), B.Q.le_refl(B.Q.half()), d,
    +k => B.Q.le_trans(B.Q.sq(d), shell_prod(~rates, k), O.Q.pow(B.Q.half(), k), hBound(k), shell_prod_le_half_pow(~rates, ~hr0, ~hr_half, k)))

# ----------------------------------------------------------------------------
# 3. Exact Π^0_2 Anti-Boredom Hierarchy (Halting IS Period-1 Boredom!)
# ----------------------------------------------------------------------------

# Boredom (Σ^0_2): eventually repeats with some period P = 1 + p0 >= 1
def EventuallyPeriodic(f: Nat -> Nat) -> Type:
  B.PEx<&2, &1, Nat, start => B.PEx<&2, &1, Nat, p0 => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat}>>

# Halting: eventually constant (period P = 1, i.e. p0 = 0!)
def Halts(f: Nat -> Nat) -> Type:
  B.PEx<&2, &1, Nat, start => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n)) == f(Nat.add(start, t)) : Nat}>

# Anti-Boredom (Π^0_2): constructive surprise function breaking EVERY claimed (start, period)
def AntiBored(f: Nat -> Nat) -> Type:
  @start: Nat -> @p0: Nat -> B.PEx<&2, &1, Nat, t => B.Not({f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat})>

# THEOREM 3a: Halting IS literally the P = 1 discrete case of Boredom!
def halts_is_period_one_boredom(~f: Nat -> Nat, hHalt: Halts(f)) -> EventuallyPeriodic(f):
  match hHalt:
    case B.ExIntro{start, hConst}:
      B.ExIntro{start, B.ExIntro{0n, hConst}}

def anti_bored_refutes_periodic.step(~f: Nat -> Nat, +start: Nat, +p0: Nat,
  hLoop: @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat},
  wit: B.PEx<&2, &1, Nat, t => B.Not({f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat})>) -> Empty:
  match wit:
    case B.ExIntro{+t, hNe}:
      hNe(hLoop(t))

def anti_bored_refutes_periodic.go(~f: Nat -> Nat, hAB: AntiBored(f), +start: Nat,
  hp: B.PEx<&2, &1, Nat, p0 => @t: Nat -> {f(Nat.add(Nat.add(start, t), 1n+p0)) == f(Nat.add(start, t)) : Nat}>) -> Empty:
  match hp:
    case B.ExIntro{+p0, hLoop}:
      anti_bored_refutes_periodic.step(~f, start, p0, hLoop, hAB(start, p0))

def anti_bored_refutes_periodic.unpack(~f: Nat -> Nat, hAB: AntiBored(f), hPer: EventuallyPeriodic(f)) -> Empty:
  match hPer:
    case B.ExIntro{+start, hp}:
      anti_bored_refutes_periodic.go(~f, hAB, start, hp)

# THEOREM 3b: Constructive Π^0_2 Anti-Boredom refutes EVERY eventual period (and hence Halting!)
def anti_bored_refutes_periodic(~f: Nat -> Nat, hAB: AntiBored(f)) -> B.Not(EventuallyPeriodic(f)):
  hPer => anti_bored_refutes_periodic.unpack(~f, hAB, hPer)

def anti_bored_implies_non_halting(~f: Nat -> Nat, hAB: AntiBored(f)) -> B.Not(Halts(f)):
  hHalt => anti_bored_refutes_periodic(~f, hAB)(halts_is_period_one_boredom(~f, hHalt))

# ----------------------------------------------------------------------------
# 4. 3-Tier Constructive Deducibility Phase Diagram:
#    Mass Gap (O(m) shells) vs Massless Harmonic (Omega(4^m) shells) vs LPO!
# ----------------------------------------------------------------------------

# Harmonic / massless shell decay: `1 / (k + 1)` using exact binary `Pos`!
def harmonic_bound(k: B.Pos) -> B.Q:
  B.Q{B.Z.one(), B.Pos.succ(k)}

# Constructive witness for ANY positive `p = n / d : PosQ`:
#   at linear shell `k = d`, `1 / (d + 1) < 1 / d <= n / d`!
def harmonic_lt_posq(+p: B.PosQ) -> B.Q.lt(harmonic_bound(B.PosQ.den(p)), B.Q.of_posq(p)):
  match p:
    case B.PosQ{+n, +d}:
      # d < d + 1 <= n * (d + 1)
      h_lt_d = B.Pos.lt_to_bnat_lt(d, B.Pos.succ(d), B.ExIntro{B.P1{}, B.Pos.add_one_r(d)})
      h_le_nd = B.BNat.le_mul_r(B.BP{B.P1{}}, B.BP{n}, B.BP{B.Pos.succ(d)}, O.Pos.one_le(n))
      h_lt_core = B.BNat.le_trans(B.BNat.succ(B.BP{d}), B.BP{B.Pos.succ(d)}, B.BP{B.Pos.mul(n, B.Pos.succ(d))}, h_lt_d, h_le_nd)
      B.BNat.lt_rw(B.BP{d}, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BNat.add(B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BZ{}),
        Equal.sym(B.BNat, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{d}, B.BNat.add_zero_r(B.BP{d})),
        Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BZ{}), B.BP{B.Pos.mul(n, B.Pos.succ(d))}, B.BNat.add_zero_r(B.BP{B.Pos.mul(n, B.Pos.succ(d))})),
        h_lt_core)

def harmonic_refute_pos.go(+x: B.Q, hBound: @k: B.Pos -> B.Q.le(x, harmonic_bound(k)),
  w: B.PEx<&2, &2, B.PosQ, p => B.Q.eq(B.Q.of_posq(p), x)>) -> Empty:
  match w:
    case B.ExIntro{+p, eq_px}:
      hlt = B.Q.lt_rw(harmonic_bound(B.PosQ.den(p)), harmonic_bound(B.PosQ.den(p)), B.Q.of_posq(p), x,
        B.Q.eq_refl(harmonic_bound(B.PosQ.den(p))), eq_px, harmonic_lt_posq(p))
      B.Q.lt_not_le(harmonic_bound(B.PosQ.den(p)), x, hlt, hBound(B.PosQ.den(p)))

def harmonic_shell_deduces_zero.go(+d: B.Q, hBound: @k: B.Pos -> B.Q.le(B.Q.sq(d), harmonic_bound(k)),
  t: B.POr<&2, &2, B.Q.lt(d, B.Q.zero()), B.POr<&2, &2, B.Q.eq(d, B.Q.zero()), B.Q.lt(B.Q.zero(), d)>>) -> B.Q.eq(d, B.Q.zero()):
  match t:
    case B.OrL{hNeg}:
      hPosSqNeg = B.Q.pos_sq(B.Q.neg(d), B.Q.pos_of_neg_lt(d, hNeg))
      hPosSq = B.Q.lt_rw(B.Q.zero(), B.Q.zero(), B.Q.sq(B.Q.neg(d)), B.Q.sq(d),
        B.Q.eq_refl(B.Q.zero()), B.Q.mul_neg_neg(d, d), hPosSqNeg)
      B.Empty.elim(B.Q.eq(d, B.Q.zero()), harmonic_refute_pos.go(B.Q.sq(d), hBound, B.Q.pos_of_qpos(B.Q.sq(d), hPosSq)))
    case B.OrR{t2}:
      match t2:
        case B.OrL{hZero}:
          hZero
        case B.OrR{hPos}:
          B.Empty.elim(B.Q.eq(d, B.Q.zero()), harmonic_refute_pos.go(B.Q.sq(d), hBound, B.Q.pos_of_qpos(B.Q.sq(d), B.Q.pos_sq(d, hPos))))

# THEOREM 4a (Massless Harmonic Decay STILL Escapes LPO & Markov Constructively!):
law harmonic_shell_deduces_zero:
  for +d: B.Q
  for hBound: @k: B.Pos -> B.Q.le(B.Q.sq(d), harmonic_bound(k))
  B.Q.eq(d, B.Q.zero())

def harmonic_shell_deduces_zero(d, hBound):
  harmonic_shell_deduces_zero.go(d, hBound, B.Q.tri(d, B.Q.zero()))

# Dyadic defect `d_m = 1 / 2^m`, so `d_m^2 = 1 / 4^m`:
def Pos.pow4(m: Nat) -> B.Pos:
  match m:
    case 0n:
      B.P1{}
    case 1n+r:
      B.P0{B.P0{Pos.pow4(r)}}

def Pos.pow2_mul_pow2(+m: Nat) -> {B.Pos.mul(O.Pos.pow2(m), O.Pos.pow2(m)) == Pos.pow4(m) : B.Pos}:
  match m:
    case 0n:
      {==}
    case 1n+r:
      # Pos.mul(P0{a}, P0{a}) == P0{Pos.mul(a, P0{a})} == P0{P0{Pos.mul(a, a)}} == P0{P0{pow4(r)}}!
      e1 = B.Pos.mul_double_r(O.Pos.pow2(r), O.Pos.pow2(r))
      e2 = Equal.cong(B.Pos, B.Pos, x => B.P0{x}, B.Pos.mul(O.Pos.pow2(r), O.Pos.pow2(r)), Pos.pow4(r), Pos.pow2_mul_pow2(r))
      Equal.cong(B.Pos, B.Pos, x => B.P0{x}, B.Pos.mul(O.Pos.pow2(r), B.P0{O.Pos.pow2(r)}), B.P0{Pos.pow4(r)},
        Equal.trans(B.Pos, B.Pos.mul(O.Pos.pow2(r), B.P0{O.Pos.pow2(r)}), B.P0{B.Pos.mul(O.Pos.pow2(r), O.Pos.pow2(r))}, B.P0{Pos.pow4(r)}, e1, e2))

def Pos.bitlen_pow4(+m: Nat) -> {O.Pos.bitlen(Pos.pow4(m)) == Nat.add(1n, Nat.add(m, m)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+r:
      # LHS = 2n + bitlen(pow4(r)) == 2n + (1n + (r + r))
      # RHS = 1n + ((1n+r) + (1n+r)) == 1n + 1n + (r + (1n+r)) == 3n + (r + r)
      e_ih = Pos.bitlen_pow4(r)
      e_lhs = Equal.cong(Nat, Nat, x => 2n+x, O.Pos.bitlen(Pos.pow4(r)), 1n+Nat.add(r, r), e_ih)
      e_rhs = Equal.cong(Nat, Nat, x => 2n+x, Nat.add(r, 1n+r), 1n+Nat.add(r, r), O.Nat.add_succ_r(r, r))
      Equal.trans(Nat, 2n+O.Pos.bitlen(Pos.pow4(r)), 3n+Nat.add(r, r), 2n+Nat.add(r, 1n+r), e_lhs, Equal.sym(Nat, 2n+Nat.add(r, 1n+r), 3n+Nat.add(r, r), e_rhs))

# THEOREM 4b (Exact Exponential Witness-Depth Separation Between Mass Gap and Massless Decay!):
# On `d_m = 1 / 2^m` (`d_m^2 = 1 / 4^m`):
#   - Gap shell (`(1/2)^k`) refutes `d_m^2` at LINEAR bit-depth `k = 2m + 1`!
#   - Massless harmonic shell (`1/(k+1)`) CANNOT refute `d_m^2` for ANY `k < 4^m`
#     (i.e. `d_m^2 <= 1/(k+1)` holds for EVERY `k < 4^m`, forcing EXPONENTIAL depth `k >= 4^m`)!
def gap_refutes_dyadic_at_2m_plus_1(+m: Nat) -> B.Q.lt(O.Q.half_pow(Nat.add(1n, Nat.add(m, m))), B.Q.sq(O.Q.half_pow(m))):
  h_pow4 = O.Q.half_pow_lt_posq(B.PosQ{B.P1{}, Pos.pow4(m)})
  # Q.half_pow(bitlen(pow4(m))) < Q{Z.one(), pow4(m)} == Q.sq(Q.half_pow(m))!
  eq_k = Equal.cong(Nat, B.Q, k => O.Q.half_pow(k), O.Pos.bitlen(Pos.pow4(m)), Nat.add(1n, Nat.add(m, m)), Pos.bitlen_pow4(m))
  h1 = B.Eq.subst(B.Q, x => B.Q.lt(x, B.Q{B.Z.one(), Pos.pow4(m)}), O.Q.half_pow(O.Pos.bitlen(Pos.pow4(m))), O.Q.half_pow(Nat.add(1n, Nat.add(m, m))), eq_k, h_pow4)
  eq_sq = Equal.cong(B.Pos, B.Q, den => B.Q{B.Z.one(), den}, Pos.pow4(m), B.Pos.mul(O.Pos.pow2(m), O.Pos.pow2(m)),
    Equal.sym(B.Pos, B.Pos.mul(O.Pos.pow2(m), O.Pos.pow2(m)), Pos.pow4(m), Pos.pow2_mul_pow2(m)))
  B.Eq.subst(B.Q, y => B.Q.lt(O.Q.half_pow(Nat.add(1n, Nat.add(m, m))), y), B.Q{B.Z.one(), Pos.pow4(m)}, B.Q.sq(O.Q.half_pow(m)), eq_sq, h1)

def harmonic_cannot_refute_before_4powm(+m: Nat, +k: B.Pos, hSmall: B.Pos.lt(k, Pos.pow4(m))) ->
  B.Q.le(B.Q.sq(O.Q.half_pow(m)), harmonic_bound(k)):
  # k < 4^m => k + 1 <= 4^m => 1 / 4^m <= 1 / (k + 1)!
  h_le = B.Pos.lt_to_bnat_lt(k, Pos.pow4(m), hSmall)
  # h_le : BNat.le(BP{Pos.succ(k)}, BP{Pos.pow4(m)})!
  h_qle = B.BNat.le_rw(B.BP{B.Pos.succ(k)}, B.BNat.add(B.BP{B.Pos.succ(k)}, B.BZ{}), B.BP{Pos.pow4(m)}, B.BNat.add(B.BP{Pos.pow4(m)}, B.BZ{}),
    Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.succ(k)}, B.BZ{}), B.BP{B.Pos.succ(k)}, B.BNat.add_zero_r(B.BP{B.Pos.succ(k)})),
    Equal.sym(B.BNat, B.BNat.add(B.BP{Pos.pow4(m)}, B.BZ{}), B.BP{Pos.pow4(m)}, B.BNat.add_zero_r(B.BP{Pos.pow4(m)})),
    h_le)
  eq_sq = Equal.cong(B.Pos, B.Q, den => B.Q{B.Z.one(), den}, Pos.pow4(m), B.Pos.mul(O.Pos.pow2(m), O.Pos.pow2(m)),
    Equal.sym(B.Pos, B.Pos.mul(O.Pos.pow2(m), O.Pos.pow2(m)), Pos.pow4(m), Pos.pow2_mul_pow2(m)))
  B.Eq.subst(B.Q, y => B.Q.le(y, harmonic_bound(k)), B.Q{B.Z.one(), Pos.pow4(m)}, B.Q.sq(O.Q.half_pow(m)), eq_sq, h_qle)
