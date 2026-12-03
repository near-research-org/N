import Base
import ./rationals.bend as B
import ./polynomials.bend as R
import ./naturals.bend as N

# ============================================================================
# Theory of N (`ToN`) - Category Island: Multi-Scale Renormalization Towers,
# Constructive Barrier 3 & Universal `LadderBridge` Interface
# (`categories/scales.bend`)
#
# Built directly on `Base`, `categories/rationals.bend`,
# `categories/polynomials.bend`, and `categories/naturals.bend` in 100% pure
# constructive Bend 2: ZERO axioms, ZERO Classical, ZERO `?TODO`, ZERO
# `@unsafe`, mandatory termination.
#
# Provides:
#   1. `ScaleTower`: Multi-scale renormalization tower (`gap : Nat -> B.Q`,
#      non-negativity `gap(k) >= 0`, coarse-graining monotonicity
#      `gap(k + 1) <= gap(k)`), plus multi-step monotonicity and cutoff shifts.
#   2. `HasAllFiniteGaps` vs `HasUniformContinuumGap`, universal forward
#      implication (`uniform_continuum_gap_implies_all_finite_gaps`), and
#      UV-cutoff tail equivalence (`tail_continuum_gap_implies_full_continuum_gap`).
#   3. Constructive Archimedean Decay (`pos_to_nat`, `unit_frac(k) = 1/(k+2)`,
#      `unit_frac_pos`, `unit_frac_noninc`, `archimedean_unit_frac_lt`).
#   4. Constructive Barrier 3 (`vanishingGapTower`,
#      `vanishingGapTower_has_all_finite_gaps`,
#      `vanishingGapTower_no_continuum_gap`,
#      `barrier3_finite_gaps_do_not_imply_continuum_gap`,
#      `barrier3_refutes_implication`):
#      strictly positive finite gaps at EVERY scale `k : Nat` do NOT imply a
#      uniform positive continuum gap.
#   5. Universal Constant-Gap Witness (`constantGapTower`,
#      `constantGapTower_has_continuum_gap`, `continuum_gap_non_vacuous`):
#      proves non-vacuity of `HasUniformContinuumGap`.
#   6. Universal `LadderBridge<Hyp, Top, Target>` conjecture interface
#      (`ladder_compose`, `ladder_trans`, `ladder_id`, `ladder_map_hyp`,
#      `ladder_map_target`, `continuum_to_scale_pos_bridge`).
# ============================================================================

# ----------------------------------------------------------------------------
# 1. Multi-Scale Renormalization Tower (`ScaleTower`)
# ----------------------------------------------------------------------------

type ScaleTower is Type:
  ScaleTower{
    gap: Nat -> B.Q,
    gap_nonneg: @k: Nat -> B.Q.nonneg(gap(k)),
    coarse_noninc: @k: Nat -> B.Q.le(gap(1n+k), gap(k))
  }

def ScaleTower.gap(T: ScaleTower, k: Nat) -> B.Q:
  ScaleTower{gap, _, _} = T
  gap(k)

def ScaleTower.gap_nonneg(T: ScaleTower, +k: Nat) -> B.Q.nonneg(ScaleTower.gap(T, k)):
  ScaleTower{_, gap_nonneg, _} = T
  gap_nonneg(k)

def ScaleTower.coarse_noninc(T: ScaleTower, +k: Nat) -> B.Q.le(ScaleTower.gap(T, 1n+k), ScaleTower.gap(T, k)):
  ScaleTower{_, _, coarse_noninc} = T
  coarse_noninc(k)

# Multi-step coarse-graining monotonicity: `gap(k + m) <= gap(k)` for all `k, m : Nat`.
def ScaleTower.coarse_noninc_steps(~T: ScaleTower, +k: Nat, +m: Nat) ->
  B.Q.le(ScaleTower.gap(T, Nat.add(k, m)), ScaleTower.gap(T, k)):
  match m:
    case 0n:
      %Equal.sym(Nat, Nat.add(k, 0n), k, N.nat_add_zero_r(k)) : B.Q.le(ScaleTower.gap(T, _), ScaleTower.gap(T, k))
      B.Q.le_refl(ScaleTower.gap(T, k))
    case 1n+m1:
      %Equal.sym(Nat, Nat.add(k, 1n+m1), 1n+Nat.add(k, m1), N.nat_add_succ_r(k, m1)) : B.Q.le(ScaleTower.gap(T, _), ScaleTower.gap(T, k))
      B.Q.le_trans(
        ScaleTower.gap(T, 1n+Nat.add(k, m1)),
        ScaleTower.gap(T, Nat.add(k, m1)),
        ScaleTower.gap(T, k),
        ScaleTower.coarse_noninc(T, Nat.add(k, m1)),
        ScaleTower.coarse_noninc_steps(~T, k, m1))

# Every scale `k` is bounded above by the base scale `0n`: `gap(k) <= gap(0n)`.
def ScaleTower.gap_le_zero(~T: ScaleTower, +k: Nat) ->
  B.Q.le(ScaleTower.gap(T, k), ScaleTower.gap(T, 0n)):
  ScaleTower.coarse_noninc_steps(~T, 0n, k)

# Scale-shifted renormalization tower `T_offset(k) = T(offset + k)`.
def scale_shift_tower.coarse(~T: ScaleTower, +offset: Nat, +k: Nat) ->
  B.Q.le(ScaleTower.gap(T, Nat.add(offset, 1n+k)), ScaleTower.gap(T, Nat.add(offset, k))):
  %Equal.sym(Nat, Nat.add(offset, 1n+k), 1n+Nat.add(offset, k), N.nat_add_succ_r(offset, k)) : B.Q.le(ScaleTower.gap(T, _), ScaleTower.gap(T, Nat.add(offset, k)))
  ScaleTower.coarse_noninc(T, Nat.add(offset, k))

def scale_shift_tower(~T: ScaleTower, +offset: Nat) -> ScaleTower:
  ScaleTower{
    k => ScaleTower.gap(T, Nat.add(offset, k)),
    +k => ScaleTower.gap_nonneg(T, Nat.add(offset, k)),
    +k => scale_shift_tower.coarse(~T, offset, k)
  }

# ----------------------------------------------------------------------------
# 2. Finite Gaps vs Uniform Continuum Gap
# ----------------------------------------------------------------------------

def HasAllFiniteGaps(T: ScaleTower) -> Type:
  @k: Nat -> B.Q.pos(ScaleTower.gap(T, k))

def HasUniformContinuumGap(T: ScaleTower) -> Type:
  B.PEx<&2, &0, B.PosQ, mu0 => @k: Nat -> B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, k))>

# Universal forward direction: a uniform continuum gap implies strictly positive
# finite gaps at every scale `k : Nat`.
def uniform_continuum_gap_implies_all_finite_gaps.at(
  ~T: ScaleTower,
  +mu0: B.PosQ,
  hBound: @k: Nat -> B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, k)),
  +k: Nat
) -> B.Q.pos(ScaleTower.gap(T, k)):
  B.Q.lt_le_trans(
    B.Q.zero(),
    B.Q.of_posq(mu0),
    ScaleTower.gap(T, k),
    B.PosQ.q_pos(mu0),
    hBound(k))

def uniform_continuum_gap_implies_all_finite_gaps(
  ~T: ScaleTower,
  h: HasUniformContinuumGap(T)
) -> HasAllFiniteGaps(T):
  match h:
    case B.ExIntro{+mu0, hBound}:
      +k => uniform_continuum_gap_implies_all_finite_gaps.at(~T, mu0, hBound, k)

# Renormalization UV-cutoff tail theorem:
# Because `T` is monotonically non-increasing under coarse-graining, a uniform
# positive gap past ANY finite cutoff `offset : Nat` implies the SAME uniform
# continuum gap across ALL scales `k : Nat`!
def tail_continuum_gap_implies_full_continuum_gap.at(
  ~T: ScaleTower,
  +offset: Nat,
  +mu0: B.PosQ,
  hTail: @k: Nat -> B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, Nat.add(offset, k))),
  +j: Nat,
  cmp: B.POr<&2, &2, N.NatLe(j, offset), N.NatLe(offset, j)>
) -> B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, j)):
  match cmp:
    case B.OrL{B.ExIntro{+d, hd}}:
      +h0 = hTail(0n)
      +hOff = B.Eq.subst(Nat, t => B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, t)),
        Nat.add(offset, 0n), offset, N.nat_add_zero_r(offset), h0)
      +hJd = B.Eq.subst(Nat, t => B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, t)),
        offset, Nat.add(j, d), Equal.sym(Nat, Nat.add(j, d), offset, hd), hOff)
      B.Q.le_trans(
        B.Q.of_posq(mu0),
        ScaleTower.gap(T, Nat.add(j, d)),
        ScaleTower.gap(T, j),
        hJd,
        ScaleTower.coarse_noninc_steps(~T, j, d))
    case B.OrR{B.ExIntro{+d, hd}}:
      B.Eq.subst(Nat, t => B.Q.le(B.Q.of_posq(mu0), ScaleTower.gap(T, t)),
        Nat.add(offset, d), j, hd, hTail(d))

def tail_continuum_gap_implies_full_continuum_gap(
  ~T: ScaleTower,
  +offset: Nat,
  hTail: HasUniformContinuumGap(scale_shift_tower(~T, offset))
) -> HasUniformContinuumGap(T):
  match hTail:
    case B.ExIntro{+mu0, hBound}:
      B.ExIntro{
        mu0,
        +j => tail_continuum_gap_implies_full_continuum_gap.at(~T, offset, mu0, hBound, j, N.nat_le_total(j, offset))
      }

# ----------------------------------------------------------------------------
# 3. Constructive Archimedean Decay Helper (`unit_frac(k) = 1 / (k + 2)`)
# ----------------------------------------------------------------------------

# Exact binary-positive to `Nat` conversion:
# `pos_to_nat_pred(p) = p - 1`, `pos_to_nat(p) = p` (as a `Nat >= 1`).
def pos_to_nat_pred(p: B.Pos) -> Nat:
  match p:
    case B.P1{}:
      0n
    case B.P0{q}:
      +m = pos_to_nat_pred(q)
      1n+Nat.add(m, m)
    case B.PI{q}:
      +m = pos_to_nat_pred(q)
      2n+Nat.add(m, m)

def pos_to_nat(p: B.Pos) -> Nat:
  1n+pos_to_nat_pred(p)

def pos_add_self(p: B.Pos) -> {B.Pos.add(p, p) == B.P0{p} : B.Pos}:
  match p:
    case B.P1{}:
      {==}
    case B.P0{q}:
      Equal.cong(B.Pos, B.Pos, t => B.P0{t}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))
    case B.PI{q}:
      Equal.cong(B.Pos, B.Pos, t => B.P0{B.Pos.succ(t)}, B.Pos.add(q, q), B.P0{q}, pos_add_self(q))

# Round-trip identity: `B.Pos.of_nat_succ(pos_to_nat_pred(p)) == p`.
def pos_of_nat_succ_pred.double(
  +q: B.Pos,
  +ih: {B.Pos.of_nat_succ(pos_to_nat_pred(q)) == q : B.Pos}
) -> {B.Pos.of_nat_succ(1n+Nat.add(pos_to_nat_pred(q), pos_to_nat_pred(q))) == B.P0{q} : B.Pos}:
  +m = pos_to_nat_pred(q)
  +e1 = Equal.cong(Nat, B.Pos, B.Pos.of_nat_succ, 1n+Nat.add(m, m), Nat.add(m, 1n+m),
    Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), N.nat_add_succ_r(m, m)))
  +e2 = N.pos_of_nat_succ_add(m, m)
  +e3 = Equal.trans(B.Pos,
    B.Pos.add(B.Pos.of_nat_succ(m), B.Pos.of_nat_succ(m)),
    B.Pos.add(q, B.Pos.of_nat_succ(m)),
    B.Pos.add(q, q),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.add(t, B.Pos.of_nat_succ(m)), B.Pos.of_nat_succ(m), q, ih),
    Equal.cong(B.Pos, B.Pos, t => B.Pos.add(q, t), B.Pos.of_nat_succ(m), q, ih))
  Equal.trans(B.Pos,
    B.Pos.of_nat_succ(1n+Nat.add(m, m)),
    B.Pos.of_nat_succ(Nat.add(m, 1n+m)),
    B.P0{q},
    e1,
    Equal.trans(B.Pos,
      B.Pos.of_nat_succ(Nat.add(m, 1n+m)),
      B.Pos.add(B.Pos.of_nat_succ(m), B.Pos.of_nat_succ(m)),
      B.P0{q},
      e2,
      Equal.trans(B.Pos,
        B.Pos.add(B.Pos.of_nat_succ(m), B.Pos.of_nat_succ(m)),
        B.Pos.add(q, q),
        B.P0{q},
        e3,
        pos_add_self(q))))

def pos_of_nat_succ_pred(+p: B.Pos) -> {B.Pos.of_nat_succ(pos_to_nat_pred(p)) == p : B.Pos}:
  match p:
    case B.P1{}:
      {==}
    case B.P0{q}:
      pos_of_nat_succ_pred.double(q, pos_of_nat_succ_pred(q))
    case B.PI{q}:
      +m = pos_to_nat_pred(q)
      Equal.cong(B.Pos, B.Pos, B.Pos.succ,
        B.Pos.of_nat_succ(1n+Nat.add(m, m)),
        B.P0{q},
        pos_of_nat_succ_pred.double(q, pos_of_nat_succ_pred(q)))

# Denominator identity at witness scale `k = pos_to_nat(den)`:
# `B.Pos.of_nat_succ(1n + pos_to_nat(den)) == den + 2`.
def pos_of_nat_succ_to_nat(+den: B.Pos) ->
  {B.Pos.of_nat_succ(1n+pos_to_nat(den)) == B.Pos.succ(B.Pos.succ(den)) : B.Pos}:
  Equal.cong(B.Pos, B.Pos, t => B.Pos.succ(B.Pos.succ(t)),
    B.Pos.of_nat_succ(pos_to_nat_pred(den)),
    den,
    pos_of_nat_succ_pred(den))

# Canonical Archimedean unit fraction sequence: `unit_frac(k) = 1 / (k + 2)`.
def unit_frac(+k: Nat) -> B.Q:
  B.Q{B.Z.one(), B.Pos.of_nat_succ(1n+k)}

def unit_frac_pos(+k: Nat) -> B.Q.pos(unit_frac(k)):
  B.PosQ.q_pos(B.PosQ{B.P1{}, B.Pos.of_nat_succ(1n+k)})

def unit_frac_nonneg(+k: Nat) -> B.Q.nonneg(unit_frac(k)):
  B.Q.le_of_lt(B.Q.zero(), unit_frac(k), unit_frac_pos(k))

# Strict monotonicity: `1 / (k + 3) < 1 / (k + 2)` for every `k : Nat`.
def unit_frac_strict_dec(+k: Nat) -> B.Q.lt(unit_frac(1n+k), unit_frac(k)):
  +d = B.Pos.of_nat_succ(1n+k)
  +hLt = B.BNat.le_refl(B.BP{B.Pos.succ(d)})
  B.BNat.lt_rw(
    B.BP{d}, B.BNat.add(B.BP{d}, B.BZ{}),
    B.BP{B.Pos.succ(d)}, B.BNat.add(B.BP{B.Pos.succ(d)}, B.BZ{}),
    Equal.sym(B.BNat, B.BNat.add(B.BP{d}, B.BZ{}), B.BP{d}, B.BNat.add_zero_r(B.BP{d})),
    Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.succ(d)}, B.BZ{}), B.BP{B.Pos.succ(d)}, B.BNat.add_zero_r(B.BP{B.Pos.succ(d)})),
    hLt)

# Weak coarse-graining monotonicity: `1 / (k + 3) <= 1 / (k + 2)` for every `k : Nat`.
def unit_frac_noninc(+k: Nat) -> B.Q.le(unit_frac(1n+k), unit_frac(k)):
  B.Q.le_of_lt(unit_frac(1n+k), unit_frac(k), unit_frac_strict_dec(k))

# Exact cross-multiplied strict inequality: `1 / (den + 2) < num / den`
# because `den < den + 2 <= num * (den + 2)` for ALL `num, den : B.Pos`.
def unit_frac_lt_posq_succ2(+num: B.Pos, +den: B.Pos) ->
  B.Q.lt(B.Q{B.Z.one(), B.Pos.succ(B.Pos.succ(den))}, B.Q.of_posq(B.PosQ{num, den})):
  +d2 = B.Pos.succ(B.Pos.succ(den))
  +hStep1 = {B.ExIntro{B.BP{B.P1{}}, Equal.cong(B.Pos, B.BNat, t => B.BP{t}, B.Pos.add(B.Pos.succ(den), B.P1{}), d2, B.Pos.add_one_r(B.Pos.succ(den)))} : B.BNat.le(B.BP{B.Pos.succ(den)}, B.BP{d2})}
  +hStep2 = B.BNat.le_mul_r(B.BP{B.P1{}}, B.BP{num}, B.BP{d2}, B.Pos.lt_to_bnat_lt.zero(num))
  +hLt = B.BNat.le_trans(B.BP{B.Pos.succ(den)}, B.BP{d2}, B.BP{B.Pos.mul(num, d2)}, hStep1, hStep2)
  B.BNat.lt_rw(
    B.BP{den}, B.BNat.add(B.BP{den}, B.BZ{}),
    B.BP{B.Pos.mul(num, d2)}, B.BNat.add(B.BP{B.Pos.mul(num, d2)}, B.BZ{}),
    Equal.sym(B.BNat, B.BNat.add(B.BP{den}, B.BZ{}), B.BP{den}, B.BNat.add_zero_r(B.BP{den})),
    Equal.sym(B.BNat, B.BNat.add(B.BP{B.Pos.mul(num, d2)}, B.BZ{}), B.BP{B.Pos.mul(num, d2)}, B.BNat.add_zero_r(B.BP{B.Pos.mul(num, d2)})),
    hLt)

# CONSTRUCTIVE ARCHIMEDEAN DECAY:
# For ANY positive rational `p = num / den > 0`, choosing `k = pos_to_nat(den)`
# explicitly witnesses `unit_frac(k) = 1 / (den + 2) < num / den = p`.
def archimedean_unit_frac_lt(+p: B.PosQ) ->
  B.PEx<&2, &2, Nat, k => B.Q.lt(unit_frac(k), B.Q.of_posq(p))>:
  match p:
    case B.PosQ{+num, +den}:
      +k = pos_to_nat(den)
      +h = B.Eq.subst(
        B.Pos,
        d => B.Q.lt(B.Q{B.Z.one(), d}, B.Q.of_posq(B.PosQ{num, den})),
        B.Pos.succ(B.Pos.succ(den)),
        B.Pos.of_nat_succ(1n+k),
        Equal.sym(B.Pos, B.Pos.of_nat_succ(1n+k), B.Pos.succ(B.Pos.succ(den)), pos_of_nat_succ_to_nat(den)),
        unit_frac_lt_posq_succ2(num, den))
      B.ExIntro{k, h}

# ----------------------------------------------------------------------------
# 4. CONSTRUCTIVE BARRIER 3: Finite Gaps Do Not Imply Continuum Gap
# ----------------------------------------------------------------------------

# Explicit vanishing-gap renormalization tower with `gap(k) = 1 / (k + 2)`.
def vanishingGapTower() -> ScaleTower:
  ScaleTower{
    +k => unit_frac(k),
    +k => unit_frac_nonneg(k),
    +k => unit_frac_noninc(k)
  }

def vanishingGapTower_has_all_finite_gaps() -> HasAllFiniteGaps(vanishingGapTower()):
  +k => unit_frac_pos(k)

def vanishingGapTower_no_continuum_gap.refute(
  +mu0: B.PosQ,
  hBound: @k: Nat -> B.Q.le(B.Q.of_posq(mu0), unit_frac(k)),
  wit: B.PEx<&2, &2, Nat, k => B.Q.lt(unit_frac(k), B.Q.of_posq(mu0))>
) -> Empty:
  match wit:
    case B.ExIntro{+k, hlt}:
      B.Q.lt_not_le(unit_frac(k), B.Q.of_posq(mu0), hlt, hBound(k))

def vanishingGapTower_no_continuum_gap.go(
  h: HasUniformContinuumGap(vanishingGapTower())
) -> Empty:
  match h:
    case B.ExIntro{+mu0, hBound}:
      vanishingGapTower_no_continuum_gap.refute(mu0, hBound, archimedean_unit_frac_lt(mu0))

def vanishingGapTower_no_continuum_gap() -> B.Not(HasUniformContinuumGap(vanishingGapTower())):
  h => vanishingGapTower_no_continuum_gap.go(h)

# THEOREM (CONSTRUCTIVE BARRIER 3):
# There constructively exists a valid monotonically non-increasing `ScaleTower`
# that has a strictly positive finite gap at EVERY scale `k : Nat`, yet admits
# NO uniform positive continuum gap `mu0 > 0`!
def barrier3_finite_gaps_do_not_imply_continuum_gap() ->
  B.PEx<&0, &0, ScaleTower,
    T => B.PAnd<&0, &0, HasAllFiniteGaps(T), B.Not(HasUniformContinuumGap(T))>>:
  B.ExIntro{
    vanishingGapTower(),
    B.AndIntro{
      vanishingGapTower_has_all_finite_gaps(),
      vanishingGapTower_no_continuum_gap()
    }
  }

# Direct refutation of the invalid naive continuum-limit leap
# `(@T: ScaleTower -> HasAllFiniteGaps(T) -> HasUniformContinuumGap(T)) -> Empty`.
def barrier3_refutes_implication(
  hImp: @T: ScaleTower -> HasAllFiniteGaps(T) -> HasUniformContinuumGap(T)
) -> Empty:
  vanishingGapTower_no_continuum_gap()(
    hImp(vanishingGapTower(), vanishingGapTower_has_all_finite_gaps()))

# ----------------------------------------------------------------------------
# 5. Universal Constant-Gap Witness (Non-Vacuity of `HasUniformContinuumGap`)
# ----------------------------------------------------------------------------

def constantGapTower(+mu0: B.PosQ) -> ScaleTower:
  ScaleTower{
    +_ => B.Q.of_posq(mu0),
    +_ => B.PosQ.q_nonneg(mu0),
    +_ => B.Q.le_refl(B.Q.of_posq(mu0))
  }

def constantGapTower_has_continuum_gap(+mu0: B.PosQ) ->
  HasUniformContinuumGap(constantGapTower(mu0)):
  B.ExIntro{mu0, +_ => B.Q.le_refl(B.Q.of_posq(mu0))}

def constantGapTower_has_all_finite_gaps(+mu0: B.PosQ) ->
  HasAllFiniteGaps(constantGapTower(mu0)):
  +_ => B.PosQ.q_pos(mu0)

def continuum_gap_non_vacuous() ->
  B.PEx<&0, &0, ScaleTower, T => HasUniformContinuumGap(T)>:
  B.ExIntro{constantGapTower(B.PosQ.one()), constantGapTower_has_continuum_gap(B.PosQ.one())}

# ----------------------------------------------------------------------------
# 6. Universal `LadderBridge` Conjecture Interface
# ----------------------------------------------------------------------------

type LadderBridge<-Hyp: Type, -Top: Type, -Target: Type> is Type:
  LadderBridge{
    hyp_implies_top: Hyp -> Top,
    top_implies_target: Top -> Target
  }

def LadderBridge.hyp_implies_top(
  -Hyp: Type,
  -Top: Type,
  -Target: Type,
  br: LadderBridge<Hyp, Top, Target>,
  h: Hyp
) -> Top:
  LadderBridge{hyp_implies_top, _} = br
  hyp_implies_top(h)

def LadderBridge.top_implies_target(
  -Hyp: Type,
  -Top: Type,
  -Target: Type,
  br: LadderBridge<Hyp, Top, Target>,
  t: Top
) -> Target:
  LadderBridge{_, top_implies_target} = br
  top_implies_target(t)

# Collapse a 3-rung bridge `Hyp -> Top -> Target` into a direct proof `Hyp -> Target`.
def ladder_compose(
  -Hyp: Type,
  -Top: Type,
  -Target: Type,
  br: LadderBridge<Hyp, Top, Target>
) -> Hyp -> Target:
  LadderBridge{hyp_implies_top, top_implies_target} = br
  h => top_implies_target(hyp_implies_top(h))

# Chain two consecutive ladder bridges:
# `(Hyp -> Top1 -> Mid)` and `(Mid -> Top2 -> Target)` yields `(Hyp -> Mid -> Target)`.
def ladder_trans(
  -Hyp: Type,
  -Top1: Type,
  -Mid: Type,
  -Top2: Type,
  -Target: Type,
  br1: LadderBridge<Hyp, Top1, Mid>,
  br2: LadderBridge<Mid, Top2, Target>
) -> LadderBridge<Hyp, Mid, Target>:
  LadderBridge{f1, g1} = br1
  LadderBridge{f2, g2} = br2
  LadderBridge{
    h => g1(f1(h)),
    m => g2(f2(m))
  }

# Identity bridge and functorial pre/post-composition helpers.
def ladder_id(-A: Type) -> LadderBridge<A, A, A>:
  LadderBridge{x => x, x => x}

def ladder_map_hyp(
  -Hyp0: Type,
  -Hyp: Type,
  -Top: Type,
  -Target: Type,
  pre: Hyp0 -> Hyp,
  br: LadderBridge<Hyp, Top, Target>
) -> LadderBridge<Hyp0, Top, Target>:
  LadderBridge{f, g} = br
  LadderBridge{h0 => f(pre(h0)), g}

def ladder_map_target(
  -Hyp: Type,
  -Top: Type,
  -Target: Type,
  -Target2: Type,
  br: LadderBridge<Hyp, Top, Target>,
  post: Target -> Target2
) -> LadderBridge<Hyp, Top, Target2>:
  LadderBridge{f, g} = br
  LadderBridge{f, t => post(g(t))}

# Concrete canonical bridge instance connecting `HasUniformContinuumGap(T)` through
# `HasAllFiniteGaps(T)` to strict positivity at any chosen scale `k : Nat`,
# and chaining via `ladder_trans` + `ladder_compose` to non-vanishing gap `gap(k) != 0`.
def q_pos_not_zero.go(+x: B.Q, hpos: B.Q.pos(x), heq: B.Q.eq(x, B.Q.zero())) -> Empty:
  B.Q.lt_not_le(B.Q.zero(), x, hpos, B.Q.le_of_eq(x, B.Q.zero(), heq))

def q_pos_not_zero(+x: B.Q, hpos: B.Q.pos(x)) -> B.Not(B.Q.eq(x, B.Q.zero())):
  heq => q_pos_not_zero.go(x, hpos, heq)

def continuum_to_scale_pos_bridge(~T: ScaleTower, +k: Nat) ->
  LadderBridge<HasUniformContinuumGap(T), HasAllFiniteGaps(T), B.Q.pos(ScaleTower.gap(T, k))>:
  LadderBridge{
    h => uniform_continuum_gap_implies_all_finite_gaps(~T, h),
    hAll => hAll(k)
  }

def scale_pos_to_nonzero_bridge(~T: ScaleTower, +k: Nat) ->
  LadderBridge<B.Q.pos(ScaleTower.gap(T, k)), B.Q.pos(ScaleTower.gap(T, k)), B.Not(B.Q.eq(ScaleTower.gap(T, k), B.Q.zero()))>:
  LadderBridge{
    hp => hp,
    hp => q_pos_not_zero(ScaleTower.gap(T, k), hp)
  }

def continuum_to_scale_nonzero_bridge(~T: ScaleTower, +k: Nat) ->
  LadderBridge<HasUniformContinuumGap(T), B.Q.pos(ScaleTower.gap(T, k)), B.Not(B.Q.eq(ScaleTower.gap(T, k), B.Q.zero()))>:
  ladder_trans(
    HasUniformContinuumGap(T),
    HasAllFiniteGaps(T),
    B.Q.pos(ScaleTower.gap(T, k)),
    B.Q.pos(ScaleTower.gap(T, k)),
    B.Not(B.Q.eq(ScaleTower.gap(T, k), B.Q.zero())),
    continuum_to_scale_pos_bridge(~T, k),
    scale_pos_to_nonzero_bridge(~T, k))

def continuum_gap_implies_scale_nonzero(~T: ScaleTower, +k: Nat) ->
  HasUniformContinuumGap(T) -> B.Not(B.Q.eq(ScaleTower.gap(T, k), B.Q.zero())):
  ladder_compose(
    HasUniformContinuumGap(T),
    B.Q.pos(ScaleTower.gap(T, k)),
    B.Not(B.Q.eq(ScaleTower.gap(T, k), B.Q.zero())),
    continuum_to_scale_nonzero_bridge(~T, k))
