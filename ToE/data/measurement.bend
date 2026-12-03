import Base
import ../../kernel/rationals.bend as B

# ============================================================================
# ToE Data Layer (`ToE/data/measurement.bend`)
#
# Reusable exact-rational measurement, provenance, error-bar, and verdict
# types for comparing zero-axiom Bend 2 deductions against calibrated lab data.
# ZERO kernel edits, ZERO axioms, ZERO `?TODO`, ZERO `@unsafe`.
# ============================================================================

type Provenance is Data:
  ModelFree{}
  ModelDependent{}

type Replication is Data:
  Replicated{}
  SingleLab{}

type Verdict is Data:
  VPass{}
  VTension{}
  VFail{}
  VOpen{}

# Exact rational measurement with separate stat + syst error bars and a
# conservative positive rational total uncertainty `err_total`.
type Measurement is Data:
  Measurement{
    val: B.Q,
    stat: B.Q,
    syst: B.Q,
    err_total: B.PosQ,
    prov: Provenance,
    rep: Replication
  }

# Exact upper-bound measurement (e.g., g^(2)(0) < 1e-4, |Delta c / c| < 4e-18):
type UpperBound is Data:
  UpperBound{
    limit: B.PosQ,
    prov: Provenance,
    rep: Replication
  }

# Exact rational absolute difference `|a - b|`:
def q_abs_diff_pick(+a: B.Q, +b: B.Q, le_ab: Bool) -> B.Q:
  match le_ab:
    case True{}:
      B.Q.sub(b, a)
    case False{}:
      B.Q.sub(a, b)

def q_abs_sub(+a: B.Q, +b: B.Q) -> B.Q:
  q_abs_diff_pick(a, b, B.Q.dec_le(a, b))

# Standard statistical verdict classification:
#   |pred - obs| <= 2 * sigma -> Pass
#   2 * sigma < |pred - obs| <= 3 * sigma -> Tension
#   3 * sigma < |pred - obs| -> Fail
def verdict_from_bools(within_2sig: Bool, within_3sig: Bool) -> Verdict:
  match within_2sig:
    case True{}:
      VPass{}
    case False{}:
      match within_3sig:
        case True{}:
          VTension{}
        case False{}:
          VFail{}

def eval_measurement(+pred: B.Q, +m: Measurement) -> Verdict:
  match m:
    case Measurement{val, _, _, err, _, _}:
      +d = q_abs_sub(pred, val)
      +sig = B.Q.of_posq(err)
      +w2 = B.Q.dec_le(d, B.Q.mul(B.Q.two(), sig))
      +w3 = B.Q.dec_le(d, B.Q.mul(B.Q.three(), sig))
      verdict_from_bools(w2, w3)

# Upper-bound classification:
#   0 <= pred <= limit -> VPass
#   otherwise          -> VFail
def verdict_from_bound(ok_lo: Bool, ok_hi: Bool) -> Verdict:
  match ok_lo:
    case True{}:
      match ok_hi:
        case True{}:
          VPass{}
        case False{}:
          VFail{}
    case False{}:
      VFail{}

def eval_upper_bound(+pred: B.Q, +ub: UpperBound) -> Verdict:
  match ub:
    case UpperBound{lim, _, _}:
      verdict_from_bound(B.Q.dec_le(B.Q.zero(), pred), B.Q.dec_le(pred, B.Q.of_posq(lim)))

def verdict_str(v: Verdict) -> String:
  match v:
    case VPass{}:
      "PASS   "
    case VTension{}:
      "TENSION"
    case VFail{}:
      "FAIL   "
    case VOpen{}:
      "OPEN   "

def prov_str(p: Provenance) -> String:
  match p:
    case ModelFree{}:
      "ModelFree"
    case ModelDependent{}:
      "ModelDep "

def rep_str(r: Replication) -> String:
  match r:
    case Replicated{}:
      "Replicated"
    case SingleLab{}:
      "SingleLab "

# Readable binary Pos decimal builders (`O(log n)` compile-time reduction!):
def pos_d(acc: B.Pos, digit: B.Pos) -> B.Pos:
  B.Pos.add(B.Pos.mul(acc, B.Pos.ten()), digit)

def pos_d0(acc: B.Pos) -> B.Pos:
  B.Pos.mul(acc, B.Pos.ten())

def pos_100() -> B.Pos: B.Pos.mul(B.Pos.ten(), B.Pos.ten())
def pos_1000() -> B.Pos: B.Pos.mul(B.Pos.ten(), pos_100())
def pos_10000() -> B.Pos: B.Pos.mul(pos_100(), pos_100())
def pos_100000() -> B.Pos: B.Pos.mul(B.Pos.ten(), pos_10000())
def pos_1000000() -> B.Pos: B.Pos.mul(pos_1000(), pos_1000())
def pos_1e9() -> B.Pos: B.Pos.mul(pos_1000(), pos_1000000())
def pos_1e18() -> B.Pos: B.Pos.mul(pos_1e9(), pos_1e9())

def q_frac(n: B.Pos, d: B.Pos) -> B.Q:
  B.Q{B.Z.of_pos(n), d}
