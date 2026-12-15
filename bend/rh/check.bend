import Base
import ./log_example.bend as LogExample
import ./short_example.bend as ShortExample
import ./field_selection.bend as FieldSelection
import ./cubic.bend as Cubic
import ./words.bend as P
import ./volume.bend as V
import ./short.bend as S
import ./window.bend as W
import ./spread.bend as Spread
import ./selected.bend as Selected
import ./redistribute.bend as Redistribute
import ./cone.bend as C
import ./coeff.bend as R
import ../flow/telescope.bend as T

# Hypotheses for one shifted scale. All occurrences of the row family,
# including the index, the dimension and the volume, refer to the same IDs.
type Bound is Data:
  Multiplicity{}
  Order{}
  Tops{}
  Stirling{}
  Level{}
  Correction{}
  Floor{}
  Loss{}
  LocalNorm{}
  Projection{}
  Allowance{}
  RowCount{}
  TranslateCount{}
  Translates{}
  BaseBudget{}
  LocalIndex{}
  Determinant{}
  ExtraCost{}
  Completion{}
  ReverseLifts{}
  Normalization{}
  LocalCost{}
  Rank{}
  Filling{}
  Cost{}
  Crude{}
  LargeScale{}
  BatchLimit{}
  RankCost{}
  ScaleLimit{}
  Multiplier{}
  MultiplierCap{}
  Accuracy{}
  MeanBudget{}
  FullLevel{}
  OutsideLevel{}
  FullBase{}
  OutsideBase{}
  Minimum{}
  Remainder{}

type Strict is Data:
  Dimension{}
  Width{}

def pos(t: Strict) -> P.Poly:
  match t:
    case Dimension{}: V.d()
    case Width{}: V.width()

# Signed log readings of the lift product and the normalization ratio.
# Factorization makes the forward ratio their additive inverse.
def lifts() -> P.Poly: P.x(17n)
def constant() -> P.Poly: P.x(18n)
def extra() -> P.Poly: P.x(19n)
def rows() -> P.Poly: P.add(V.volume(),V.twice(V.delta()))
def forward_limit() -> P.Poly: P.add(rows(),V.times_d(V.b()))
def reverse() -> P.Poly: P.add(lifts(),V.times_d(constant()))

def gap(t: Bound) -> P.Poly:
  match t:
    case Multiplicity{}: S.m()
    case Order{}: S.a()
    case Tops{}: S.tops()
    case Stirling{}: S.factorial_gap()
    case Level{}: P.sub(P.add(S.log_level(),S.offset()),P.mul(S.m(),S.mean()))
    case Correction{}: P.sub(V.budget(),S.correction())
    case Floor{}: P.sub(P.sub(S.loss(),S.gain()),S.log_q())
    case Loss{}: P.sub(V.budget(),S.loss())
    case LocalNorm{}: P.sub(S.local_limit(),S.weyl())
    case Projection{}: P.sub(P.add(S.weyl(),S.projection()),V.row())
    case Allowance{}: P.sub(V.limit(),P.add(P.mul(P.k(5n),V.budget()),S.projection()))
    case RowCount{}: V.n()
    case TranslateCount{}: S.translates()
    case Translates{}: P.sub(V.translate_limit(),S.translates())
    case BaseBudget{}: V.budget()
    case LocalIndex{}: P.sub(P.mul(S.translates(),S.loss()),V.delta())
    case Determinant{}: P.add(P.add(rows(),P.mul(V.missing(),extra())),reverse())
    case ExtraCost{}: extra()
    case Completion{}: P.sub(V.times_d(V.b()),P.mul(V.cap(),extra()))
    case ReverseLifts{}: P.sub(V.times_d(P.sub(V.limit(),V.height())),lifts())
    case Normalization{}: P.sub(V.limit(),constant())
    case LocalCost{}: P.sub(V.limit(),V.b())
    case Rank{}: V.missing()
    case Filling{}: P.sub(V.cap(),V.missing())
    case Cost{}: V.cost()
    case Crude{}: P.add(V.cost(),V.h())
    case LargeScale{}: P.sub(V.log_b(),P.k(35n))
    case BatchLimit{}: P.sub(P.mul(P.k(5n),V.log_b()),V.batches())
    case RankCost{}: P.sub(V.limit(),P.mul(V.missing_rate(),V.cost()))
    case ScaleLimit{}: P.sub(P.sub(P.mul(V.width(),V.target()),V.star_cap()),P.mul(V.width(),V.win()))
    case Multiplier{}: W.multiplier()
    case MultiplierCap{}: W.range()
    case Accuracy{}: W.tolerance()
    case MeanBudget{}: W.room()
    case FullLevel{}: W.head_m()
    case OutsideLevel{}: W.tail_m()
    case FullBase{}: W.head_one()
    case OutsideBase{}: W.tail_one()
    case Minimum{}: W.minimum()
    case Remainder{}: P.sub(P.add(V.r(),P.mul(V.width(),V.shift())),P.mul(V.width(),V.err()))

def Valid(p: P.Poly) -> Type:
  C.Cert<Bound,Strict,gap,pos,p>

def balance(+goal: P.Poly, +x: P.Poly, path: Valid(x), h: P.Closed(P.sub(goal,x))) -> Valid(goal):
  C.Balance{x,path,R.agree(goal,x,h)}

def premise(+t: Bound) -> Valid(gap(t)):
  C.Given{t,{==}}

def by_positive(+t: Strict, +x: P.Poly, p: Valid(x)) -> Valid(P.mul(pos(t),x)):
  C.Scale{pos(t),x,C.Positive{t,{==}},p,{==}}

def product(+s: Bound, +t: Bound) -> Valid(P.mul(gap(s),gap(t))):
  C.Scale{gap(s),gap(t),premise(s),premise(t),{==}}

def pair(+s: Bound, +t: Bound) -> Valid(P.add(gap(s),gap(t))):
  C.Join{gap(s),gap(t),premise(s),premise(t),{==}}

def jet_bound() -> Valid(S.jet_gap()):
  balance(S.jet_gap(),S.factorial_gap(),premise(Stirling{}),{==})

# Pay for the jet using the lower side of the level window.
def height_bound() -> Valid(S.height_gap()):
  +jet = P.mul(S.m(),S.jet_gap())
  +level = P.mul(gap(Level{}),S.a())
  +both = P.add(jet,level)
  +cost = gap(Correction{})
  balance(S.height_gap(),P.add(P.mul(S.tops(),both),cost),
    C.Join{P.mul(S.tops(),both),cost,
      C.Scale{S.tops(),both,premise(Tops{}),
        C.Join{jet,level,
          C.Scale{S.m(),S.jet_gap(),premise(Multiplicity{}),jet_bound(),{==}},
          product(Level{},Order{}),{==}},{==}},
      premise(Correction{}),{==}},{==})

def projection_gap() -> P.Poly: P.sub(P.add(S.local_limit(),S.projection()),V.row())
def projection_bound() -> Valid(projection_gap()):
  T.follow(Bound,Strict,gap,pos,T.Step{S.projection(),V.row(),T.Stay{}},S.local_limit(),S.weyl(),
    (premise(Projection{}),{==}),premise(LocalNorm{}))

def row_bound() -> Valid(S.row_gap()):
  +local = projection_gap()
  +floor = P.add(gap(Floor{}),gap(Loss{}))
  +size = P.add(local,V.twice(floor))
  +cost = P.add(S.height_gap(),gap(Allowance{}))
  balance(S.row_gap(),P.add(size,cost),
    C.Join{size,cost,
      C.Join{local,V.twice(floor),projection_bound(),
        C.Scale{P.k(2n),floor,C.Count{2n,{==}},pair(Floor{},Loss{}),{==}},{==}},
      C.Join{S.height_gap(),gap(Allowance{}),height_bound(),premise(Allowance{}),{==}},{==}},{==})

def short_rows() -> Valid(S.volume_gap()):
  C.Scale{V.n(),S.row_gap(),premise(RowCount{}),row_bound(),{==}}

def index_bound() -> Valid(S.index_gap()):
  +cap = P.mul(gap(Translates{}),V.budget())
  +loss = P.mul(S.translates(),gap(Loss{}))
  balance(S.index_gap(),P.add(P.add(cap,loss),gap(LocalIndex{})),
    C.Join{P.add(cap,loss),gap(LocalIndex{}),
      C.Join{cap,loss,product(Translates{},BaseBudget{}),product(TranslateCount{},Loss{}),{==}},
      premise(LocalIndex{}),{==}},{==})

def forward() -> P.Poly: P.add(forward_limit(),reverse())

def complete_rows() -> Valid(forward()):
  +fill = P.mul(gap(Filling{}),gap(ExtraCost{}))
  +cap = gap(Completion{})
  balance(forward(),P.add(gap(Determinant{}),P.add(fill,cap)),
    C.Join{gap(Determinant{}),P.add(fill,cap),premise(Determinant{}),
      C.Join{fill,cap,product(Filling{},ExtraCost{}),premise(Completion{}),{==}},{==}},{==})

def formula() -> P.Poly:
  P.add(forward_limit(),V.times_d(P.sub(V.twice(V.limit()),V.height())))

def settle() -> Valid(formula()):
  +out = forward()
  +back = gap(ReverseLifts{})
  +base = V.times_d(gap(Normalization{}))
  balance(formula(),P.add(out,P.add(back,base)),
    C.Join{out,P.add(back,base),complete_rows(),
      C.Join{back,base,premise(ReverseLifts{}),
        by_positive(Dimension{},gap(Normalization{}),premise(Normalization{})),{==}},{==}},{==})

def volume_bound() -> Valid(V.volume_slacks()):
  C.Join{S.volume_gap(),P.add(formula(),V.times_d(gap(LocalCost{}))),
    short_rows(),C.Join{formula(),V.times_d(gap(LocalCost{})),
      settle(),by_positive(Dimension{},gap(LocalCost{}),premise(LocalCost{})),{==}},{==}}

def filling_bound() -> Valid(V.fill_slacks()):
  +rank = P.mul(gap(Rank{}),gap(Crude{}))
  +twice = V.twice(S.index_gap())
  C.Join{P.mul(gap(Filling{}),gap(Cost{})),P.add(rank,twice),product(Filling{},Cost{}),
    C.Join{rank,twice,product(Rank{},Crude{}),
      C.Scale{P.k(2n),S.index_gap(),C.Count{2n,{==}},index_bound(),{==}},{==}},{==}}

def limit_positive() -> Valid(V.limit()):
  +large = gap(LargeScale{})
  C.Scale{V.log_b(),V.budget(),
    balance(V.log_b(),P.add(large,P.k(35n)),
      C.Join{large,P.k(35n),premise(LargeScale{}),C.Count{35n,{==}},{==}},{==}),
    premise(BaseBudget{}),{==}}

def room() -> P.Poly: P.mul(gap(LargeScale{}),V.limit())
def batch() -> P.Poly: P.mul(gap(BatchLimit{}),V.budget())
def six() -> P.Poly: P.mul(P.k(6n),batch())
def total() -> P.Poly: P.add(P.add(room(),six()),gap(RankCost{}))

# (l - 35)L + 6(5l - batches)B + L - missing_rate * cost.
def available() -> Valid(total()):
  C.Join{P.add(room(),six()),gap(RankCost{}),
    C.Join{room(),six(),
      C.Scale{gap(LargeScale{}),V.limit(),premise(LargeScale{}),limit_positive(),{==}},
      C.Scale{P.k(6n),batch(),C.Count{6n,{==}},product(BatchLimit{},BaseBudget{}),{==}},{==}},
    premise(RankCost{}),{==}}

def cost_residual() -> P.Closed(P.sub(V.budget_gap(),V.times_d(total()))): {==}

def budget_bound() -> Valid(V.budget_gap()):
  balance(V.budget_gap(),V.times_d(total()),by_positive(Dimension{},total(),available()),cost_residual())

# E_M and E_1 use the same interval, mass and multiplier. Only their
# separate whole-line and outside integrals need analytic estimates.
def average_bound() -> Valid(W.both()):
  C.Join{W.first(),P.mul(W.multiplier(),W.second()),
    pair(FullLevel{},OutsideLevel{}),
    C.Scale{W.multiplier(),W.second(),premise(Multiplier{}),pair(FullBase{},OutsideBase{}),{==}},{==}}

def reserve_bound() -> Valid(W.reserve()):
  C.Join{W.room(),P.mul(W.range(),W.price()),premise(MeanBudget{}),
    C.Scale{W.range(),W.price(),premise(MultiplierCap{}),
      C.Scale{P.k(2n),W.tolerance(),C.Count{2n,{==}},premise(Accuracy{}),{==}},{==}},{==}}

def polar_bound() -> Valid(W.goal()):
  balance(W.goal(),W.terms(),
    C.Join{P.add(W.both(),W.reserve()),W.minimum(),
      C.Join{W.both(),W.reserve(),average_bound(),reserve_bound(),{==}},
      premise(Minimum{}),{==}},W.identity())

def window_bound() -> Valid(V.window_slacks()):
  C.Join{gap(ScaleLimit{}),P.add(P.mul(V.width(),W.goal()),gap(Remainder{})),
    premise(ScaleLimit{}),C.Join{P.mul(V.width(),W.goal()),gap(Remainder{}),
      by_positive(Width{},W.goal(),polar_bound()),premise(Remainder{}),{==}},{==}}

# The conclusion is err <= target. Only strictly positive factors may be canceled.
def prime_bound() -> Valid(P.sub(V.target(),V.err())):
  +left = P.add(V.volume_slacks(),V.fill_slacks())
  +right = P.add(V.budget_gap(),V.times_d(V.window_slacks()))
  C.Cancel{Width{},C.Cancel{Dimension{},balance(V.times_d(V.window_goal()),P.add(left,right),
    C.Join{left,right,
      C.Join{V.volume_slacks(),V.fill_slacks(),volume_bound(),filling_bound(),{==}},
      C.Join{V.budget_gap(),V.times_d(V.window_slacks()),budget_bound(),
        by_positive(Dimension{},V.window_slacks(),window_bound()),{==}},{==}},
    V.combined_residual())}}
