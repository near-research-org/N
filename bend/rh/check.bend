import Base
import ./words.bend as P
import ./volume.bend as V
import ./cone.bend as C

# Hypotheses for one shifted scale. All occurrences of the row family,
# including the index, the dimension and the volume, refer to the same IDs.
type Bound is Data:
  ShortRows{}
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
  Index{}
  Budget{}
  ScaleLimit{}
  Polar{}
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
    case ShortRows{}: P.sub(P.mul(V.n(),V.h()),V.volume())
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
    case Index{}: P.sub(V.index_cap(),V.delta())
    case Budget{}: P.sub(V.times_d(P.sub(V.star_cap(),P.mul(P.k(4n),V.limit()))),V.losses())
    case ScaleLimit{}: P.sub(P.sub(P.mul(V.width(),V.target()),V.star_cap()),P.mul(V.width(),V.win()))
    case Polar{}: P.sub(V.win(),V.shift())
    case Remainder{}: P.sub(P.add(V.r(),P.mul(V.width(),V.shift())),P.mul(V.width(),V.err()))

def Valid(p: P.Poly) -> Type:
  C.Cert<Bound,Strict,gap,pos,p>

def premise(+t: Bound) -> Valid(gap(t)):
  C.Given{t,{==}}

def by_positive(+t: Strict, +x: P.Poly, p: Valid(x)) -> Valid(P.mul(pos(t),x)):
  C.Scale{pos(t),x,C.Positive{t,{==}},p,{==}}

def product(+s: Bound, +t: Bound) -> Valid(P.mul(gap(s),gap(t))):
  C.Scale{gap(s),gap(t),premise(s),premise(t),{==}}

def forward() -> P.Poly: P.add(forward_limit(),reverse())

def complete_rows() -> Valid(forward()):
  +fill = P.mul(gap(Filling{}),gap(ExtraCost{}))
  +cap = gap(Completion{})
  C.Balance{P.add(gap(Determinant{}),P.add(fill,cap)),
    C.Join{gap(Determinant{}),P.add(fill,cap),premise(Determinant{}),
      C.Join{fill,cap,product(Filling{},ExtraCost{}),premise(Completion{}),{==}},{==}},{==}}

def formula() -> P.Poly:
  P.add(forward_limit(),V.times_d(P.sub(V.twice(V.limit()),V.height())))

def settle() -> Valid(formula()):
  +out = forward()
  +back = gap(ReverseLifts{})
  +base = V.times_d(gap(Normalization{}))
  C.Balance{P.add(out,P.add(back,base)),
    C.Join{out,P.add(back,base),complete_rows(),
      C.Join{back,base,premise(ReverseLifts{}),
        by_positive(Dimension{},gap(Normalization{}),premise(Normalization{})),{==}},{==}},{==}}

def volume_bound() -> Valid(V.volume_slacks()):
  C.Join{gap(ShortRows{}),P.add(formula(),V.times_d(gap(LocalCost{}))),
    premise(ShortRows{}),C.Join{formula(),V.times_d(gap(LocalCost{})),
      settle(),by_positive(Dimension{},gap(LocalCost{}),premise(LocalCost{})),{==}},{==}}

def filling_bound() -> Valid(V.fill_slacks()):
  +rank = P.mul(gap(Rank{}),gap(Crude{}))
  +twice = V.twice(gap(Index{}))
  C.Join{P.mul(gap(Filling{}),gap(Cost{})),P.add(rank,twice),product(Filling{},Cost{}),
    C.Join{rank,twice,product(Rank{},Crude{}),
      C.Scale{P.k(2n),gap(Index{}),C.Count{2n,{==}},premise(Index{}),{==}},{==}},{==}}

def window_bound() -> Valid(V.window_slacks()):
  C.Join{gap(ScaleLimit{}),P.add(P.mul(V.width(),gap(Polar{})),gap(Remainder{})),
    premise(ScaleLimit{}),C.Join{P.mul(V.width(),gap(Polar{})),gap(Remainder{}),
      by_positive(Width{},gap(Polar{}),premise(Polar{})),premise(Remainder{}),{==}},{==}}

# The conclusion is err <= target. Only strictly positive factors may be canceled.
def prime_bound() -> Valid(P.sub(V.target(),V.err())):
  +left = P.add(V.volume_slacks(),V.fill_slacks())
  +right = P.add(gap(Budget{}),V.times_d(V.window_slacks()))
  C.Cancel{Width{},C.Cancel{Dimension{},C.Balance{P.add(left,right),
    C.Join{left,right,
      C.Join{V.volume_slacks(),V.fill_slacks(),volume_bound(),filling_bound(),{==}},
      C.Join{gap(Budget{}),V.times_d(V.window_slacks()),premise(Budget{}),
        by_positive(Dimension{},V.window_slacks(),window_bound()),{==}},{==}},
    V.combined_residual()}}}
