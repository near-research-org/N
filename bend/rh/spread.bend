import Base
import ./words.bend as P
import ./cone.bend as C
import ./coeff.bend as R

# Normalized by the total number of columns. Energy includes the target
# dimension factor. The overlap and preimage refer to the same subspace.
def share() -> P.Poly: P.x(0n)
def preimage() -> P.Poly: P.x(1n)
def overlap() -> P.Poly: P.x(2n)
def energy() -> P.Poly: P.x(3n)
def gram() -> P.Poly: P.x(4n)
def left() -> P.Poly: P.x(5n)
def right() -> P.Poly: P.x(6n)
def tolerance() -> P.Poly: P.x(7n)
def small() -> P.Poly: P.x(12n)
def ramification() -> P.Poly: P.x(13n)
def raw() -> P.Poly: P.x(14n)
def peak() -> P.Poly: P.x(15n)
def bad() -> P.Poly: P.x(16n)
def rate() -> P.Poly: P.x(17n)
def twice(x: P.Poly) -> P.Poly: P.mul(P.k(2n),x)
def weight() -> P.Poly: P.mul(small(),small())
def tail() -> P.Poly: P.mul(weight(),weight())
def preserved() -> P.Poly: P.sub(P.k(1n),weight())
def main_limit() -> P.Poly: P.add(P.k(1n),twice(small()))
def moment() -> P.Poly: P.sub(main_limit(),energy())
def loss() -> P.Poly: P.add(gram(),P.add(left(),right()))
def limit() -> P.Poly: P.add(P.k(1n),twice(tolerance()))

# On the fixing set, divide all energies by mainEnergy / L^|S|.
def links() -> P.Poly: P.x(18n)
def top() -> P.Poly: P.x(19n)
def lower() -> P.Poly: P.x(20n)
def removed() -> P.Poly: P.x(21n)
def fixed() -> P.Poly: P.sub(peak(),bad())
def stretch() -> P.Poly: P.add(P.k(1n),twice(weight()))
def leading_cap() -> P.Poly: P.add(P.add(P.k(1n),small()),tail())
def full_cap() -> P.Poly: P.mul(stretch(),P.add(leading_cap(),twice(weight())))
def fixed_cap() -> P.Poly: P.mul(preserved(),main_limit())
def mixed() -> P.Poly: P.add(P.mul(weight(),top()),P.add(lower(),removed()))
# Twice the real inner products with the leading term. The third
# cross term is determined by the norm of the full amplitude.
def top_lower() -> P.Poly: P.x(22n)
def top_removed() -> P.Poly: P.x(23n)
def lower_removed() -> P.Poly:
  diagonal = P.add(top(),P.add(lower(),removed()))
  P.sub(P.sub(fixed(),diagonal),P.add(top_lower(),top_removed()))
def cauchy() -> P.Poly: P.sub(P.mul(stretch(),mixed()),P.mul(weight(),fixed()))

type Input is Data:
  Gram{}
  Left{}
  Right{}
  CompressionEnergy{}
  PeakNonnegative{}
  Sieve{}
  LevelPairs{}
  LowerLevels{}
  RemovedTail{}
  FirstSquare{}
  SecondSquare{}
  ThirdSquare{}
  SmallScale{}
  Singular{}
  UnionCost{}
  Scale{}
  Compression{}
  Ramify{}
  Square{}

def gap(i: Input) -> P.Poly:
  match i:
    case Gram{}: P.sub(small(),gram())
    case Left{}: P.sub(twice(small()),left())
    case Right{}: P.sub(twice(small()),right())
    case CompressionEnergy{}: P.sub(peak(),energy())
    case PeakNonnegative{}: peak()
    case Sieve{}: P.sub(P.add(P.k(1n),small()),links())
    case LevelPairs{}: P.sub(P.add(links(),tail()),top())
    case LowerLevels{}: P.sub(tail(),lower())
    case RemovedTail{}: P.sub(tail(),removed())
    case FirstSquare{}: P.sub(P.add(P.mul(tail(),top()),lower()),P.mul(weight(),top_lower()))
    case SecondSquare{}: P.sub(P.add(P.mul(tail(),top()),removed()),P.mul(weight(),top_removed()))
    case ThirdSquare{}: P.sub(P.add(lower(),removed()),lower_removed())
    case SmallScale{}: P.sub(P.k(1n),P.mul(P.k(16n),small()))
    case Singular{}: P.sub(P.mul(rate(),peak()),bad())
    case UnionCost{}: P.sub(weight(),rate())
    case Scale{}: P.sub(twice(tolerance()),P.add(P.mul(P.k(12n),small()),twice(ramification())))
    case Compression{}: P.sub(P.add(overlap(),loss()),raw())
    case Ramify{}: P.sub(P.add(raw(),ramification()),preimage())
    case Square{}: P.sub(P.add(energy(),share()),twice(overlap()))

type Strict is Data:
  Retained{}
  Small{}

def pos(b: Strict) -> P.Poly:
  match b:
    case Retained{}: preserved()
    case Small{}: small()
def Valid(p: P.Poly) -> Type: C.Cert<Input,Strict,gap,pos,p>
def balance(+goal: P.Poly, +x: P.Poly, path: Valid(x), h: P.Closed(P.sub(goal,x))) -> Valid(goal):
  C.Balance{x,path,R.agree(goal,x,h)}

def given(+i: Input) -> Valid(gap(i)): C.Given{i,{==}}
def pair(+i: Input,+j: Input) -> Valid(P.add(gap(i),gap(j))):
  C.Join{gap(i),gap(j),given(i),given(j),{==}}
def double(+p: P.Poly, h: Valid(p)) -> Valid(twice(p)):
  C.Scale{P.k(2n),p,C.Count{2n,{==}},h,{==}}

def small_pos() -> Valid(small()): C.Positive{Small{},{==}}
def weight_pos() -> Valid(weight()):
  C.Scale{small(),small(),small_pos(),small_pos(),{==}}
def stretch_pos() -> Valid(stretch()):
  C.Join{P.k(1n),twice(weight()),C.Count{1n,{==}},double(weight(),weight_pos()),{==}}

def leading_gap() -> P.Poly: P.sub(leading_cap(),top())
def leading_bound() -> Valid(leading_gap()):
  balance(leading_gap(),P.add(gap(Sieve{}),gap(LevelPairs{})),pair(Sieve{},LevelPairs{}),{==})

# Cauchy on the three amplitude vectors with weights 1,h^2,h^2.
def three_squares() -> Valid(cauchy()):
  +first = P.add(gap(FirstSquare{}),gap(SecondSquare{}))
  +last = P.mul(weight(),gap(ThirdSquare{}))
  balance(cauchy(),P.add(first,last),
    C.Join{first,last,pair(FirstSquare{},SecondSquare{}),
      C.Scale{weight(),gap(ThirdSquare{}),weight_pos(),given(ThirdSquare{}),{==}},{==}},{==})

def weighted_gap() -> P.Poly:
  P.add(P.mul(weight(),leading_gap()),P.add(gap(LowerLevels{}),gap(RemovedTail{})))
def weighted_bound() -> Valid(weighted_gap()):
  C.Join{P.mul(weight(),leading_gap()),P.add(gap(LowerLevels{}),gap(RemovedTail{})),
    C.Scale{weight(),leading_gap(),weight_pos(),leading_bound(),{==}},
    pair(LowerLevels{},RemovedTail{}),{==}}

def full_gap() -> P.Poly: P.sub(full_cap(),fixed())
def full_bound() -> Valid(full_gap()):
  +part = P.mul(stretch(),weighted_gap())
  C.Cancel{Small{},C.Cancel{Small{},balance(P.mul(weight(),full_gap()),P.add(part,cauchy()),
    C.Join{part,cauchy(),
      C.Scale{stretch(),weighted_gap(),stretch_pos(),weighted_bound(),{==}},
      three_squares(),{==}},{==})}}

# h(1-16h) + h^2(4(1-h) + (5+2(1+h^2))(1-h^2)).
def complement() -> P.Poly: P.sub(P.k(1n),small())
def complement_pos() -> Valid(complement()):
  +rest = P.mul(P.k(15n),small())
  balance(complement(),P.add(gap(SmallScale{}),rest),
    C.Join{gap(SmallScale{}),rest,given(SmallScale{}),
      C.Scale{P.k(15n),small(),C.Count{15n,{==}},small_pos(),{==}},{==}},{==})

def extra() -> P.Poly: P.add(P.k(7n),twice(weight()))
def padding() -> P.Poly:
  P.add(P.mul(P.k(4n),complement()),P.mul(extra(),preserved()))
def padding_pos() -> Valid(padding()):
  C.Join{P.mul(P.k(4n),complement()),P.mul(extra(),preserved()),
    C.Scale{P.k(4n),complement(),C.Count{4n,{==}},complement_pos(),{==}},
    C.Scale{extra(),preserved(),
      C.Join{P.k(7n),twice(weight()),C.Count{7n,{==}},double(weight(),weight_pos()),{==}},
      C.Positive{Retained{},{==}},{==}},{==}}

def slack() -> P.Poly: P.sub(fixed_cap(),full_cap())
def slack_pos() -> Valid(slack()):
  +a = P.mul(small(),gap(SmallScale{}))
  +b = P.mul(weight(),padding())
  balance(slack(),P.add(a,b),
    C.Join{a,b,C.Scale{small(),gap(SmallScale{}),small_pos(),given(SmallScale{}),{==}},
      C.Scale{weight(),padding(),weight_pos(),padding_pos(),{==}},{==}},{==})

def fixed_gap() -> P.Poly: P.sub(fixed_cap(),fixed())
def fixing_bound() -> Valid(fixed_gap()):
  balance(fixed_gap(),P.add(slack(),full_gap()),
    C.Join{slack(),full_gap(),slack_pos(),full_bound(),{==}},{==})

# At the maximizing vector constraints, the main and singular parts
# have the same normalization. The retained fraction is 1 - h^2.
def peak_gap() -> P.Poly: P.sub(main_limit(),peak())
def peak_bound() -> Valid(peak_gap()):
  +parts = P.add(fixed_gap(),gap(Singular{}))
  +union = P.mul(gap(UnionCost{}),peak())
  C.Cancel{Retained{},balance(P.mul(preserved(),peak_gap()),P.add(parts,union),
    C.Join{parts,union,
      C.Join{fixed_gap(),gap(Singular{}),fixing_bound(),given(Singular{}),{==}},
      C.Scale{gap(UnionCost{}),peak(),given(UnionCost{}),given(PeakNonnegative{}),{==}},{==}},{==})}

def moment_bound() -> Valid(moment()):
  balance(moment(),P.add(peak_gap(),gap(CompressionEnergy{})),
    C.Join{peak_gap(),gap(CompressionEnergy{}),peak_bound(),given(CompressionEnergy{}),{==}},{==})

# For direct input blocks there is no further map, so ramification is zero.
def frame() -> P.Poly: P.sub(limit(),P.add(energy(),twice(P.add(loss(),ramification()))))
def from_moments() -> Valid(frame()):
  +sides = P.add(gap(Left{}),gap(Right{}))
  +all = P.add(gap(Gram{}),sides)
  +rest = P.add(moment(),gap(Scale{}))
  balance(frame(),P.add(twice(all),rest),
    C.Join{twice(all),rest,
      double(all,C.Join{gap(Gram{}),sides,given(Gram{}),pair(Left{},Right{}),{==}}),
      C.Join{moment(),gap(Scale{}),moment_bound(),given(Scale{}),{==}},{==}},{==})

def mean_gap() -> P.Poly: P.sub(P.add(limit(),share()),twice(preimage()))
def average(cert: Valid(frame())) -> Valid(mean_gap()):
  +steps = P.add(gap(Compression{}),gap(Ramify{}))
  +compress = twice(steps)
  +rest = P.add(gap(Square{}),compress)
  balance(mean_gap(),P.add(frame(),rest),
    C.Join{frame(),rest,cert,
      C.Join{gap(Square{}),compress,given(Square{}),
        double(steps,pair(Compression{},Ramify{})),{==}},{==}},{==})

def preimage_bound() -> Valid(mean_gap()): average(from_moments())

# 3bf9ddd:nc/nt/grh/enough_forms.n, after choosing a translate by averaging.
# D and V are dimensions, F is the current rank, K the chosen preimage rank.
def rank_step() -> P.Poly:
  +d = P.x(8n)
  +v = P.x(9n)
  +f = P.x(10n)
  +k = P.x(11n)
  +eta = twice(P.mul(d,tolerance()))
  gain = P.sub(twice(P.mul(d,P.sub(v,k))),P.mul(P.sub(P.sub(d,f),eta),v))
  bound = P.sub(P.mul(P.add(P.add(d,f),eta),v),twice(P.mul(d,k)))
  P.sub(gain,bound)

def rank_gain() -> P.Closed(rank_step()): {==}
