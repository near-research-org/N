import Base
import ./words.bend as P
import ./cone.bend as C
import ./coeff.bend as R
import ./pivots.bend as K
import ../flow/telescope.bend as T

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

# The two central projections are treated together. A coefficient
# vector 2 conj(x)/h is paired with the averaged phase vector.
# Multiply both squared lengths by h/2. Their mixed term is twice
# the Bessel contribution to the rejected trace.
def coefficients() -> P.Poly: P.x(25n)
def phases() -> P.Poly: P.x(26n)
def bessel() -> P.Poly: P.x(27n)
def rejected() -> P.Poly: P.add(left(),right())
def floor_mass() -> P.Poly: P.x(32n)
def boundary() -> P.Poly: P.x(33n)

# Weighted squared lengths of normalized Gram residual columns and
# corresponding inverse-image projector columns. The image of P Q
# splits into F, both bad parts, minus the doubly counted intersection.
def residual() -> P.Poly: P.x(28n)
def projected() -> P.Poly: P.x(29n)
def outside() -> P.Poly: P.x(30n)
def common() -> P.Poly: P.x(31n)
def extras() -> P.Poly: P.add(outside(),common())
def image() -> P.Poly: P.sub(P.add(overlap(),rejected()),extras())
def compression() -> P.Poly: P.sub(P.add(overlap(),loss()),raw())

type Input is Data:
  Gram{}
  Coefficients{}
  Cosets{}
  FloorMass{}
  Boundary{}
  PhaseSquare{}
  OtherTerms{}
  CompressionEnergy{}
  PeakNonnegative{}
  Tiny{}
  UnitCap{}
  BandSize{}
  Packets{}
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
  Residual{}
  Projected{}
  ColumnSquare{}
  Outside{}
  Common{}
  Ramify{}
  Square{}

def gap(i: Input) -> P.Poly:
  match i:
    case Gram{}: P.sub(small(),gram())
    case Coefficients{}: P.sub(twice(small()),coefficients())
    case Cosets{}: P.sub(floor_mass(),phases())
    case FloorMass{}: P.sub(P.add(small(),boundary()),floor_mass())
    case Boundary{}: P.sub(small(),boundary())
    case PhaseSquare{}: P.sub(P.add(coefficients(),phases()),twice(bessel()))
    case OtherTerms{}: P.sub(twice(small()),P.sub(rejected(),bessel()))
    case CompressionEnergy{}: P.sub(peak(),energy())
    case PeakNonnegative{}: peak()
    case Tiny{}: K.tiny()
    case UnitCap{}: P.sub(P.k(1n),K.tiny())
    case BandSize{}: P.sub(small(),P.mul(P.k(19n),K.tiny()))
    case Packets{}: P.sub(P.mul(K.base(),K.point(0n)),links())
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
    case Residual{}: P.sub(gram(),residual())
    case Projected{}: P.sub(gram(),projected())
    case ColumnSquare{}: P.sub(P.add(residual(),projected()),twice(P.sub(raw(),image())))
    case Outside{}: outside()
    case Common{}: common()
    case Ramify{}: P.sub(P.add(raw(),ramification()),preimage())
    case Square{}: P.sub(P.add(energy(),share()),twice(overlap()))

type Strict is Data:
  Retained{}
  Small{}

def pos(b: Strict) -> P.Poly:
  match b:
    case Retained{}: preserved()
    case Small{}: small()
def Valid(n: Nat,p: P.Poly) -> Type:
  C.Cert<K.Source<Input>,Strict,i => K.read(Input,gap,n,i),pos,p>
def balance(+n: Nat,+goal: P.Poly, +x: P.Poly, path: Valid(n,x), h: P.Closed(P.sub(goal,x))) -> Valid(n,goal):
  C.Balance{x,path,R.agree(goal,x,h)}

def given(+n: Nat,+i: Input) -> Valid(n,gap(i)): C.Given{K.Local{i},{==}}
def pair(+n: Nat,+i: Input,+j: Input) -> Valid(n,P.add(gap(i),gap(j))):
  C.Join{gap(i),gap(j),given(n,i),given(n,j),{==}}
def double(+n: Nat,+p: P.Poly, h: Valid(n,p)) -> Valid(n,twice(p)):
  C.Scale{P.k(2n),p,C.Count{2n,{==}},h,{==}}

def small_pos(+n: Nat) -> Valid(n,small()): C.Positive{Small{},{==}}
def weight_pos(+n: Nat) -> Valid(n,weight()):
  C.Scale{small(),small(),small_pos(n),small_pos(n),{==}}
def stretch_pos(+n: Nat) -> Valid(n,stretch()):
  C.Join{P.k(1n),twice(weight()),C.Count{1n,{==}},double(n,weight(),weight_pos(n)),{==}}

def pivot_result(+n: Nat) -> Valid(n,K.outcome()): K.bound(Input,Strict,gap,pos,n)

def factor_pos(+n: Nat) -> Valid(n,K.factor()):
  C.Join{P.k(1n),K.tiny(),C.Count{1n,{==}},given(n,Tiny{}),{==}}
def base_pos(+n: Nat) -> Valid(n,K.base()):
  C.Scale{K.factor(),K.factor(),factor_pos(n),factor_pos(n),{==}}

def link_cap() -> P.Poly: P.add(P.k(1n),small())
def packet_cap() -> P.Poly: P.mul(K.base(),K.cap())
def packet_bound(+n: Nat) -> Valid(n,P.sub(packet_cap(),links())):
  +a = P.mul(K.base(),K.outcome())
  balance(n,P.sub(packet_cap(),links()),P.add(a,gap(Packets{})),
    C.Join{a,gap(Packets{}),
      C.Scale{K.base(),K.outcome(),base_pos(n),pivot_result(n),{==}},
      given(n,Packets{}),{==}},{==})

# 1 + h - (1+t)^2 ((1+t)^2 + t)
# = h - 19t + (1-t)t (14 + t (6+t)).
def inner() -> P.Poly: P.add(P.k(6n),K.tiny())
def outer() -> P.Poly: P.add(P.k(14n),P.mul(K.tiny(),inner()))
def outer_pos(+n: Nat) -> Valid(n,outer()):
  C.Join{P.k(14n),P.mul(K.tiny(),inner()),C.Count{14n,{==}},
    C.Scale{K.tiny(),inner(),given(n,Tiny{}),
      C.Join{P.k(6n),K.tiny(),C.Count{6n,{==}},given(n,Tiny{}),{==}},{==}},{==}}

def room(+n: Nat) -> Valid(n,P.sub(link_cap(),packet_cap())):
  +product = P.mul(gap(UnitCap{}),K.tiny())
  +residual = P.mul(product,outer())
  balance(n,P.sub(link_cap(),packet_cap()),P.add(gap(BandSize{}),residual),
    C.Join{gap(BandSize{}),residual,given(n,BandSize{}),
      C.Scale{product,outer(),
        C.Scale{gap(UnitCap{}),K.tiny(),given(n,UnitCap{}),given(n,Tiny{}),{==}},
        outer_pos(n),{==}},{==}},{==})

def links_bound(+n: Nat) -> Valid(n,P.sub(link_cap(),links())):
  T.trans(K.Source<Input>,Strict,i => K.read(Input,gap,n,i),pos,link_cap(),packet_cap(),links(),room(n),packet_bound(n))

def leading_gap() -> P.Poly: P.sub(leading_cap(),top())
def leading_bound(+n: Nat) -> Valid(n,leading_gap()):
  T.follow(K.Source<Input>,Strict,i => K.read(Input,gap,n,i),pos,T.Step{tail(),top(),T.Stay{}},link_cap(),links(),
    (given(n,LevelPairs{}),{==}),links_bound(n))

# Cauchy on the three amplitude vectors with weights 1,h^2,h^2.
def three_squares(+n: Nat) -> Valid(n,cauchy()):
  +first = P.add(gap(FirstSquare{}),gap(SecondSquare{}))
  +last = P.mul(weight(),gap(ThirdSquare{}))
  balance(n,cauchy(),P.add(first,last),
    C.Join{first,last,pair(n,FirstSquare{},SecondSquare{}),
      C.Scale{weight(),gap(ThirdSquare{}),weight_pos(n),given(n,ThirdSquare{}),{==}},{==}},{==})

def weighted_gap() -> P.Poly:
  P.add(P.mul(weight(),leading_gap()),P.add(gap(LowerLevels{}),gap(RemovedTail{})))
def weighted_bound(+n: Nat) -> Valid(n,weighted_gap()):
  C.Join{P.mul(weight(),leading_gap()),P.add(gap(LowerLevels{}),gap(RemovedTail{})),
    C.Scale{weight(),leading_gap(),weight_pos(n),leading_bound(n),{==}},
    pair(n,LowerLevels{},RemovedTail{}),{==}}

def full_gap() -> P.Poly: P.sub(full_cap(),fixed())
def full_bound(+n: Nat) -> Valid(n,full_gap()):
  +part = P.mul(stretch(),weighted_gap())
  C.Cancel{Small{},C.Cancel{Small{},balance(n,P.mul(weight(),full_gap()),P.add(part,cauchy()),
    C.Join{part,cauchy(),
      C.Scale{stretch(),weighted_gap(),stretch_pos(n),weighted_bound(n),{==}},
      three_squares(n),{==}},{==})}}

# h(1-16h) + h^2(4(1-h) + (5+2(1+h^2))(1-h^2)).
def complement() -> P.Poly: P.sub(P.k(1n),small())
def complement_pos(+n: Nat) -> Valid(n,complement()):
  +rest = P.mul(P.k(15n),small())
  balance(n,complement(),P.add(gap(SmallScale{}),rest),
    C.Join{gap(SmallScale{}),rest,given(n,SmallScale{}),
      C.Scale{P.k(15n),small(),C.Count{15n,{==}},small_pos(n),{==}},{==}},{==})

def extra() -> P.Poly: P.add(P.k(7n),twice(weight()))
def padding() -> P.Poly:
  P.add(P.mul(P.k(4n),complement()),P.mul(extra(),preserved()))
def padding_pos(+n: Nat) -> Valid(n,padding()):
  C.Join{P.mul(P.k(4n),complement()),P.mul(extra(),preserved()),
    C.Scale{P.k(4n),complement(),C.Count{4n,{==}},complement_pos(n),{==}},
    C.Scale{extra(),preserved(),
      C.Join{P.k(7n),twice(weight()),C.Count{7n,{==}},double(n,weight(),weight_pos(n)),{==}},
      C.Positive{Retained{},{==}},{==}},{==}}

def slack() -> P.Poly: P.sub(fixed_cap(),full_cap())
def slack_pos(+n: Nat) -> Valid(n,slack()):
  +a = P.mul(small(),gap(SmallScale{}))
  +b = P.mul(weight(),padding())
  balance(n,slack(),P.add(a,b),
    C.Join{a,b,C.Scale{small(),gap(SmallScale{}),small_pos(n),given(n,SmallScale{}),{==}},
      C.Scale{weight(),padding(),weight_pos(n),padding_pos(n),{==}},{==}},{==})

def fixed_gap() -> P.Poly: P.sub(fixed_cap(),fixed())
def fixing_bound(+n: Nat) -> Valid(n,fixed_gap()):
  balance(n,fixed_gap(),P.add(slack(),full_gap()),
    C.Join{slack(),full_gap(),slack_pos(n),full_bound(n),{==}},{==})

# At the maximizing vector constraints, the main and singular parts
# have the same normalization. The retained fraction is 1 - h^2.
def peak_gap() -> P.Poly: P.sub(main_limit(),peak())
def peak_bound(+n: Nat) -> Valid(n,peak_gap()):
  +parts = P.add(fixed_gap(),gap(Singular{}))
  +union = P.mul(gap(UnionCost{}),peak())
  C.Cancel{Retained{},balance(n,P.mul(preserved(),peak_gap()),P.add(parts,union),
    C.Join{parts,union,
      C.Join{fixed_gap(),gap(Singular{}),fixing_bound(n),given(n,Singular{}),{==}},
      C.Scale{gap(UnionCost{}),peak(),given(n,UnionCost{}),given(n,PeakNonnegative{}),{==}},{==}},{==})}

def moment_bound(+n: Nat) -> Valid(n,moment()):
  balance(n,moment(),P.add(peak_gap(),gap(CompressionEnergy{})),
    C.Join{peak_gap(),gap(CompressionEnergy{}),peak_bound(n),given(n,CompressionEnergy{}),{==}},{==})

# Count the disjoint cosets once in the full floor integral.
def phase_gap() -> P.Poly: P.sub(twice(small()),phases())
def phase_bound(+n: Nat) -> Valid(n,phase_gap()):
  +rest = P.add(gap(FloorMass{}),gap(Boundary{}))
  balance(n,phase_gap(),P.add(gap(Cosets{}),rest),
    C.Join{gap(Cosets{}),rest,given(n,Cosets{}),pair(n,FloorMass{},Boundary{}),{==}},{==})

def bessel_gap() -> P.Poly: P.sub(twice(small()),bessel())
def bessel_bound(+n: Nat) -> Valid(n,twice(bessel_gap())):
  +rest = P.add(gap(Coefficients{}),phase_gap())
  balance(n,twice(bessel_gap()),P.add(rest,gap(PhaseSquare{})),
    C.Join{rest,gap(PhaseSquare{}),
      C.Join{gap(Coefficients{}),phase_gap(),given(n,Coefficients{}),phase_bound(n),{==}},
      given(n,PhaseSquare{}),{==}},{==})

def loss_gap() -> P.Poly: P.sub(P.mul(P.k(5n),small()),loss())
def loss_bound(+n: Nat) -> Valid(n,twice(loss_gap())):
  +rest = P.add(gap(Gram{}),gap(OtherTerms{}))
  balance(n,twice(loss_gap()),P.add(twice(rest),twice(bessel_gap())),
    C.Join{twice(rest),twice(bessel_gap()),
      double(n,rest,pair(n,Gram{},OtherTerms{})),bessel_bound(n),{==}},{==})

def compressed(+n: Nat) -> Valid(n,twice(compression())):
  +caps = P.add(gap(Residual{}),gap(Projected{}))
  +main = P.add(caps,gap(ColumnSquare{}))
  balance(n,twice(compression()),P.add(main,twice(extras())),
    C.Join{main,twice(extras()),
      C.Join{caps,gap(ColumnSquare{}),pair(n,Residual{},Projected{}),given(n,ColumnSquare{}),{==}},
      double(n,extras(),pair(n,Outside{},Common{})),{==}},{==})

# For direct input blocks there is no further map, so ramification is zero.
def frame() -> P.Poly: P.sub(limit(),P.add(energy(),twice(P.add(loss(),ramification()))))
def from_moments(+n: Nat) -> Valid(n,frame()):
  +rest = P.add(moment(),gap(Scale{}))
  balance(n,frame(),P.add(twice(loss_gap()),rest),
    C.Join{twice(loss_gap()),rest,loss_bound(n),
      C.Join{moment(),gap(Scale{}),moment_bound(n),given(n,Scale{}),{==}},{==}},{==})

def mean_gap() -> P.Poly: P.sub(P.add(limit(),share()),twice(preimage()))
def average(+n: Nat,cert: Valid(n,frame())) -> Valid(n,mean_gap()):
  +steps = P.add(twice(compression()),twice(gap(Ramify{})))
  +rest = P.add(gap(Square{}),steps)
  balance(n,mean_gap(),P.add(frame(),rest),
    C.Join{frame(),rest,cert,
      C.Join{gap(Square{}),steps,given(n,Square{}),
        C.Join{twice(compression()),twice(gap(Ramify{})),compressed(n),
          double(n,gap(Ramify{}),given(n,Ramify{})),{==}},{==}},{==}},{==})

def preimage_bound(+n: Nat) -> Valid(n,mean_gap()): average(n,from_moments(n))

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
