import Base
import ./words.bend as P
import ./cone.bend as C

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
def twice(x: P.Poly) -> P.Poly: P.mul(P.k(2n),x)
def loss() -> P.Poly: P.add(gram(),P.add(left(),right()))
def limit() -> P.Poly: P.add(P.k(1n),twice(tolerance()))

type Input is Data:
  Gram{}
  Left{}
  Right{}
  Moment{}
  Scale{}
  Compression{}
  Ramify{}
  Square{}

def gap(i: Input) -> P.Poly:
  match i:
    case Gram{}: P.sub(small(),gram())
    case Left{}: P.sub(twice(small()),left())
    case Right{}: P.sub(twice(small()),right())
    case Moment{}: P.sub(P.add(P.k(1n),P.mul(P.k(9n),small())),energy())
    case Scale{}: P.sub(twice(tolerance()),P.add(P.mul(P.k(19n),small()),twice(ramification())))
    case Compression{}: P.sub(P.add(overlap(),loss()),raw())
    case Ramify{}: P.sub(P.add(raw(),ramification()),preimage())
    case Square{}: P.sub(P.add(energy(),share()),twice(overlap()))

# This certificate only adds gaps and doubles them.
def one(b: Bool) -> P.Poly: P.k(1n)
def Valid(p: P.Poly) -> Type: C.Cert<Input,Bool,gap,one,p>
def given(+i: Input) -> Valid(gap(i)): C.Given{i,{==}}
def pair(+i: Input,+j: Input) -> Valid(P.add(gap(i),gap(j))):
  C.Join{gap(i),gap(j),given(i),given(j),{==}}
def double(+p: P.Poly, h: Valid(p)) -> Valid(twice(p)):
  C.Scale{P.k(2n),p,C.Count{2n,{==}},h,{==}}

# For direct input blocks there is no further map, so ramification is zero.
def frame() -> P.Poly: P.sub(limit(),P.add(energy(),twice(P.add(loss(),ramification()))))
def from_moments() -> Valid(frame()):
  +sides = P.add(gap(Left{}),gap(Right{}))
  +all = P.add(gap(Gram{}),sides)
  +rest = P.add(gap(Moment{}),gap(Scale{}))
  C.Balance{P.add(twice(all),rest),
    C.Join{twice(all),rest,
      double(all,C.Join{gap(Gram{}),sides,given(Gram{}),pair(Left{},Right{}),{==}}),
      pair(Moment{},Scale{}),{==}},{==}}

def mean_gap() -> P.Poly: P.sub(P.add(limit(),share()),twice(preimage()))
def average(cert: Valid(frame())) -> Valid(mean_gap()):
  +steps = P.add(gap(Compression{}),gap(Ramify{}))
  +compress = twice(steps)
  +rest = P.add(gap(Square{}),compress)
  C.Balance{P.add(frame(),rest),
    C.Join{frame(),rest,cert,
      C.Join{gap(Square{}),compress,given(Square{}),
        double(steps,pair(Compression{},Ramify{})),{==}},{==}},{==}}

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
