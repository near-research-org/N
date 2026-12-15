import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../adder/peak.bend as P
import ../math/log.bend as L
import ../math/dyadic.bend as Y
import ./sums.bend as S

# k=1+pred_k. The dyadic allowance dominates n^(-(k-1)/(2k)).
def allowance(+places: Nat,+pred_k: Nat,pred: B.Bits) -> B.Bits:
  +e = Nat.div(Nat.mul(pred_k,L.floor_log2(pred)),Nat.double(1n+pred_k))
  S.keep(Nat.is_le(e,places),Y.scale(Nat.sub(places,e)))

# At n=1+pred the reading is (credit-debit)/2^places.
type Row is Data:
  Point{pred: B.Bits,log: B.Bits,credit: B.Bits,debit: B.Bits}

def sample(c: S.Config,k: Nat,+pred: B.Bits,state: S.State) -> Row:
  match c state:
    case S.Level{+places,two,_} S.Totals{a,b}:
      +log = L.scaled(places,two,pred)
      fee = B.mul(S.phi(),allowance(places,k,pred))
      Point{pred,log,b,B.add(L.quotient(a,pred),B.add(log,fee))}

def scan(n: Nat,+c: S.Config,+k: Nat,+pred: B.Bits,state: S.State) -> List<&2,Row>:
  match n:
    case 0n: []
    case 1n+i:
      +next = S.step(c,state,pred)
      sample(c,k,pred,next) <> scan(i,c,k,L.next(pred),next)

def rows(n: Nat,+c: S.Config,k: Nat,+pred: B.Bits) -> List<&2,Row>:
  scan(n,c,k,pred,S.before(c,pred))

# One offset moves every signed reading into the naturals. It cancels
# exactly in all gaps, including the gap at a tied maximum.
def debits(xs: List<&2,Row>) -> List<&2,B.Bits>:
  match xs:
    case Nil{}: []
    case Point{_,_,_,d} <> tail: d <> debits(tail)

def score(c: B.Bits,d: B.Bits,offset: B.Bits) -> B.Bits:
  B.add(c,P.gap(d,offset))

def scores(xs: List<&2,Row>,+offset: B.Bits) -> List<&2,B.Bits>:
  match xs:
    case Nil{}: []
    case Point{_,_,c,d} <> tail: score(c,d,offset) <> scores(tail,offset)

type Reading is Data:
  Gap{pred: B.Bits,log: B.Bits,delta: B.Bits}

def differences(xs: List<&2,Row>,+offset: B.Bits,+high: B.Bits) -> List<&2,Reading>:
  match xs:
    case Nil{}: []
    case Point{x,l,c,d} <> tail:
      Gap{x,l,P.gap(score(c,d,offset),high)} <> differences(tail,offset,high)

def reference(+xs: List<&2,Row>) -> List<&2,Reading>:
  +offset = P.peak(debits(xs))
  differences(xs,offset,P.peak(scores(xs,offset)))
