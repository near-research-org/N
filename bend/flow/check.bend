import Base
import ../math/rational.bend as Q
import ../rh/words.bend as P
import ./prefix.bend as F
import ./fejer.bend as W
import ../adder/binary.bend as B

# Test rational samples. A=2 after the first event lies before its
# arrival at 3. A=14 after the second lies beyond the next arrival at 9.
def events() -> List<&2,F.Pulse>:
  [F.Arrival{Q.unit(2n),Q.natural(2n)},F.Arrival{Q.unit(4n),Q.natural(12n)},
   F.Arrival{Q.unit(8n),Q.natural(4n)}]

def agrees(+v: Q.Q) -> Type:
  Q.same(F.envelope(events(),F.empty(),v),F.direct(events(),v))

def before() -> agrees(Q.unit(1n)): {==}
def first() -> agrees(Q.unit(2n)): {==}
def between() -> agrees(Q.unit(3n)): {==}
def second() -> agrees(Q.unit(4n)): {==}
def after() -> agrees(Q.unit(13n)): {==}
def full_value() -> Q.same(F.direct(events(),Q.unit(17n)),Q.frac(113n,0n,44n)): {==}

# Weighted slope and intercept jump, arbitrary prior state and event.
def jump() -> P.Poly:
  +a = P.x(0n)
  +b = P.x(1n)
  +mass = P.x(2n)
  +at = P.x(3n)
  +v = P.x(4n)
  old = P.sub(b,P.mul(a,v))
  new = P.sub(P.add(b,P.mul(mass,at)),P.mul(P.add(a,mass),v))
  P.sub(P.sub(new,old),P.mul(mass,P.sub(at,v)))

def transition() -> P.Closed(jump()): {==}

# In a 3 by 3 box the zero, axial, diagonal and outside modes
# have multiplicities 9, 6, 4 and 0.
def modes() -> W.Samples:
  W.Sample{[],B.encode(1n),
    W.Sample{[B.encode(1n)],B.encode(2n),
      W.Sample{[B.encode(1n),B.encode(1n)],B.encode(3n),
        W.Sample{[B.encode(4n)],B.encode(5n),W.Empty{}}}}}

def filter_sum() -> {B.value(W.weighted(B.encode(3n),2n,modes())) == 33n : Nat}: {==}
def filter_cap() -> {B.value(B.mul(W.total(modes()),W.size(B.encode(3n),2n))) == 99n : Nat}: {==}
def edge() -> {B.value(W.neighbour(B.encode(1n),3n)) == 0n : Nat}: {==}
def scalar() -> {B.value(W.weighted(B.encode(3n),0n,modes())) == 11n : Nat}: {==}

# d=2, L=3, r=n=1. The side is 18 and the first coefficient is 17/18.
def chosen() -> B.Bits: W.side(1n,B.encode(2n),B.End{},B.End{})
def width() -> {B.value(Q.den(chosen())) == 18n : Nat}: {==}
def normalized() -> Q.same(W.coefficient(chosen(),2n,[B.encode(1n)]),Q.frac(17n,0n,17n)): {==}
def sym() -> Q.same(W.coefficient(chosen(),2n,[B.End{},B.encode(1n)]),Q.frac(17n,0n,17n)): {==}
def dc() -> Q.same(W.coefficient(B.Digit{False{},B.End{}},3n,[]),Q.natural(1n)): {==}
