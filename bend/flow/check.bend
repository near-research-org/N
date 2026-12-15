import Base
import ../math/rational.bend as Q
import ../rh/words.bend as P
import ./prefix.bend as F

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
